import LeanStateEstimation.Kalman.Sequential

/-!
# The residual from one model, the gain from another

A late position `z = p(t) + n` is compared with `p̂ - way`, where `way` is the sum of the velocities
that were estimated since. The gain is computed as if `way` were `τ v̂` with the velocity of now.

* `mismatch_error`: if the residual depends on the error by `G` and the gain belongs to `H`, the error
  afterwards is `(1 - K G) e - K n`, with the covariance `joseph G P R K`; the filter claims
  `joseph H P R K`. `mismatch_cov_sub` is the difference.
* `mismatch_counterexample`: **the observation makes the velocity worse than it was** (`11/9` after
  `1`), while the filter claims that it became better (`2/3`).
* `way_error_of_constant`: the two models agree if the velocity's error was the same all the time;
  `way_error_of_corrected`: corrections `c i` made since then are left in the residual as `∑ dt i * c i`.
* `late_eq_in_order`: a late observation used with the covariance between then and now gives what it
  would have given in time; `late_as_current_counterexample`: used as if it were of now, it does not.
* `time_offset_unidentifiable`, `time_error_le`: a constant error `δ` of the clock is, at constant
  velocity, an offset `δ v`; in general at most `|δ|` times the largest speed.
* `lever_error`: the error of the camera's lever arm from an error `δ` of the heading.
* `buffer_insufficient`: from a history that is too short no rule recovers the way.
-/

open Matrix

namespace StateEstimation.Kalman

section Mismatch
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The error after a correction with a residual that depends on the error by `G`. -/
theorem mismatch_error (x m : ι → ℝ) (G : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (n : κ → ℝ) :
    x - (m + K *ᵥ (G *ᵥ (x - m) + n)) = (1 - K * G) *ᵥ (x - m) - K *ᵥ n := by
  rw [mulVec_add, sub_mulVec, one_mulVec, mulVec_mulVec]; abel

/-- The actual covariance less the claimed one. -/
theorem mismatch_cov_sub (G H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) : joseph G P R K - joseph H P R K =
      K * (H - G) * P + P * (H - G)ᵀ * Kᵀ + K * (G * P * Gᵀ - H * P * Hᵀ) * Kᵀ := by
  rw [joseph_expand, joseph_expand]
  simp only [innovationCov, transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
    Matrix.add_mul]
  abel

/-- **Position and velocity, both with variance `1`, a position from one second ago with variance
`1`.** The residual does not depend on the velocity of now, the gain is that for `(1, -1)`. -/
theorem mismatch_counterexample :
    let H : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let G : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 3; -1 / 3]
    IsKalmanGain H 1 1 K ∧ joseph H 1 1 K = !![2 / 3, 1 / 3; 1 / 3, 2 / 3] ∧
      joseph G 1 1 K = !![5 / 9, 1 / 9; 1 / 9, 11 / 9] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [innovationCov, joseph, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.vecMul, dotProduct]

end Mismatch

/-! ## The way since then -/

/-- The way along the velocities `v i`, each for the time `dt i`. -/
def way {n : ℕ} (dt v : Fin n → ℝ) : ℝ := ∑ i, dt i * v i

/-- **The same error of the velocity all the time**: the way is wrong by `τ e`, as the model says. -/
theorem way_error_of_constant {n : ℕ} {dt v v' : Fin n → ℝ} {e : ℝ} (h : ∀ i, v' i = v i + e) :
    way dt v' - way dt v = (∑ i, dt i) * e := by
  simp only [way, h, mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring

/-- **Corrections made since** are not in the history: if the error of now is `e` and that of step `i`
was `e + c i`, the residual is off by `∑ dt i * c i` from what the model says. -/
theorem way_error_of_corrected {n : ℕ} {dt v v' c : Fin n → ℝ} {e : ℝ}
    (h : ∀ i, v' i = v i + e + c i) :
    way dt v' - way dt v - (∑ i, dt i) * e = ∑ i, dt i * c i := by
  simp only [way, h, mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring

/-- **A history that is too short.** `v i` is the velocity `i` steps ago; the way over `n + 1` steps is
wanted, the last `n` are known. Every rule `g` is wrong by as much as one likes. -/
theorem buffer_insufficient {n : ℕ} {dt : ℝ} (hdt : dt ≠ 0) (g : (Fin n → ℝ) → ℝ) (D : ℝ) :
    ∃ v : ℕ → ℝ, |g (fun i => v i) - ∑ i ∈ Finset.range (n + 1), dt * v i| = |D| := by
  refine ⟨fun i => if i = n then (g 0 + D) / dt else 0, ?_⟩
  have h1 : (fun i : Fin n => if (i : ℕ) = n then (g 0 + D) / dt else 0) = 0 :=
    funext fun i => ite_eq_right i.2.ne
  rw [h1]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true]
  rw [mul_div_cancel₀ _ hdt, ← abs_neg]
  congr 1
  ring

/-! ## A late observation, in one dimension -/

/-- A step of a random walk. -/
def predict₁ (q : ℚ) (x : ℚ × ℚ) : ℚ × ℚ := (x.1, x.2 + q)

/-- An observation `z` of the state **before** the step, used after an observation `y` of the state
after it: with the covariance `P r / (P + q + r)` between then and now. -/
def lateUpdate (q r s : ℚ) (x : ℚ × ℚ) (y z : ℚ) : ℚ × ℚ :=
  let S := x.2 + q + r                       -- the innovation of `y`
  let now := update₁ r (predict₁ q x) y
  let m₀ := x.1 + x.2 / S * (y - x.1)        -- the state of then, corrected with `y`
  let P₀ := x.2 - x.2 ^ 2 / S
  let c := x.2 * r / S                       -- its covariance with the state of now
  (now.1 + c / (P₀ + s) * (z - m₀), now.2 - c ^ 2 / (P₀ + s))

/-- **Late is as good as in time**, with this covariance. -/
theorem late_eq_in_order {q r s P : ℚ} (hq : 0 ≤ q) (hr : 0 < r) (hs : 0 < s) (hP : 0 < P)
    (m y z : ℚ) : lateUpdate q r s (m, P) y z = update₁ r (predict₁ q (update₁ s (m, P) z)) y := by
  have h1 : P + q + r ≠ 0 := by positivity
  have h2 : P + s ≠ 0 := by positivity
  have e : P - P ^ 2 / (P + q + r) + s = (P * (q + r) + s * (P + q + r)) / (P + q + r) := by
    field_simp; ring
  have h3 : P * (q + r) + s * (P + q + r) ≠ 0 := by positivity
  have e' : P * s / (P + s) + q + r = (P * (q + r) + s * (P + q + r)) / (P + s) := by
    field_simp; ring
  simp only [lateUpdate, update₁, predict₁, e, e']
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

/-- **As if it were of now**: observations `1` (of then) and `0` (of now), all variances `1`. In time the
result is `1/5` with variance `3/5`; late and taken for current `2/5`, with the variance `2/5`. -/
theorem late_as_current_counterexample :
    update₁ 1 (predict₁ 1 (update₁ 1 (0, 1) 1)) 0 = (1 / 5, 3 / 5) ∧
      update₁ 1 (update₁ 1 (predict₁ 1 (0, 1)) 0) 1 = (2 / 5, 2 / 5) := by
  constructor <;> norm_num [update₁, predict₁]

/-! ## Errors of time and heading -/

/-- **At constant velocity an offset of the clock is an offset of the position**, at all times. -/
theorem time_offset_unidentifiable (p v δ : ℝ) :
    (fun t => p + v * (t + δ)) = fun t => (p + v * δ) + v * t := by
  ext t; ring

/-- **What an error `δ` of the time costs.** -/
theorem time_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p v : ℝ → E} {V : ℝ}
    (h : ∀ t, HasDerivAt p (v t) t) (hV : ∀ t, ‖v t‖ ≤ V) (t δ : ℝ) :
    ‖p (t + δ) - p t‖ ≤ V * |δ| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := p) (C := V) (s := Set.univ)
    (x := t) (y := t + δ) (fun x _ => (h x).differentiableAt)
    (fun x _ => (h x).deriv ▸ hV x) convex_univ trivial trivial
  simpa using this

/-- **What an error `δ` of the heading does to a lever arm `(x, y)`**: `2 sin(δ/2)` times its length. -/
theorem lever_error (ψ δ x y : ℝ) :
    ((Real.cos (ψ + δ) * x - Real.sin (ψ + δ) * y) - (Real.cos ψ * x - Real.sin ψ * y)) ^ 2 +
        ((Real.sin (ψ + δ) * x + Real.cos (ψ + δ) * y) - (Real.sin ψ * x + Real.cos ψ * y)) ^ 2 =
      (2 - 2 * Real.cos δ) * (x ^ 2 + y ^ 2) := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination (x ^ 2 + y ^ 2) * ((Real.cos δ - 1) ^ 2 + Real.sin δ ^ 2) *
    Real.sin_sq_add_cos_sq ψ + (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq δ

end StateEstimation.Kalman
