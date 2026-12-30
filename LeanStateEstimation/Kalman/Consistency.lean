import LeanStateEstimation.Kalman.Retrodiction

/-!
# A covariance can be valid and still wrong

* `joseph_eq_short_iff`: exactly when Joseph's form is the short one `P - K H P`.
* `posDef_not_consistent`: **a claimed covariance can be positive definite and yet not bound the actual
  one.** Positive semidefiniteness says nothing about the errors.
* `transition_mismatch`: the covariance carried on with a wrong Jacobian.
* `iterated_linear`, `iekf_fixed_iff`, `iekf_fixed_iff_deriv`: iterating the linearisation always from
  the same prior changes nothing for a linear observation, and its fixed points are the
  stationary points of the posterior. Correcting again with the same observation is something
  else: `StateEstimation.Kalman.claimedVar`.
* `clip_error_le`: clipping a coordinate to a range that contains the true value never increases its
  error; `clip_counterexample`: but with the others and the covariance left as they are, an error
  of 2 standard deviations becomes one of more than 4.
* `agreement_blind`, `agreement_counterexample`: observations that agree may all be wrong by the same.
-/

open Matrix

namespace StateEstimation.Kalman

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **When Joseph's form is the short one.** -/
theorem joseph_eq_short_iff (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) :
    joseph H P R K = P - K * H * P ↔ (K * innovationCov H P R - P * Hᵀ) * Kᵀ = 0 := by
  rw [joseph_expand, Matrix.sub_mul, ← sub_eq_zero (b := P - K * H * P)]
  have e : P - K * H * P - P * Hᵀ * Kᵀ + K * innovationCov H P R * Kᵀ - (P - K * H * P) =
      K * innovationCov H P R * Kᵀ - P * Hᵀ * Kᵀ := by abel
  rw [e]

/-- **Positive definite, and too small.** -/
theorem posDef_not_consistent :
    ∃ (G H : Matrix (Fin 1) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 1) ℝ), IsKalmanGain H 1 1 K ∧
      (joseph H 1 1 K).PosDef ∧ ¬(joseph H 1 1 K - joseph G 1 1 K).PosSemidef := by
  obtain ⟨h1, h2, h3⟩ := mismatch_counterexample
  refine ⟨!![1, 0], !![1, -1], !![1 / 3; -1 / 3], h1, ?_, fun h => ?_⟩
  · rw [h2, posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun {x} hx => ?_⟩
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (by ext i; fin_cases i <;> simp [hc.1, hc.2])
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    rcases h with h | h <;>
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1), sq_pos_of_ne_zero h]
  · rw [h2, h3] at h
    have := h.diag_nonneg (i := 1)
    norm_num at this

/-- The state doubles, the Jacobian says that it stays: `4` is actual, `1` claimed. -/
theorem transition_mismatch : predictCov (!![2] : Matrix (Fin 1) (Fin 1) ℝ) 1 0 = !![4] ∧
    predictCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 = !![1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [predictCov, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-! ## Iterating -/

omit [DecidableEq ι] in
/-- **Linear observations**: linearised at any `x`, the corrected state is the same. -/
theorem iterated_linear (m : ι → ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (z : κ → ℝ) (x : ι → ℝ) :
    m + K *ᵥ (z - H *ᵥ x + H *ᵥ (x - m)) = m + K *ᵥ (z - H *ᵥ m) := by
  rw [mulVec_sub H]; congr 2; abel

/-- **A fixed point of the iterated filter** balances prior and observation. `H` is the derivative of
the observation `y` at `x`. -/
theorem iekf_fixed_iff {P R H m x y z : ℝ} (hP : 0 < P) (hR : 0 < R) :
    x = m + P * H / (H ^ 2 * P + R) * (z - y + H * (x - m)) ↔ (x - m) / P = H * (z - y) / R := by
  have hS : H ^ 2 * P + R ≠ 0 := by positivity
  rw [div_eq_div_iff hP.ne' hR.ne', ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hS]
  constructor <;> intro h <;> linear_combination h

/-- **It is a stationary point of the posterior.** -/
theorem iekf_fixed_iff_deriv {P R m x z H : ℝ} {h : ℝ → ℝ} (hP : 0 < P) (hR : 0 < R)
    (hh : HasDerivAt h H x) :
    x = m + P * H / (H ^ 2 * P + R) * (z - h x + H * (x - m)) ↔
      deriv (fun x => (x - m) ^ 2 / (2 * P) + (z - h x) ^ 2 / (2 * R)) x = 0 := by
  have h1 : HasDerivAt (fun x => (x - m) ^ 2 / (2 * P) + (z - h x) ^ 2 / (2 * R))
      ((x - m) / P - H * (z - h x) / R) x :=
    ((((hasDerivAt_id x).sub_const m).fun_pow 2).div_const (2 * P)).fun_add
      (((hh.const_sub z).fun_pow 2).div_const (2 * R)) |>.congr_deriv (by
        simp only [id]; field_simp; ring)
  rw [h1.deriv, sub_eq_zero, iekf_fixed_iff hP hR]

/-! ## Clipping -/

/-- **Clipping does not increase the error of the clipped coordinate itself.** -/
theorem clip_error_le {a b κ : ℝ} (h1 : a ≤ κ) (h2 : κ ≤ b) (k : ℝ) :
    |max a (min b k) - κ| ≤ |k - κ| := by
  rcases le_total b k with h | h <;> rcases le_total a k with h' | h' <;>
    simp only [min_eq_left h, min_eq_right h, max_eq_right h', max_eq_right (h1.trans h2),
      max_eq_left h'] <;>
    first
    | exact le_rfl
    | (rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)

/-- **But it can make the state as a whole less consistent.** Variances `1`, correlation `9/10`, error
`(2, 9/5)`: `eᵀ C⁻¹ e = 4`. With the first error clipped to `0` it is `324/19 > 16`. `w` is `C⁻¹ e`. -/
theorem clip_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℚ := !![1, 9 / 10; 9 / 10, 1]
    (C *ᵥ ![2, 0] = ![2, 9 / 5] ∧ ![2, 9 / 5] ⬝ᵥ ![2, 0] = (4 : ℚ)) ∧
      (C *ᵥ ![-162 / 19, 180 / 19] = ![0, 9 / 5] ∧
        ![0, 9 / 5] ⬝ᵥ ![-162 / 19, 180 / 19] = (324 / 19 : ℚ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]

/-! ## Agreement -/

/-- **How well observations agree does not depend on their common error `b`.** -/
theorem agreement_blind {κ : Type*} (x b : ℝ) (n : κ → ℝ) :
    (fun i j => (x + b + n i) - (x + b + n j)) = fun i j => (x + n i) - (x + n j) := by
  ext i j; ring

/-- **Any number of observations, in perfect agreement, wrong by `b`.** -/
theorem agreement_counterexample (N : ℕ) (x b : ℝ) :
    ∃ z : Fin N → ℝ, (∀ i j, z i = z j) ∧ ∀ i, z i - x = b :=
  ⟨fun _ => x + b, fun _ _ => rfl, fun _ => by ring⟩

end StateEstimation.Kalman
