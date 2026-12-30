import LeanStateEstimation.Kalman.Gate

/-!
# The same observation again

A filter treats the errors of its observations as independent. Here they are not: `z i = x + b + n i`
with a common error `b` of variance `s` and own errors `n i` of variance `r`. The same observation
used again is the case `r = 0`; so are rows interpolated between the same two measurements, two
results from the same picture, or a parameter whose variance is put back after every update.

* `claimedVar`, `claimed_tendsto_zero`: **the variance that the filter claims goes to zero.**
* `errorCoeff_sum`, `actual_error_sq`, `actual_tendsto`: **the actual one goes to `s`.**
* `overconfidence_unbounded`: the ratio of the two exceeds every bound.
* `steady_state_le`: with process noise as well: updating `N` times as often with the same
  information makes the steady variance smaller by `√N`.
* `correlated_var_ge`: no weights bring the variance of observations with the correlation `ρ` below
  `ρ` times that of one; `interpolated_var_ge`: rows between two measurements never tell more
  than the two.
* `reuse_counterexample`: the smallest case, with rational numbers.
* `accepted_not_gaussian`, `refused_not_gaussian`: after a test the innovation is not Gaussian.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace StateEstimation.Kalman

/-! ## What the filter claims, and what is true -/

/-- One observation with the variance `T`, treated as independent. -/
noncomputable def claimStep (T P : ℝ) : ℝ := P * T / (P + T)

/-- The variance claimed after `n` observations. -/
noncomputable def claimedVar (P T : ℝ) (n : ℕ) : ℝ := P * T / (T + n * P)

theorem claimed_iterate {P T : ℝ} (hP : 0 < P) (hT : 0 < T) (n : ℕ) :
    (claimStep T)^[n] P = claimedVar P T n := by
  induction n with
  | zero => simp [claimedVar, hT.ne']
  | succ n ih =>
    have h1 : T + n * P ≠ 0 := by positivity
    have h2 : P * T + T * (T + n * P) ≠ 0 := by positivity
    have h3 : T + (n + 1) * P ≠ 0 := by positivity
    rw [Function.iterate_succ_apply', ih, claimStep, claimedVar, claimedVar]
    push_cast
    field_simp
    ring

/-- The actual mean squared error after `n` observations with a common error. The estimate is
`(T m + P ∑ z i) / (T + n P)`, with `T = s + r`. -/
noncomputable def actualVar (P s r : ℝ) (n : ℕ) : ℝ :=
  ((s + r) ^ 2 * P + P ^ 2 * (n ^ 2 * s + n * r)) / ((s + r) + n * P) ^ 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mean square of a combination of uncorrelated errors. -/
theorem integral_sq_combination {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → Ω → ℝ}
    {v : κ → ℝ} (h2 : ∀ i, MemLp (e i) 2 μ) (hv : ∀ i j, ∫ ω, e i ω * e j ω ∂μ = if i = j then v i else 0)
    (c : κ → ℝ) : ∫ ω, (∑ i, c i * e i ω) ^ 2 ∂μ = ∑ i, c i ^ 2 * v i := by
  have hi : ∀ i j, Integrable (fun ω => c i * c j * (e i ω * e j ω)) μ := fun i j =>
    ((h2 i).integrable_mul (h2 j)).const_mul _
  have e1 : ∀ ω, (∑ i, c i * e i ω) ^ 2 = ∑ i, ∑ j, c i * c j * (e i ω * e j ω) := fun ω => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [integral_const_mul, hv]
  simp [sq]

/-- **The actual error of the filter**: `e 0` is the error of the prior, `e 1` the common one, the
others are those of the single observations. -/
theorem actual_error_sq {P s r : ℝ} {n : ℕ} (hP : 0 < P) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hT : 0 < s + r) {a b : Ω → ℝ} {e : Fin n → Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (he : ∀ i, MemLp (e i) 2 μ) (haa : ∫ ω, a ω * a ω ∂μ = P) (hbb : ∫ ω, b ω * b ω ∂μ = s)
    (hab : ∫ ω, a ω * b ω ∂μ = 0) (hae : ∀ i, ∫ ω, a ω * e i ω ∂μ = 0)
    (hbe : ∀ i, ∫ ω, b ω * e i ω ∂μ = 0)
    (hee : ∀ i j, ∫ ω, e i ω * e j ω ∂μ = if i = j then r else 0) :
    ∫ ω, (((s + r) * a ω + P * ∑ i, (b ω + e i ω)) / ((s + r) + n * P)) ^ 2 ∂μ =
      actualVar P s r n := by
  have hd : (s + r) + n * P ≠ 0 := by positivity
  let f : Option (Option (Fin n)) → Ω → ℝ := fun i => i.elim a fun j => j.elim b e
  let v : Option (Option (Fin n)) → ℝ := fun i => i.elim P fun j => j.elim s fun _ => r
  let c : Option (Option (Fin n)) → ℝ := fun i =>
    i.elim ((s + r) / ((s + r) + n * P)) fun j =>
      j.elim (n * P / ((s + r) + n * P)) fun _ => P / ((s + r) + n * P)
  have h := integral_sq_combination (μ := μ) (e := f) (v := v)
    (by rintro (_ | _ | i) <;> [exact ha; exact hb; exact he i])
    (by
      rintro (_ | _ | i) (_ | _ | j)
      · simpa [f, v] using haa
      · simpa [f, v] using hab
      · simpa [f, v] using hae j
      · simpa [f, v, mul_comm] using hab
      · simpa [f, v] using hbb
      · simpa [f, v] using hbe j
      · simpa [f, v, mul_comm] using hae i
      · simpa [f, v, mul_comm] using hbe i
      · simpa [f, v] using hee i j) c
  simp only [Fintype.sum_option, f, v, c, Option.elim] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) (h.trans ?_)
  · simp only
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
    field_simp
  · simp [actualVar]
    field_simp

theorem den_tendsto {P T : ℝ} (hP : 0 < P) :
    Tendsto (fun n : ℕ => T + n * P) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hP)

/-- **The claimed variance goes to zero**, whatever the observations have in common. -/
theorem claimed_tendsto_zero {P T : ℝ} (hP : 0 < P) :
    Tendsto (claimedVar P T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (den_tendsto hP)

/-- **The actual one goes to that of the common error.** -/
theorem actual_tendsto {P s r : ℝ} (hP : 0 < P) (hT : 0 < s + r) :
    Tendsto (actualVar P s r) atTop (𝓝 s) := by
  have hq : Tendsto (fun n : ℕ => 1 / ((s + r) + n * P)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (den_tendsto hP)
  -- in terms of `q = 1 / (T + n P)`, with `n P q = 1 - T q`
  have e : ∀ n : ℕ, actualVar P s r n =
      (s + r) ^ 2 * P * (1 / ((s + r) + n * P)) ^ 2 +
        (1 - (s + r) * (1 / ((s + r) + n * P))) ^ 2 * s +
        P * r * (1 - (s + r) * (1 / ((s + r) + n * P))) * (1 / ((s + r) + n * P)) := fun n => by
    have hd : (s + r) + n * P ≠ 0 := by positivity
    rw [actualVar]; field_simp; ring
  simp only [funext e]
  have h := (((hq.pow 2).const_mul ((s + r) ^ 2 * P)).add
    ((((hq.const_mul (s + r)).const_sub 1).pow 2).mul_const s)).add
    ((((hq.const_mul (s + r)).const_sub 1).const_mul (P * r)).mul hq)
  simpa using h

/-- **There is no bound for how much too sure the filter is.** -/
theorem overconfidence_unbounded {P s r : ℝ} (hP : 0 < P) (hs : 0 < s) (hr : 0 ≤ r) (M : ℝ) :
    ∃ n, M * claimedVar P (s + r) n < actualVar P s r n := by
  have h1 := (claimed_tendsto_zero (T := s + r) hP).const_mul M
  rw [mul_zero] at h1
  exact (h1.eventually_lt (actual_tendsto hP (by positivity)) hs).exists

/-- **The smallest case**: prior variance `1`, one observation of variance `1`, used twice. Claimed is
`1/3`; actual is `5/9`, more than after using it once. -/
theorem reuse_counterexample :
    claimedVar 1 1 1 = 1 / 2 ∧ actualVar 1 1 0 1 = 1 / 2 ∧
      claimedVar 1 1 2 = 1 / 3 ∧ actualVar 1 1 0 2 = 5 / 9 := by
  norm_num [claimedVar, actualVar]

/-- **Asking more often.** In every period the state gets the variance `q`, and the same information
of variance `R` is used `N` times, each time as if new. A steady variance `v` of this filter is at
most `√(q R / N)`: below every bound, though nothing more is measured. -/
theorem steady_state_le {q R v : ℝ} {N : ℕ} (hq : 0 < q) (hR : 0 < R) (hv : 0 < v) (hN : 0 < N)
    (h : claimStep R (v + q / N) = v) : v ≤ √(q * R / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < q / N := by positivity
  rw [claimStep, div_eq_iff (by positivity)] at h
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : v ^ 2 + q / N * v = q / N * R := by linarith
  have h3 : q * R / N = q / N * R := by ring
  rw [h3]
  nlinarith [mul_pos h1 hv]

/-! ## Correlated observations -/

/-- **Observations of variance `s` with the pairwise correlation `ρ`**: no weights `w` with sum `1`
give an estimate with a variance below `s (ρ + (1 - ρ) / n)`, hence none below `ρ s`. Treated as
independent they would give `s / n`. -/
theorem correlated_var_ge {n : ℕ} (hn : 0 < n) {s ρ : ℝ} (hs : 0 ≤ s) (hρ : ρ ≤ 1)
    (w : Fin n → ℝ) (hw : ∑ i, w i = 1) :
    s * (ρ + (1 - ρ) / n) ≤ ∑ i, ∑ j, w i * w j * (if i = j then s else ρ * s) := by
  have e : ∑ i, ∑ j, w i * w j * (if i = j then s else ρ * s) =
      s * ((1 - ρ) * ∑ i, w i ^ 2 + ρ * (∑ i, w i) ^ 2) := by
    have h1 : ∀ i j, w i * w j * (if i = j then s else ρ * s) =
        (if i = j then s * (1 - ρ) * (w i * w j) else 0) + s * ρ * (w i * w j) := fun i j => by
      split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    rw [sq (∑ i, w i), Finset.sum_mul_sum]
    simp only [← Finset.mul_sum, sq]
    ring
  have h2 : 1 / (n : ℝ) ≤ ∑ i, w i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
    rw [hw, one_pow, Finset.card_univ, Fintype.card_fin] at h
    rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm]
    exact h
  rw [e, hw, one_pow, mul_one, div_eq_mul_one_div]
  have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hρ)
  exact mul_le_mul_of_nonneg_left (by linarith) hs

/-- **Interpolated rows**: `l i a + (1 - l i) b` between two measurements of variance `R`. Whatever
their number and weights, the variance stays at `R / 2` or above. -/
theorem interpolated_var_ge {κ : Type*} [Fintype κ] {R : ℝ} (hR : 0 ≤ R) (l w : κ → ℝ)
    (hw : ∑ i, w i = 1) :
    R / 2 ≤ (∑ i, w i * l i) ^ 2 * R + (∑ i, w i * (1 - l i)) ^ 2 * R := by
  have h : ∑ i, w i * (1 - l i) = 1 - ∑ i, w i * l i := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw]
  rw [h]
  nlinarith [mul_nonneg hR (sq_nonneg (2 * ∑ i, w i * l i - 1))]

/-! ## After a test -/

/-- **The accepted innovations are not Gaussian**: they lie in a bounded interval. -/
theorem accepted_not_gaussian {ν : Measure ℝ} {c : ℝ} (h : ν {r | c < |r|} = 0) (m : ℝ)
    {v : NNReal} (hv : v ≠ 0) : ν ≠ gaussianReal m v := by
  rintro rfl
  have h1 := gaussianReal_absolutelyContinuous' m hv h
  have h2 : Set.Ioi |c| ⊆ {r : ℝ | c < |r|} := fun r hr =>
    (le_abs_self c).trans_lt (lt_of_lt_of_le hr (le_abs_self r))
  have h3 := measure_mono_null h2 h1
  simp at h3

/-- **Neither are the refused ones**: they leave out an interval. -/
theorem refused_not_gaussian {ν : Measure ℝ} {c : ℝ} (hc : 0 < c) (h : ν {r | |r| < c} = 0)
    (m : ℝ) {v : NNReal} (hv : v ≠ 0) : ν ≠ gaussianReal m v := by
  rintro rfl
  have h1 := gaussianReal_absolutelyContinuous' m hv h
  have h2 : Set.Ioo 0 c ⊆ {r : ℝ | |r| < c} := fun r hr => by
    simpa [abs_of_pos hr.1] using hr.2
  have h3 := measure_mono_null h2 h1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith

end StateEstimation.Kalman
