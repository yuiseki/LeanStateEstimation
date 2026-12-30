import LeanStateEstimation.Kalman.Gate

/-!
# One observation after the other

* `sequential_isKalmanGain`, `sequential_mean`, `sequential_cov`: **for observations with independent
  errors, one after the other is the same as all at once**, if the second innovation is computed
  from the state that the first one has corrected.
* `stale_sub_sequential`: if the second innovation is still the one from before, the result is off by
  exactly `K₂ H₂ K₁ r₁`. `stale_eq_of_uncorrelated`: nothing, if the predictions of the two
  observations are uncorrelated.
* `stale_counterexample`, `stale_unbounded`: otherwise `n` observations that all say `1` lead to an
  estimate above every bound.
* `sequential_comm`: the order does not matter. It does for stale innovations
  (`stale_order_counterexample`) and with a test that refuses (`gate_order_counterexample`);
  `gate_order_of_accepted`: not if both orders accept everything.
-/

open Matrix

namespace StateEstimation.Kalman

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ] [Fintype κ₁] [Fintype κ₂]

section General
variable {P : Matrix ι ι ℝ} {H₁ : Matrix κ₁ ι ℝ} {H₂ : Matrix κ₂ ι ℝ} {R₁ : Matrix κ₁ κ₁ ℝ}
  {R₂ : Matrix κ₂ κ₂ ℝ} {K₁ : Matrix ι κ₁ ℝ} {K₂ : Matrix ι κ₂ ℝ}

omit [Fintype κ₁] [Fintype κ₂] in
theorem innovationCov_fromRows (H₁ : Matrix κ₁ ι ℝ) (H₂ : Matrix κ₂ ι ℝ) (P : Matrix ι ι ℝ)
    (R₁ : Matrix κ₁ κ₁ ℝ) (R₂ : Matrix κ₂ κ₂ ℝ) :
    innovationCov (fromRows H₁ H₂) P (fromBlocks R₁ 0 0 R₂) =
      fromBlocks (innovationCov H₁ P R₁) (H₁ * P * H₂ᵀ) (H₂ * P * H₁ᵀ) (innovationCov H₂ P R₂) := by
  rw [innovationCov, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, fromBlocks_add]
  simp [innovationCov]

/-- **The gain of both observations together**, made of the gains of the two steps. -/
theorem sequential_isKalmanGain (h₁ : IsKalmanGain H₁ P R₁ K₁)
    (h₂ : IsKalmanGain H₂ (P - K₁ * H₁ * P) R₂ K₂) :
    IsKalmanGain (fromRows H₁ H₂) P (fromBlocks R₁ 0 0 R₂)
      (fromCols (K₁ - K₂ * H₂ * K₁) K₂) := by
  rw [IsKalmanGain, innovationCov_fromRows, transpose_fromRows, mul_fromCols,
    fromCols_mul_fromBlocks]
  rw [IsKalmanGain] at h₁ h₂
  congr 1
  · rw [Matrix.sub_mul, Matrix.mul_assoc _ K₁, h₁]
    simp only [Matrix.mul_assoc]
    abel
  · have e : innovationCov H₂ (P - K₁ * H₁ * P) R₂ =
        innovationCov H₂ P R₂ - H₂ * K₁ * (H₁ * P * H₂ᵀ) := by
      simp only [innovationCov, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul] at h₂
    have h₃ : K₂ * innovationCov H₂ P R₂ =
        P * H₂ᵀ - K₁ * H₁ * P * H₂ᵀ + K₂ * (H₂ * K₁ * (H₁ * P * H₂ᵀ)) := sub_eq_iff_eq_add.mp h₂
    rw [h₃]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    abel

/-- **The mean**: the second innovation `z₂ - H₂ m₁` is that of the corrected state `m₁`. -/
theorem sequential_mean (m : ι → ℝ) (z₁ : κ₁ → ℝ) (z₂ : κ₂ → ℝ) :
    m + fromCols (K₁ - K₂ * H₂ * K₁) K₂ *ᵥ
        (Sum.elim z₁ z₂ - fromRows H₁ H₂ *ᵥ m) =
      (m + K₁ *ᵥ (z₁ - H₁ *ᵥ m)) + K₂ *ᵥ (z₂ - H₂ *ᵥ (m + K₁ *ᵥ (z₁ - H₁ *ᵥ m))) := by
  have e : Sum.elim z₁ z₂ - fromRows H₁ H₂ *ᵥ m = Sum.elim (z₁ - H₁ *ᵥ m) (z₂ - H₂ *ᵥ m) := by
    rw [fromRows_mulVec]
    ext i; cases i <;> simp
  rw [e, fromCols_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, mulVec_add, mulVec_sub,
    ← mulVec_mulVec]
  abel

/-- **The covariance.** -/
theorem sequential_cov :
    P - fromCols (K₁ - K₂ * H₂ * K₁) K₂ * fromRows H₁ H₂ * P =
      (P - K₁ * H₁ * P) - K₂ * H₂ * (P - K₁ * H₁ * P) := by
  rw [fromCols_mul_fromRows]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **What a stale innovation costs**: `r₁` and `r₂` are both from before the first correction. -/
theorem stale_sub_sequential (m : ι → ℝ) (z₁ : κ₁ → ℝ) (z₂ : κ₂ → ℝ) :
    (m + K₁ *ᵥ (z₁ - H₁ *ᵥ m) + K₂ *ᵥ (z₂ - H₂ *ᵥ m)) -
        ((m + K₁ *ᵥ (z₁ - H₁ *ᵥ m)) + K₂ *ᵥ (z₂ - H₂ *ᵥ (m + K₁ *ᵥ (z₁ - H₁ *ᵥ m)))) =
      (K₂ * H₂ * K₁) *ᵥ (z₁ - H₁ *ᵥ m) := by
  simp only [← mulVec_mulVec, mulVec_sub, mulVec_add]
  abel

/-- **Nothing**, if the two predicted observations are uncorrelated. -/
theorem stale_eq_of_uncorrelated [DecidableEq κ₁] (hP : P.PosSemidef) (hR : R₁.PosDef)
    (h₁ : IsKalmanGain H₁ P R₁ K₁) (h : H₂ * P * H₁ᵀ = 0) : K₂ * H₂ * K₁ = 0 := by
  have hu : IsUnit (innovationCov H₁ P R₁).det :=
    (isUnit_iff_isUnit_det _).mp (innovationCov_posDef H₁ hP hR).isUnit
  have h2 : H₂ * K₁ * innovationCov H₁ P R₁ = 0 := by
    rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h]
  have h3 : H₂ * K₁ = 0 := by
    rw [← Matrix.mul_one (H₂ * K₁), ← mul_nonsing_inv _ hu, ← Matrix.mul_assoc, h2,
      Matrix.zero_mul]
  rw [Matrix.mul_assoc, h3, Matrix.mul_zero]

theorem kalmanGain_unique [DecidableEq κ] {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}
    {K K' : Matrix ι κ ℝ} (hS : (innovationCov H P R).PosDef) (h : IsKalmanGain H P R K)
    (h' : IsKalmanGain H P R K') : K = K' := by
  have hu : IsUnit (innovationCov H P R).det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [← Matrix.mul_one K, ← Matrix.mul_one K', ← mul_nonsing_inv _ hu, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h, h']

/-- **The order does not matter**, with fresh innovations and without a test. `L₂`, `L₁` are the
gains in the other order. -/
theorem sequential_comm [DecidableEq κ₁] [DecidableEq κ₂] (hP : P.PosSemidef) (hR₁ : R₁.PosDef)
    (hR₂ : R₂.PosDef) {L₁ : Matrix ι κ₁ ℝ} {L₂ : Matrix ι κ₂ ℝ} (h₁ : IsKalmanGain H₁ P R₁ K₁)
    (h₂ : IsKalmanGain H₂ (P - K₁ * H₁ * P) R₂ K₂) (g₂ : IsKalmanGain H₂ P R₂ L₂)
    (g₁ : IsKalmanGain H₁ (P - L₂ * H₂ * P) R₁ L₁) (m : ι → ℝ) (z₁ : κ₁ → ℝ) (z₂ : κ₂ → ℝ) :
    (m + K₁ *ᵥ (z₁ - H₁ *ᵥ m)) + K₂ *ᵥ (z₂ - H₂ *ᵥ (m + K₁ *ᵥ (z₁ - H₁ *ᵥ m))) =
      (m + L₂ *ᵥ (z₂ - H₂ *ᵥ m)) + L₁ *ᵥ (z₁ - H₁ *ᵥ (m + L₂ *ᵥ (z₂ - H₂ *ᵥ m))) := by
  have hS : (innovationCov (fromRows H₁ H₂) P (fromBlocks R₁ 0 0 R₂)).PosDef := by
    refine innovationCov_posDef _ hP ?_
    rw [posDef_iff_dotProduct_mulVec]
    constructor
    · rw [IsHermitian, fromBlocks_conjTranspose, hR₁.isHermitian.eq, hR₂.isHermitian.eq]; simp
    · intro x hx
      rw [fromBlocks_mulVec, ← Sum.elim_comp_inl_inr x]
      simp only [star_trivial, sumElim_dotProduct_sumElim, zero_mulVec, add_zero, zero_add,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      have n₁ := hR₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
      have n₂ := hR₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      rw [star_trivial] at n₁ n₂
      by_cases h : x ∘ Sum.inl = 0
      · have h' : x ∘ Sum.inr ≠ 0 := fun h' => hx (by
          ext i; cases i with
          | inl i => exact congrFun h i
          | inr i => exact congrFun h' i)
        have := hR₂.dotProduct_mulVec_pos h'
        rw [star_trivial] at this
        linarith
      · have := hR₁.dotProduct_mulVec_pos h
        rw [star_trivial] at this
        linarith
  -- the gain of both together, from the other order
  have hg : IsKalmanGain (fromRows H₁ H₂) P (fromBlocks R₁ 0 0 R₂)
      (fromCols L₁ (L₂ - L₁ * H₁ * L₂)) := by
    have := sequential_isKalmanGain g₂ g₁
    rw [IsKalmanGain, innovationCov_fromRows, transpose_fromRows, mul_fromCols,
      fromCols_mul_fromBlocks] at this ⊢
    obtain ⟨e₂, e₁⟩ := (fromCols_ext_iff _ _ _ _).mp this
    rw [add_comm, e₁, add_comm, e₂]
  have e := kalmanGain_unique hS (sequential_isKalmanGain h₁ h₂) hg
  obtain ⟨e₁, e₂⟩ := (fromCols_ext_iff _ _ _ _).mp e
  rw [← sequential_mean, e]
  have e : Sum.elim z₁ z₂ - fromRows H₁ H₂ *ᵥ m = Sum.elim (z₁ - H₁ *ᵥ m) (z₂ - H₂ *ᵥ m) := by
    rw [fromRows_mulVec]
    ext i; cases i <;> simp
  rw [e, fromCols_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, mulVec_add, mulVec_sub,
    ← mulVec_mulVec]
  abel

end General

/-! ## One dimension, with rational numbers -/

/-- Mean and variance after an observation `z` with the variance `s`. -/
def update₁ (s : ℚ) (x : ℚ × ℚ) (z : ℚ) : ℚ × ℚ :=
  (x.1 + x.2 / (x.2 + s) * (z - x.1), x.2 * s / (x.2 + s))

/-- The same with an innovation `r` from somewhere else. -/
def updateWith (s : ℚ) (x : ℚ × ℚ) (r : ℚ) : ℚ × ℚ :=
  (x.1 + x.2 / (x.2 + s) * r, x.2 * s / (x.2 + s))

/-- The same with a test: refused if `(z - m)² > γ (P + s)`. -/
def gated (γ s : ℚ) (x : ℚ × ℚ) (z : ℚ) : ℚ × ℚ :=
  if (z - x.1) ^ 2 ≤ γ * (x.2 + s) then update₁ s x z else x

/-- **Stale innovations**: prior `N(0, 1)`, two observations `1` with variance `1`. Right is `2/3`,
stale innovations give `5/6`, with the same variance `1/3`. -/
theorem stale_counterexample :
    update₁ 1 (update₁ 1 (0, 1) 1) 1 = (2 / 3, 1 / 3) ∧
      updateWith 1 (updateWith 1 (0, 1) 1) 1 = (5 / 6, 1 / 3) := by
  constructor <;> norm_num [update₁, updateWith]

/-- After `n` stale innovations of `1` the variance is `1 / (n + 1)` and the mean the sum of
`1/2 + 1/3 + … + 1/(n+1)`. -/
theorem stale_iterate (n : ℕ) : (fun x => updateWith 1 x 1)^[n] (0, 1) =
    (∑ i ∈ Finset.range n, 1 / ((i : ℚ) + 2), 1 / ((n : ℚ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
    rw [Function.iterate_succ_apply', ih, updateWith, Finset.sum_range_succ]
    refine Prod.ext ?_ ?_ <;> simp only <;> push_cast <;> field_simp <;> ring

/-- **They have no bound**, although prior and all observations lie in `[0, 1]`. -/
theorem stale_unbounded (M : ℚ) : ∃ n, M < ((fun x => updateWith 1 x 1)^[n] (0, 1)).1 := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop ((M : ℝ) + 1)
  obtain ⟨n, hn, h1⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  refine ⟨k, ?_⟩
  rw [stale_iterate]
  rw [Finset.sum_range_succ'] at hn
  have e : ∑ i ∈ Finset.range k, (1 : ℝ) / ((i + 1 : ℕ) + 1) =
      ((∑ i ∈ Finset.range k, 1 / ((i : ℚ) + 2) : ℚ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at hn
  have e0 : (1 : ℝ) / ((0 : ℕ) + 1) = 1 := by norm_num
  rw [e0] at hn
  exact (Rat.cast_lt (K := ℝ)).mp (by linarith)

/-- **With stale innovations the order matters**: `1` and `0`, or `0` and `1`; right is `1/3`. -/
theorem stale_order_counterexample :
    (updateWith 1 (updateWith 1 (0, 1) 1) 0).1 = 1 / 2 ∧
      (updateWith 1 (updateWith 1 (0, 1) 0) 1).1 = 1 / 3 ∧
      (update₁ 1 (update₁ 1 (0, 1) 1) 0).1 = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [update₁, updateWith]

/-- **With a test the order matters**, fresh innovations or not: `2` and `-2`, `γ = 2`. Whichever
comes first is accepted, and the other one refused. -/
theorem gate_order_counterexample :
    gated 2 1 (gated 2 1 (0, 1) 2) (-2) = (1, 1 / 2) ∧
      gated 2 1 (gated 2 1 (0, 1) (-2)) 2 = (-1, 1 / 2) := by
  constructor <;> norm_num [gated, update₁]

/-- **If both orders accept both observations**, the order does not matter. -/
theorem gate_order_of_accepted {γ s₁ s₂ m P z₁ z₂ : ℚ} (hP : 0 < P) (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (a₁ : (z₁ - m) ^ 2 ≤ γ * (P + s₁)) (a₂ : (z₂ - m) ^ 2 ≤ γ * (P + s₂))
    (b₂ : (z₂ - (update₁ s₁ (m, P) z₁).1) ^ 2 ≤ γ * ((update₁ s₁ (m, P) z₁).2 + s₂))
    (b₁ : (z₁ - (update₁ s₂ (m, P) z₂).1) ^ 2 ≤ γ * ((update₁ s₂ (m, P) z₂).2 + s₁)) :
    gated γ s₂ (gated γ s₁ (m, P) z₁) z₂ = gated γ s₁ (gated γ s₂ (m, P) z₂) z₁ := by
  have e₁ : gated γ s₁ (m, P) z₁ = update₁ s₁ (m, P) z₁ := ite_eq_left a₁
  have e₂ : gated γ s₂ (m, P) z₂ = update₁ s₂ (m, P) z₂ := ite_eq_left a₂
  rw [e₁, e₂, gated, gated, ite_eq_left b₂, ite_eq_left b₁]
  have p₁ : P + s₁ ≠ 0 := by positivity
  have p₂ : P + s₂ ≠ 0 := by positivity
  have p₃ : P * s₁ / (P + s₁) + s₂ ≠ 0 := by positivity
  have p₄ : P * s₂ / (P + s₂) + s₁ ≠ 0 := by positivity
  have p₅ : P * s₁ + s₂ * (P + s₁) ≠ 0 := by positivity
  have p₆ : P * s₂ + s₁ * (P + s₂) ≠ 0 := by positivity
  simp only [update₁]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

end StateEstimation.Kalman
