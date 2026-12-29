import LeanStateEstimation.Kalman.Covariance

/-!
# Gating: refusing observations that do not fit

An observation is refused when `rᵀ S⁻¹ r` exceeds a threshold, `r` being its difference from
the prediction and `S` the innovation covariance.

* `le_mahal`, `mahal_antitone`: a larger covariance gives a smaller statistic.
* `integral_mahal`: with the right covariance the statistic has mean `card κ`.
* `gate_false_refusal_le`: so a correct observation is refused with probability at most
  `card κ / γ`.  This bound uses second moments only, and is far from sharp for a Gaussian.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace StateEstimation.Kalman

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The gating statistic `rᵀ S⁻¹ r`. -/
noncomputable def mahal (r : κ → ℝ) (S : Matrix κ κ ℝ) : ℝ := r ⬝ᵥ S⁻¹ *ᵥ r

theorem mahal_nonneg {S : Matrix κ κ ℝ} (hS : S.PosDef) (r : κ → ℝ) : 0 ≤ mahal r S := by
  have h := hS.inv.posSemidef.dotProduct_mulVec_nonneg r
  rwa [star_trivial] at h

theorem mahal_smul {S : Matrix κ κ ℝ} (hS : S.PosDef) (r : κ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    mahal r (c • S) = c⁻¹ * mahal r S := by
  have h : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have h2 : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_nonsing_inv _ h, one_smul]
  rw [mahal, h2, smul_mulVec, dotProduct_smul, smul_eq_mul, mahal]

/-- `rᵀ S⁻¹ r` bounds `2 uᵀ r - uᵀ S u` for every `u`. -/
theorem le_mahal {S : Matrix κ κ ℝ} (hS : S.PosDef) (r u : κ → ℝ) :
    2 * (u ⬝ᵥ r) - u ⬝ᵥ S *ᵥ u ≤ mahal r S := by
  have hu : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have h := hS.posSemidef.dotProduct_mulVec_nonneg (u - S⁻¹ *ᵥ r)
  have h1 : S *ᵥ S⁻¹ *ᵥ r = r := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 : (S⁻¹ *ᵥ r) ⬝ᵥ S *ᵥ u = u ⬝ᵥ r := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_eq hS.posSemidef, h1, dotProduct_comm]
  simp only [star_trivial, mulVec_sub, h1, sub_dotProduct, dotProduct_sub, h2] at h
  rw [mahal, dotProduct_comm r]
  linarith

theorem mahal_eq {S : Matrix κ κ ℝ} (hS : S.PosDef) (r : κ → ℝ) :
    mahal r S = 2 * ((S⁻¹ *ᵥ r) ⬝ᵥ r) - (S⁻¹ *ᵥ r) ⬝ᵥ S *ᵥ (S⁻¹ *ᵥ r) := by
  have hu : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, mahal, dotProduct_comm r]
  ring

/-- **A larger covariance makes the gate looser.** -/
theorem mahal_antitone {S T : Matrix κ κ ℝ} (hS : S.PosDef) (hT : T.PosDef)
    (h : (T - S).PosSemidef) (r : κ → ℝ) : mahal r T ≤ mahal r S := by
  have h1 := h.dotProduct_mulVec_nonneg (T⁻¹ *ᵥ r)
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at h1
  rw [mahal_eq hT]
  linarith [le_mahal hS r (T⁻¹ *ᵥ r)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : κ → Ω → ℝ} {S : Matrix κ κ ℝ}

theorem integrable_mahal (hr : ∀ i, MemLp (r i) 2 P) :
    Integrable (fun ω => mahal (fun i => r i ω) S) P := by
  simp only [mahal, dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact (((hr i).integrable_mul (hr j)).const_mul (S⁻¹ i j)).congr
    (.of_forall fun ω => by simp only [Pi.mul_apply]; ring)

/-- **With the right covariance the statistic has the number of components as its mean.** -/
theorem integral_mahal (hr : ∀ i, MemLp (r i) 2 P) (hS : S.PosDef)
    (h : ∀ i j, ∫ ω, r i ω * r j ω ∂P = S i j) :
    ∫ ω, mahal (fun i => r i ω) S ∂P = Fintype.card κ := by
  have hi : ∀ i j, Integrable (fun ω => r i ω * (S⁻¹ i j * r j ω)) P := fun i j =>
    (((hr i).integrable_mul (hr j)).const_mul (S⁻¹ i j)).congr
      (.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  have hu : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  simp only [mahal, dotProduct, mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have h2 : ∀ i, ∫ ω, ∑ j, r i ω * (S⁻¹ i j * r j ω) ∂P = (S⁻¹ * S) i i := by
    intro i
    rw [integral_finsetSum _ fun j _ => hi i j, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← congrFun (congrFun (transpose_eq hS.posSemidef) j) i, transpose_apply, ← h,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by ring)
  simp only [h2, nonsing_inv_mul _ hu, one_apply_eq]
  simp

/-- **How often a gate refuses a correct observation**, at most. -/
theorem gate_false_refusal_le (hr : ∀ i, MemLp (r i) 2 P) (hS : S.PosDef)
    (h : ∀ i j, ∫ ω, r i ω * r j ω ∂P = S i j) {γ : ℝ} (hγ : 0 < γ) :
    P.real {ω | γ ≤ mahal (fun i => r i ω) S} ≤ Fintype.card κ / γ := by
  rw [le_div_iff₀ hγ, mul_comm, ← integral_mahal hr hS h]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => mahal_nonneg hS _)
    (integrable_mahal hr) γ

end StateEstimation.Kalman
