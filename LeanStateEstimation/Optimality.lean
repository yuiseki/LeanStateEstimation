import Goal

/-!
# Optimal squared-error estimation in `L²` (`Goal.lean`, section D)
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace StateEstimation.Proved

section L2
variable {Ω E : Type*} {m₀ m m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The estimate is measurable for the available information, up to null sets. -/
theorem aestronglyMeasurable_estimate (hm : m ≤ m₀) (f : Lp E 2 μ) :
    AEStronglyMeasurable[m] (estimate hm f : Ω → E) μ :=
  aestronglyMeasurable_condExpL2 hm f

/-- The estimation error is orthogonal to every estimator using the information. -/
theorem inner_error_eq_zero (hm : m ≤ m₀) (f w : Lp E 2 μ)
    (hw : AEStronglyMeasurable[m] (w : Ω → E) μ) :
    inner ℝ (f - estimate hm f) w = 0 := by
  rw [inner_sub_left, sub_eq_zero]
  exact (inner_condExpL2_eq_inner_fun hm f w hw).symm

theorem squaredRisk_decomposition :
    type_of% @StateEstimation.Goal.squaredRisk_decomposition := by
  intro Ω E m₀ m μ _ _ _ hm f g hg
  have hsub : AEStronglyMeasurable[m] ((estimate hm f - g : Lp E 2 μ) : Ω → E) μ :=
    ((aestronglyMeasurable_estimate hm f).sub hg).congr (Lp.coeFn_sub _ _).symm
  have horth := inner_error_eq_zero hm f (estimate hm f - g) hsub
  have hsplit : f - g = (f - estimate hm f) + (estimate hm f - g) := by abel
  unfold squaredRisk
  rw [hsplit, norm_add_sq_real, horth]
  ring

theorem estimate_optimal : type_of% @StateEstimation.Goal.estimate_optimal := by
  intro Ω E m₀ m μ _ _ _ hm f g hg
  rw [squaredRisk_decomposition hm f g hg]
  have : 0 ≤ squaredRisk (estimate hm f) g := sq_nonneg _
  linarith

theorem estimate_unique : type_of% @StateEstimation.Goal.estimate_unique := by
  intro Ω E m₀ m μ _ _ _ hm f g hg heq
  have h := squaredRisk_decomposition hm f g hg
  have h0 : squaredRisk (estimate hm f) g = 0 := by linarith
  unfold squaredRisk at h0
  have h1 : estimate hm f - g = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
  exact (sub_eq_zero.mp h1).symm

theorem information_gain_identity :
    type_of% @StateEstimation.Goal.information_gain_identity := by
  intro Ω E m₀ m₁ m₂ μ _ _ _ h₁ h₂ h₁₂ f
  exact squaredRisk_decomposition h₂ f (estimate h₁ f)
    ((aestronglyMeasurable_estimate h₁ f).mono h₁₂)

theorem zero_risk_iff_measurable :
    type_of% @StateEstimation.Goal.zero_risk_iff_measurable := by
  intro Ω E m₀ m μ _ _ _ hm f
  constructor
  · intro h
    unfold squaredRisk at h
    have h1 : f - estimate hm f = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
    have h2 : f = estimate hm f := sub_eq_zero.mp h1
    have h3 := aestronglyMeasurable_estimate hm f
    rw [← h2] at h3
    exact h3
  · intro h
    have h1 := estimate_optimal hm f f h
    have h2 : squaredRisk f f = 0 := by simp [squaredRisk]
    have h3 : 0 ≤ squaredRisk f (estimate hm f) := sq_nonneg _
    linarith

end L2

end StateEstimation.Proved
