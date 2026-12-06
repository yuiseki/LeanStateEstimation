import Goal

/-!
# Bayesian inversion and exact observations (`Goal.lean`, section B)
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace StateEstimation.Proved

theorem posterior_of_leftInverse :
    type_of% @StateEstimation.Goal.posterior_of_leftInverse := by
  intro X Y _ _ _ _ μ _ h d hh hd hinv
  have hκ : (Kernel.deterministic h hh) ∘ₘ μ = μ.map h :=
    Measure.deterministic_comp_eq_map hh
  have key : ((Kernel.deterministic h hh) ∘ₘ μ) ⊗ₘ Kernel.deterministic d hd =
      (μ ⊗ₘ Kernel.deterministic h hh).map Prod.swap := by
    rw [hκ, Measure.compProd_deterministic, Measure.compProd_deterministic,
      Measure.map_map (by fun_prop) hh, Measure.map_map measurable_swap (by fun_prop)]
    congr 1
    funext x
    simp [hinv x]
  have h1 := ae_eq_posterior_of_compProd_eq key
  rw [hκ] at h1
  exact h1.symm

theorem posterior_atom : type_of% @StateEstimation.Goal.posterior_atom := by
  intro X Y _ _ _ _ _ μ _ O _ y hy s hs
  have hfst : ((μ ⊗ₘ O).map Prod.swap).fst = O ∘ₘ μ := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]
  have h1 := Measure.IsCondKernel.apply_of_ne_zero ((μ ⊗ₘ O).map Prod.swap)
    ((μ ⊗ₘ O).map Prod.swap).condKernel (x := y) (by rw [hfst]; exact hy) s
  rw [hfst] at h1
  have h2 : ((μ ⊗ₘ O).map Prod.swap) ({y} ×ˢ s) = ∫⁻ x in s, O x {y} ∂μ := by
    rw [Measure.map_apply measurable_swap ((measurableSet_singleton y).prod hs),
      Set.preimage_swap_prod,
      Measure.compProd_apply_prod hs (measurableSet_singleton y)]
  rw [h2] at h1
  exact h1

end StateEstimation.Proved
