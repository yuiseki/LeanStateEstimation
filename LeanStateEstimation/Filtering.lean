import Goal

/-!
# History-dependent filtering (`Goal.lean`, section C)
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace StateEstimation.Proved

section Filtering
variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

theorem stepJoint_apply : type_of% @StateEstimation.Goal.stepJoint_apply := by
  intro H X Y _ _ _ B T O _ _ _ h
  unfold stepJoint
  rw [Kernel.map_apply _ measurable_swap]
  congr 1
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  rfl

theorem stepJoint_fst : type_of% @StateEstimation.Goal.stepJoint_fst := by
  intro H X Y _ _ _ B T O _ _ _
  ext h : 1
  rw [Kernel.fst_apply, stepJoint_apply]
  change ((predict B T h ⊗ₘ O).map Prod.swap).fst = _
  rw [Measure.fst_map_swap, Measure.snd_compProd]
  unfold nextObservation
  rw [Kernel.comp_apply]

theorem filterStep_disintegrates :
    type_of% @StateEstimation.Goal.filterStep_disintegrates := by
  intro H X Y _ _ _ B T O _ _ _ _ _ _
  rw [← stepJoint_fst B T O]
  exact Kernel.disintegrate (stepJoint B T O) (stepJoint B T O).condKernel

theorem filterStep_ae_posterior :
    type_of% @StateEstimation.Goal.filterStep_ae_posterior := by
  intro H X Y _ _ _ B T O _ _ _ _ _ _ h
  have h1 := Kernel.condKernel_apply_eq_condKernel (stepJoint B T O) h
  rw [stepJoint_fst B T O] at h1
  have h2 : ((stepJoint B T O h).condKernel : Y → Measure X) =
      (posterior O (predict B T h) : Y → Measure X) := by
    unfold posterior
    congr 2
    exact stepJoint_apply B T O h
  rw [h2] at h1
  exact h1

theorem filterStep_joint_law : type_of% @StateEstimation.Goal.filterStep_joint_law := by
  intro H X Y _ _ _ B T O _ _ _ _ _ _ ν _
  conv_lhs => rw [← filterStep_disintegrates B T O]
  exact Measure.compProd_assoc

theorem filterStep_average : type_of% @StateEstimation.Goal.filterStep_average := by
  intro H X Y _ _ _ B T O _ _ _ _ _ _ h
  have hae := filterStep_ae_posterior B T O h
  have h1 : (Kernel.comap (filterStep B T O) (fun y : Y => (h, y)) measurable_prodMk_left)
        ∘ₘ nextObservation B T O h =
      (posterior O (predict B T h)) ∘ₘ nextObservation B T O h :=
    Measure.comp_congr (by
      filter_upwards [hae] with y hy
      rw [Kernel.comap_apply]
      exact hy)
  rw [h1]
  have h2 : nextObservation B T O h = O ∘ₘ predict B T h := by
    unfold nextObservation
    rw [Kernel.comp_apply]
  rw [h2]
  exact posterior_comp_self

end Filtering

end StateEstimation.Proved
