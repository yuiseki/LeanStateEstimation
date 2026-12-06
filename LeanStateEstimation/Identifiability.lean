import Goal

/-!
# Information and identifiability (`Goal.lean`, sections A and E)

Each target statement is `type_of%` of the frozen theorem in `Goal.lean`.
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace StateEstimation.Proved

theorem recoverable_iff_determines :
    type_of% @StateEstimation.Goal.recoverable_iff_determines := by
  intro X Y Z _ h g
  constructor
  · rintro ⟨d, hd⟩ x x' hxx
    rw [← hd x, ← hd x', hxx]
  · intro hdet
    classical
    refine ⟨fun y => if hy : ∃ x, h x = y then g hy.choose else Classical.arbitrary Z,
      fun x => ?_⟩
    have hex : ∃ x', h x' = h x := ⟨x, rfl⟩
    dsimp only
    split_ifs
    exact hdet _ _ hex.choose_spec

theorem state_recoverable_iff_injective :
    type_of% @StateEstimation.Goal.state_recoverable_iff_injective := by
  intro X Y _ h
  exact (recoverable_iff_determines h id).trans
    ⟨fun hd x x' e => hd x x' e, fun hi x x' e => hi e⟩

theorem determines_of_coarsen : type_of% @StateEstimation.Goal.determines_of_coarsen := by
  intro X Y Z W h c g hc x x' e
  exact hc x x' (congrArg c e)

theorem obsEquiv_postprocess : type_of% @StateEstimation.Goal.obsEquiv_postprocess := by
  intro X Y Z _ _ _ O D x x' h
  unfold ObsEquiv at h ⊢
  rw [Kernel.comp_apply, Kernel.comp_apply, h]

theorem distinguishes_of_exact_decoder :
    type_of% @StateEstimation.Goal.distinguishes_of_exact_decoder := by
  intro X Y _ _ _ O D h x x' hxx
  have h1 : ObsEquiv (D ∘ₖ O) x x' := obsEquiv_postprocess O D hxx
  unfold ObsEquiv at h1
  rw [h, Kernel.id_apply, Kernel.id_apply] at h1
  have h2 := congrArg (fun m : Measure X => m {x}) h1
  by_contra hne
  have hne' : x' ∉ ({x} : Set X) := fun hmem => hne (Set.mem_singleton_iff.mp hmem).symm
  simp [hne'] at h2

theorem bayesRisk_eq_of_mutual_postprocess :
    type_of% @StateEstimation.Goal.bayesRisk_eq_of_mutual_postprocess := by
  intro X Y Z A _ _ _ _ O P D E _ _ hP hO loss μ
  refine le_antisymm ?_ ?_
  · calc bayesRisk loss O μ ≤ bayesRisk loss (D ∘ₖ O) μ :=
          bayesRisk_le_bayesRisk_comp loss O μ D
      _ = bayesRisk loss P μ := by rw [← hP]
  · calc bayesRisk loss P μ ≤ bayesRisk loss (E ∘ₖ P) μ :=
          bayesRisk_le_bayesRisk_comp loss P μ E
      _ = bayesRisk loss O μ := by rw [← hO]

theorem product_observation : type_of% @StateEstimation.Goal.product_observation := by
  refine ⟨⟨id, fun x => rfl⟩, fun h => ?_⟩
  have := h (0, 0) (0, 1) rfl
  simp at this

theorem product_full_observation :
    type_of% @StateEstimation.Goal.product_full_observation :=
  ⟨id, fun _ => rfl⟩

end StateEstimation.Proved
