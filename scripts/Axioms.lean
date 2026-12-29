import LeanStateEstimation

/-! Axiom audit of the 21 proved targets. Every line must list only
`propext`, `Classical.choice`, `Quot.sound` (or a subset). Run:
`lake env lean scripts/Axioms.lean` -/

#print axioms StateEstimation.Proved.recoverable_iff_determines
#print axioms StateEstimation.Proved.state_recoverable_iff_injective
#print axioms StateEstimation.Proved.determines_of_coarsen
#print axioms StateEstimation.Proved.obsEquiv_postprocess
#print axioms StateEstimation.Proved.distinguishes_of_exact_decoder
#print axioms StateEstimation.Proved.bayesRisk_eq_of_mutual_postprocess
#print axioms StateEstimation.Proved.posterior_of_leftInverse
#print axioms StateEstimation.Proved.posterior_atom
#print axioms StateEstimation.Proved.stepJoint_apply
#print axioms StateEstimation.Proved.stepJoint_fst
#print axioms StateEstimation.Proved.filterStep_disintegrates
#print axioms StateEstimation.Proved.filterStep_ae_posterior
#print axioms StateEstimation.Proved.filterStep_joint_law
#print axioms StateEstimation.Proved.filterStep_average
#print axioms StateEstimation.Proved.squaredRisk_decomposition
#print axioms StateEstimation.Proved.estimate_optimal
#print axioms StateEstimation.Proved.estimate_unique
#print axioms StateEstimation.Proved.information_gain_identity
#print axioms StateEstimation.Proved.zero_risk_iff_measurable
#print axioms StateEstimation.Proved.product_observation
#print axioms StateEstimation.Proved.product_full_observation

/-! Everything added since v0, without listing it: every declaration of the namespace
`StateEstimation` outside the frozen `StateEstimation.Goal` must depend on the standard axioms
only. A violation is an error. -/

open Lean Elab Command in
run_cmd liftTermElabM do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (`StateEstimation).isPrefixOf n && !(`StateEstimation.Goal).isPrefixOf n then acc.push n
    else acc
  if names.size < 100 then
    throwError "only {names.size} declarations found: the audit is not looking at the library"
  for n in names do
    for a in ← collectAxioms n do
      unless allowed.contains a do
        logError m!"{n} depends on the axiom {a}"
  logInfo m!"{names.size} declarations checked"
