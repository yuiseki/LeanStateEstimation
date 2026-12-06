# INDEX — LeanStateEstimation v0

Read this file and Goal.lean, then execute the proof mission as in
LeanVerifiedOptimization and LeanGeometricRigidity. Do not switch models,
survey the other yuiseki repositories, or redesign the mathematical targets.
The purpose is a reusable foundation for inference about hidden states, not a
particular sensor, robot, physical system, or estimation algorithm.

## 1. Environment and freeze

- Lean / Mathlib: v4.35.0. Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Additional dependencies: none. The supplied Lake configuration and stub root
  module are ready to initialize. Use `lake exe cache get` if necessary.
- Frozen specification: `Goal.lean`, 21 theorem statements in `StateEstimation.Goal`.
- SHA-256 (frozen after the preflight repair of 2026-12-06, see `docs/preflight.md`):
  242db8babe5b3c0575c00714f27f9634f86e5ac09903b4f6460165ecc3ed0379
- SHA-256 as distributed, before the repair:
  ac8fbd376fae6270172b7d871e4809a57c07e0cd5497b7bc1e267592e93457fb
- New code: Apache-2.0, unless an existing repository license requires otherwise.
- Resource envelope: use the same limits as the previous projects if available
  (MemoryMax=16G, MemorySwapMax=0, CPUQuota=800%). Avoid parallel heavy Lean runs.

The specification was prepared from the pinned Mathlib source, but has not
been elaborated in a Lean environment. Run `lake env lean Goal.lean` after
installing dependencies. Expected: exit 0, only the 21 frozen `sorry` warnings.
Mechanical repairs of notation, imports, explicit instance/type arguments,
and definitional elaboration are allowed before the freeze, ONLY if they
preserve mathematical meaning. Record the exact diff and update the hash
before starting proofs. A mathematical change requires stopping and reporting
it; never weaken a theorem or silently omit a difficult goal.

## 2. Design choices and scope

- `Determines h g` means g is constant on every fiber of h; `Recoverable`
  allows a total set-theoretic decoder. No measurability is claimed in these
  two definitions. The stochastic recovery theorem separately requires a
  measurable singleton class, and the exact posterior theorem assumes a
  measurable left inverse. Do not confuse pairwise distinct observation laws
  with exact recovery from a single random observation.
- The Mathlib-native model uses `Kernel`, `IsMarkovKernel`, `Measure`,
  `posterior`, and `condKernel`, rather than a new probability representation.
  No need to reproduce the finite matrix Bayes filter of LeanSymbolEmergence.
- For the history-dependent filter, H is arbitrary, B : H -> law(X), T is the
  next-state kernel, and O is the observation kernel. The generative assumption
  is that the transition and observation depend only on the indicated state.
  The joint law is ordered (new observation, new state), and the updated
  belief is a kernel on (old history, new observation). Conditional kernels
  require standard Borel/nonempty X and `CountableOrCountablyGenerated H Y`.
  No pointwise uniqueness at zero-probability observations is claimed.
- In the L2 part, the state being estimated is a Hilbert-space-valued random
  variable, and information is a sub-sigma-algebra. L2 elements are equivalence
  classes, not arbitrary pointwise representatives. Squared risk is the
  square of the L2 norm, i.e. integrated squared error, expectation for a
  probability measure. This approach avoids repeated Bochner-integral
  bookkeeping. Information gain here is reduction of optimal squared error,
  not Shannon mutual information. No claim that posterior uncertainty decreases
  for every individual observation.
- v0 does NOT include Kalman recursion, Gaussian conditioning, linear-system
  observability, infinite trajectories, general smoothing, measurable selection,
  or convergence of nonlinear filters. Those are useful later extensions.

## 3. Proof order and hints

All names below refer to targets in `StateEstimation.Goal`. Suggested files:
`Identifiability.lean` (A), `Bayesian.lean` (B), `Filtering.lean` (C),
`Optimality.lean` (D), `Examples.lean` (E), inside `LeanStateEstimation/`.

| Target | Proof route |
|---|---|
| recoverable_iff_determines | Forward by congrArg decoder. Reverse: classical choose a preimage for each y in range h, assign g of that preimage; outside the range use Classical.choice of Nonempty Z. Fiber constancy makes the choice independent of representative. |
| state_recoverable_iff_injective | Apply previous equivalence to id. |
| determines_of_coarsen | Apply hc to congrArg c of the original equality. |
| obsEquiv_postprocess | Unfold ObsEquiv and Kernel.comp_apply; rewrite equality of measures. No Markov hypotheses needed. |
| distinguishes_of_exact_decoder | Apply obsEquiv_postprocess and rewrite h. Kernel.id is Dirac; apply equality of Dirac measures to {x} using measurable singleton, or find Measure.dirac_injective. |
| bayesRisk_eq_of_mutual_postprocess | Two directions of bayesRisk_le_bayesRisk_comp; rewrite only the correct side of each inequality. |
| posterior_of_leftInverse | Use ae_eq_posterior_of_compProd_eq (symmetry as needed). Rewrite O ∘ₘ μ as μ.map h using Measure.deterministic_comp_eq_map; rewrite each compProd of a deterministic kernel as a map (Measure.compProd_deterministic). Apply Measure.map_map and hinv to see both sides equal μ.map (fun x => (h x, x)). |
| posterior_atom | Let ρ = (μ ⊗ₘ O).map Prod.swap; ρ.fst = O ∘ₘ μ via fst_map_swap and snd_compProd. Use Measure.condKernel_apply_of_ne_zero or Measure.IsCondKernel.apply_of_ne_zero. Evaluate ρ ({y} ×ˢ s) with Measure.map_apply and Measure.compProd_apply_prod. This is NOT the density formula at a null singleton. |
| stepJoint_apply | Unfold stepJoint; Kernel.map_apply measurable_swap; prove equality before swap by Measure.ext on measurable sets. Kernel.compProd_apply and Measure.compProd_apply give the same integrand because O.comap Prod.snd evaluated at (h,x) equals O x. |
| stepJoint_fst | Use Kernel.ext, Kernel.fst_apply, stepJoint_apply, Measure.fst_map_swap, Measure.snd_compProd, Kernel.comp_apply. |
| filterStep_disintegrates | Rewrite nextObservation as stepJoint.fst, unfold filterStep, use Kernel.disintegrate. |
| filterStep_ae_posterior | Use Kernel.condKernel_apply_eq_condKernel (stepJoint B T O) h; rewrite first marginal and stepJoint_apply. ProbabilityTheory.posterior is the measure condKernel of the swapped joint measure. |
| filterStep_joint_law | Substitute filterStep_disintegrates in reverse on LHS, then Measure.compProd_assoc. |
| filterStep_average | Apply filterStep_ae_posterior to replace the comapped filter a.e. under nextObservation h, use posterior_comp_self. If no ready comp_congr lemma, ext measurable s, use Measure.bind_apply and lintegral_congr_ae, extracting equality at s from the a.e. measure equality. |
| squaredRisk_decomposition | Let p=estimate hm f. p is a.e. m-strongly measurable. inner_condExpL2_eq_inner_fun for g and p gives inner (f-p) (p-g)=0 via inner_sub_left/right. Expand f-g=(f-p)+(p-g); apply real inner-product Pythagoras or norm_add_sq_real. |
| estimate_optimal | Risk decomposition and nonnegativity of squared norm. |
| estimate_unique | Risk decomposition forces squared norm of p-g to be zero; norm_eq_zero then sub_eq_zero. |
| information_gain_identity | Estimate under m1 is a.e. m1-measurable by aestronglyMeasurable_condExpL2, hence m2-measurable by monotonicity. Apply squaredRisk_decomposition at m2. |
| zero_risk_iff_measurable | Forward: norm=0 yields f=estimate, which is a.e. m-measurable. Reverse: apply estimate_optimal with g=f, then nonnegativity. |
| product_observation | Witness id for first coordinate. Compare (0,0) and (0,1) to refute Determines for snd. |
| product_full_observation | Witness id; product eta. |

## 4. Mathlib source index (v4.35.0)

The declarations below were inspected in the pinned source. Names/argument
orders can be resolved with `#check`, `#find`, `exact?` or targeted `rg`.
Do not spend the context budget reading all of Mathlib.

Paths are relative to `.lake/packages/mathlib/Mathlib/`.

| Source | Declaration / usage |
|---|---|
| Probability/Kernel/Defs.lean:55,144 | Kernel α β, IsMarkovKernel κ; coercion to measure-valued function |
| Probability/Kernel/Basic.lean:58–83 | Kernel.deterministic, deterministic_apply, deterministic_apply', Markov instance |
| Probability/Kernel/Composition/Comp.lean:57–60,144 | Kernel.comp_apply, comp_apply', comp_assoc |
| Probability/Kernel/Composition/MapComap.lean:64–70 | Kernel.map_apply, map_apply'; also comap_apply in same file |
| Probability/Kernel/Composition/CompProd.lean:89,565 | Kernel.compProd_apply, fst_compProd |
| Probability/Kernel/Composition/MeasureComp.lean:30,45,131 | Measure.comp_assoc, snd_compProd, compProd_deterministic |
| Probability/Kernel/Composition/MeasureCompProd.lean:60,68,170,229 | Measure.compProd_apply, compProd_apply_prod, fst_compProd, compProd_assoc |
| Probability/Kernel/Disintegration/Basic.lean:~47,~90,~126 | Measure.disintegrate, Measure.IsCondKernel.apply_of_ne_zero, Kernel.disintegrate |
| Probability/Kernel/Disintegration/StandardBorel.lean:396–418 | Kernel.condKernel, IsMarkovKernel and IsCondKernel instances |
| Probability/Kernel/Disintegration/Unique.lean:~151–168 | Kernel.condKernel_apply_eq_condKernel: for each a, conditional law on (a,b) equals (κ a).condKernel a.e. in κ.fst a |
| Probability/Kernel/Posterior.lean:70,81,113,125,186 | posterior, compProd_posterior_eq_map_swap, ae_eq_posterior_of_compProd_eq, posterior_comp_self, posterior_comp |
| Probability/Kernel/CondDistrib.lean:82,164,193,382 | compProd_map_condDistrib, condDistrib_ae_eq_of_measure_eq_compProd, condDistrib_comp_self, condExp_ae_eq_integral_condDistrib' |
| Probability/Decision/Risk/Basic.lean:239–263 | bayesRisk_le_bayesRisk_comp, bayesRisk_le_bayesRisk_map, bayesRisk_compProd_le_bayesRisk |
| MeasureTheory/Function/ConditionalExpectation/CondexpL2.lean:68,74,124 | condExpL2 E ℝ hm f (coerce to Lp E 2 μ), aestronglyMeasurable_condExpL2, inner_condExpL2_eq_inner_fun |
| MeasureTheory/Function/ConditionalExpectation/Basic.lean:344,390,399 | condExp_condExp_of_le, MemLp.condExpL2_ae_eq_condExp', MemLp.condExpL2_ae_eq_condExp |

Exact core signatures (abridged implicit parameters):

```
Kernel.comp_apply (η : Kernel β γ) (κ : Kernel α β) (a : α) :
  (η ∘ₖ κ) a = (κ a).bind η

Kernel.compProd_apply (hs : MeasurableSet s) (κ : Kernel α β)
    [IsSFiniteKernel κ] (η : Kernel (α × β) γ) [IsSFiniteKernel η] (a : α) :
  (κ ⊗ₖ η) a s = ∫⁻ b, η (a,b) (Prod.mk b ⁻¹' s) ∂κ a

Measure.compProd_assoc :
  (μ ⊗ₘ (κ ⊗ₖ η)).map MeasurableEquiv.prodAssoc.symm = μ ⊗ₘ κ ⊗ₘ η

Kernel.disintegrate [κ.IsCondKernel κCond] : κ.fst ⊗ₖ κCond = κ

Kernel.condKernel_apply_eq_condKernel (κ : Kernel α (β × Ω))
    [IsFiniteKernel κ] (a : α) :
  (fun b => Kernel.condKernel κ (a,b)) =ᵐ[Kernel.fst κ a] (κ a).condKernel

ae_eq_posterior_of_compProd_eq {η : Kernel 𝓧 Ω} [IsFiniteKernel η]
    (h : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap) :
  η =ᵐ[κ ∘ₘ μ] posterior κ μ

posterior_comp_self [IsMarkovKernel κ] : posterior κ μ ∘ₘ κ ∘ₘ μ = μ

inner_condExpL2_eq_inner_fun (hm : m ≤ m0) (f g : α →₂[μ] E)
    (hg : AEStronglyMeasurable[m] g μ) :
  ⟪(condExpL2 E 𝕜 hm f : α →₂[μ] E), g⟫ = ⟪f, g⟫
```

Likely supporting names (resolve exact declarations locally):
`Measure.deterministic_comp_eq_map`, `Measure.fst_map_swap`,
`Measure.map_map`, `Kernel.fst_apply`, `Kernel.comap_apply`,
`Measure.bind_apply`, `lintegral_congr_ae`, `Measure.dirac_apply'`,
`AEStronglyMeasurable.mono`, `inner_sub_left`, `inner_sub_right`,
`norm_add_sq_real`, `norm_eq_zero`, `sub_eq_zero`.

## 5. Context for future work (not part of this mission)

LeanSymbolEmergence has finite ordered-field PMFs, stochastic matrices,
Bayesian filtering, smoothing and evidence provenance. Here use Mathlib's
native measure/kernel API. Future finite-state bridges can use PMF.ofFintype,
PMF.toMeasure, PMF.bind; avoid reimplementing those.

Potential later targets: history recursion via Ionescu–Tulcea
(`Probability/Kernel/IonescuTulcea/Traj.lean`), Bayesian smoothing,
linear observability, conditional Gaussian formulas via
`Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean`,
Kalman optimality via Gaussian conditioning, and KL / decision-theoretic
information. Do not start these now. No dependence on Physlib, GIS,
LeanSymbolEmergence, or the other custom Lean libraries in v0.

## 6. Implementation and acceptance

Use the frozen-type workflow. Example:

```lean
import Goal
namespace StateEstimation.Proved

theorem recoverable_iff_determines :
    type_of% @StateEstimation.Goal.recoverable_iff_determines := by
  -- actual proof
  ...
end StateEstimation.Proved
```

`...` is schematic; no placeholders in final proofs. Import the relevant
proved modules for subsequent theorems; never apply any `Goal.*` theorem as a
proof. New helper definitions and lemmas are allowed. Update the stub
`LeanStateEstimation.lean` to import all proved modules. Produce
`scripts/Axioms.lean` with `#print axioms StateEstimation.Proved.<name>` for all
21 targets. Generate an audit from the target declarations if helpful.

Done only when all are satisfied:

1. Goal.lean elaborated; its SHA-256 unchanged since preflight freeze.
2. All 21 targets have exact `type_of%` proofs in StateEstimation.Proved.
3. `lake build` succeeds. Only the frozen Goal sorry warnings are allowed.
4. `lake env lean scripts/Axioms.lean` reports only `propext`,
   `Classical.choice`, `Quot.sound` (or subsets) for EVERY target.
5. No `sorry`, `admit`, extra `axiom`, `native_decide`, `unsafe`, or
   other trust shortcuts in the proved modules. Kernel `decide` is allowed.
6. README explains the exact scope, hypotheses, measurable history update,
   L2 interpretation, regression examples, build/audit commands and limits.
   Record runtime and any preflight repair. Add Apache-2.0 license if absent.
7. Commit completed work (initialize git if needed); push only to an existing
   authorized remote in accordance with normal workflow.

As in the previous v0 workflow, imported frozen Goal statements retain their
`sorry`; the audited Proved theorems must NOT depend on them. Do not describe
the entire import graph as sorry-free. A clean-release refactor separating
specification definitions from admitted goal declarations is a later task.

Stop and write `docs/blockers.md` if a mathematical target is false, the
pinned environment cannot be built, a mathematical change is required, or a
target cannot be proved within available resources/context. State which
exact target blocked, error, attempted approaches, and what remains. Never
report partial success as completion. No expansion beyond these 21 targets.
