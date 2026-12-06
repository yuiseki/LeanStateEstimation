# LeanStateEstimation

A foundation in Lean 4 for inference about hidden states, with Mathlib only:
what an observation determines, Bayesian inversion, one step of a
history-dependent filter as a measurable kernel, and optimal squared-error
estimation in `L²`. It is not tied to a sensor, a robot or an algorithm.

Status: all 21 v0 targets of `Goal.lean` are proved in
`StateEstimation.Proved`. Each proved statement is `type_of%` of its frozen
target and depends only on `propext`, `Classical.choice` and `Quot.sound`.
Claims refer to `Proved.*`; the `Goal.*` theorems keep their `sorry`, so the
import graph as a whole is not sorry-free.

## What is proved

| File | Theorems |
|---|---|
| `LeanStateEstimation/Identifiability.lean` | `recoverable_iff_determines`, `state_recoverable_iff_injective`, `determines_of_coarsen`, `obsEquiv_postprocess`, `distinguishes_of_exact_decoder`, `bayesRisk_eq_of_mutual_postprocess`; regression `product_observation`, `product_full_observation` |
| `LeanStateEstimation/Bayesian.lean` | `posterior_of_leftInverse`, `posterior_atom` |
| `LeanStateEstimation/Filtering.lean` | `stepJoint_apply`, `stepJoint_fst`, `filterStep_disintegrates`, `filterStep_ae_posterior`, `filterStep_joint_law`, `filterStep_average` |
| `LeanStateEstimation/Optimality.lean` | `squaredRisk_decomposition`, `estimate_optimal`, `estimate_unique`, `information_gain_identity`, `zero_risk_iff_measurable` |

## Scope and hypotheses

- Deterministic part. `Determines h g`: `g` is constant on the fibers of `h`.
  `Recoverable h g`: some total decoder recovers `g` from `h`. The decoder is
  set-theoretic; no measurability is claimed.
- Stochastic part. Observations are Mathlib kernels. Exact reconstruction by a
  decoder kernel forces distinct observation laws (measurable singletons
  required). Experiments that are postprocessings of each other have the same
  Bayes risk; the converse is not asserted.
- Bayesian inversion uses Mathlib's `posterior`. `posterior_of_leftInverse`
  needs a measurable left inverse and holds for almost every observation.
  `posterior_atom` is the elementary Bayes formula at an observation of
  positive probability, not a density formula at a null point.
- Measurable history update. For an arbitrary history type `H`, a belief
  kernel `B : H → law(X)`, a transition `T` and an observation kernel `O`
  (all Markov), `filterStep B T O` is one kernel on `(history, new
  observation)`, jointly measurable. It disintegrates the joint law of new
  observation and new state, agrees with the posterior for each history
  almost everywhere, reproduces the joint law for any prior on histories, and
  averages back to the prediction. `X` is standard Borel and nonempty, and
  `H`, `Y` satisfy `CountableOrCountablyGenerated`. Nothing is claimed
  pointwise at observations of probability zero.
- `L²` interpretation. The estimated quantity is an element of `Lp E 2 μ`
  for a real Hilbert space `E`: a class of functions up to null sets.
  Information is a sub-σ-algebra, the estimate is `condExpL2`, and the risk is
  the squared `L²` norm (integrated squared error). The excess-risk identity
  gives optimality, uniqueness, and the exact gain from more information.
  This gain is a reduction of optimal squared error, not Shannon information,
  and it is not a statement about each individual observation.
- Regression. Observing the first coordinate of `ℝ × ℝ` recovers it and does
  not determine the second; observing both recovers the state.
- Not included: Kalman recursion, Gaussian conditioning, linear
  observability, infinite trajectories, smoothing, convergence of filters.

## Build and audit

Lean v4.35.0, Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`).

    lake exe cache get
    lake build
    lake env lean scripts/Axioms.lean

`lake build` reports only the 21 `sorry` warnings of `Goal.lean`. Measured on
2026-12-06 with the Mathlib cache in place: each proof file builds in under
10 seconds (limit used: 16 GB memory, 8 CPUs).

Preflight repair: the distributed `Goal.lean` did not elaborate because two
type-class instances were missing. Two proved instances were added, with no
change to any definition or statement; see `docs/preflight.md` for the exact
diff. The frozen SHA-256 is recorded in `INDEX.md`.

License: Apache-2.0.
