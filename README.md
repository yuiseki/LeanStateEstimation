# LeanStateEstimation

A foundation in Lean 4 for inference about hidden states: what an observation
determines, Bayesian inversion, filtering as measurable kernels, optimal
squared-error estimation in `L²`, and the Kalman filter with late, refused and
missing observations, and the errors of inertial navigation. It is not tied to a sensor or a robot. General Bayesian
statistics and Gaussian conditioning come from
[LeanBayesianStatistics](https://github.com/yuiseki/LeanBayesianStatistics),
rigid body mechanics from
[LeanRigidBodyDynamics](https://github.com/yuiseki/LeanRigidBodyDynamics);
states that change over time are the subject here.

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

### Added in 0.2

| File | What it says |
|---|---|
| `Kalman/Covariance.lean` | Joseph's form is a covariance for every gain; the Kalman gain is optimal in the order of matrices and never increases the covariance; `P - K H P` with another gain can fail; inflating coordinates and fixing some of them is safe, lowering a variance alone is not |
| `Kalman/Filter.lean` | `Model.joint_eq`, `Model.condKernel_ae_eq`: for a linear Gaussian model that may change at every step, `N(mean, cov)` of the Kalman recursion **is** the conditional law of the state given all observations so far, also with singular covariances |
| `Kalman/Gate.lean` | the statistic `rᵀ S⁻¹ r` decreases in `S`, has mean `card κ` for the right `S`, and refuses a correct observation with probability at most `card κ / γ` |
| `Kalman/Delay.lean` | the exact conditional law after a late observation, and that it is replay; carrying the state back is exact without process noise and can be overconfident with it; what leaving the position–velocity correlation out of the gate costs |
| `Kalman/Outage.lean` | the covariance after `n` steps without observations in closed form: the position variance grows with the cube of the time |
| `Observability.lean` | which linear quantities the outputs of `x' = A x`, `y = C x` determine; observing longer than the dimension adds nothing |
| `Calibration.lean` | scale, heading and constant bias of a velocity sensor are determined iff the velocity takes two different values; mounting angles of a camera on a level vehicle, and gimbal lock |

### Added in 0.3: inertial navigation

| File | What it says |
|---|---|
| `Inertial/Navigation.lean` | an accelerometer reads the applied force over the mass, not gravity; the attitude error obeys `E' = E [R βg]×` exactly, whatever the motion, and is constant without a gyroscope bias; at constant velocity a tilt moves the position with `t²`, an error of the heading not at all, and in the linearised errors a gyroscope bias with `t³` |
| `Inertial/Observability.lean` | at constant velocity and attitude, positions do not tell a tilt from a horizontal accelerometer bias, nor show the heading or the gyroscope bias about the vertical (`position_unobservable_iff`); positions with attitudes show everything (`pose_observable`); accelerating in two directions, or turning about the vertical while hovering, separates tilt and accelerometer bias |
| `Inertial/Preintegration.lean` | the readings between two images can be summed once for every initial state, exactly; an accelerometer bias enters the sums linearly |

### Added in 0.4

| File | What it says |
|---|---|
| `MapOffset.lean` | a landmark wrongly placed in the map against an own error: without the heading exactly the turns about the landmark are left (`ambiguous_iff`); several views with known turns determine everything iff the vehicle has moved (`offset_determined_iff_of_views`); a heading wrong by `ε` puts the offset wrong by `2 abs(sin(ε/2)) d` (`offset_error_eq`); what a second heading is worth |
| `Kalman/Recovery.lean` | a filter that inflates its covariance after each refusal accepts again after at most `⌈log_k ((B²/γ - ρ)/λ)⌉` refusals (`accepted_within`); the error left then does not depend on how wrong it was (`residual_mahal_le`, `residual_le`); the test cannot tell a repeated wrong observation from a right one (`accepted_iff`), and when it refuses a whole run (`never_accepted`) |

### Added in 0.5: an audit of a real filter

[docs/IMPLEMENTATION_AUDIT.md](docs/IMPLEMENTATION_AUDIT.md) compares these with the code of a small drone, with inputs that
reproduce the effects.

| File | What it says |
|---|---|
| `Kalman/Sequential.lean` | one observation after the other is all at once, if the innovations are computed anew; with stale ones, or with refusals, the order matters and there is no bound |
| `Kalman/Reuse.lean` | the same information used again: the claimed variance goes to zero, the actual one to that of the common error |
| `Kalman/Retrodiction.lean` | a residual from one model and a gain from another; late observations with and without the covariance between then and now; errors of time and heading |
| `Kalman/Consistency.lean` | a positive definite covariance can be too small; iterating, clipping, agreement |
| `HeightFloor.lean` | what range sensor and accelerometer leave open between vehicle and floor; no detector of a changing floor is always right |

### Added in 0.6: when an estimate may be trusted again

| File | What it says |
|---|---|
| `Kalman/Once.lean` | remembering which observations were used makes repetitions harmless (`useOnce_idempotent`, `foldl_useOnce`); remembering only the latest time does so too, but refuses every late observation (`newest_refused_iff`); used once the claimed variance is right, used twice it never is (`once_honest`, `twice_not_honest`) |
| `Kalman/Streak.lean` | resetting after `n` observations that agree: a wrong reset needs all of them to be wrong (`wrong_reset_subset`), repetitions add nothing (`streak_repeated`), and with a common cause no length brings the risk below the probability of that cause (`exists_length_iff`) |
| `HeightAids.lean` | what tells a climb from a sinking floor: heights from elsewhere at three times, or two with a known bias, and no fewer (`heights_determine_iff`, `heights_determine_of_bias_iff`); a floor known to be level (`level_floor_leaves`) |
| `Rounding.lean` | from real numbers to rounded ones: a recursion that shrinks errors keeps those of rounding bounded (`rounded_recursion`), a comparison needs a margin of the error (`guard_sound`, `guard_sharp`), and `(1 - K) P` can become negative by rounding where `P T / (P + T)` cannot. Overflow and subnormal numbers are excluded by assumption |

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
- The Kalman filter is exact for the linear Gaussian model with known
  matrices. Nothing is claimed about its use on a linearised nonlinear model
  (extended Kalman filter), nor about the law after observations have been
  refused by a gate, which is no longer Gaussian.
- `gate_false_refusal_le` uses second moments only and is far from sharp for
  Gaussian errors. The chi-squared law of the statistic is not proved.
- `Kalman/Delay.lean` treats one late observation with no other observation in
  between. With others in between, replay is `Model` itself, run from the time
  of the late one.
- `Inertial/Observability.lean` is about the linearised errors. `t³` for the
  gyroscope bias is a statement about them as well; the equations of
  `attitude_error_deriv`, `acceleration_error` and `tilt_drift` are exact.
- The sensors have constant biases and no scale errors; the rotation of the
  earth is left out. Noise is the subject of `Kalman/`; its covariance through
  the navigation equations is not derived.
- `preintegration` is exact for the discrete steps. How far these are from
  continuous time is not stated.
- `accepted_within` takes a bound `B` for all innovations; how the error of a
  given system moves while observations are refused is not part of it.
- Not included: infinite trajectories, smoothing, convergence and stability of
  filters, nonlinear observability.

## Build and audit

Lean v4.35.0, Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`).

    lake exe cache get
    lake build
    lake env lean scripts/Axioms.lean

The audit prints the axioms of the 21 v0 theorems and fails if anything else
outside `Goal.lean` depends on more than the three standard axioms.

`lake build` reports only the 21 `sorry` warnings of `Goal.lean`. Measured on
2026-12-06 with the Mathlib cache in place: each proof file builds in under
10 seconds (limit used: 16 GB memory, 8 CPUs).

Preflight repair: the distributed `Goal.lean` did not elaborate because two
type-class instances were missing. Two proved instances were added, with no
change to any definition or statement; see `docs/preflight.md` for the exact
diff. The frozen SHA-256 is recorded in `INDEX.md`.

License: Apache-2.0.
