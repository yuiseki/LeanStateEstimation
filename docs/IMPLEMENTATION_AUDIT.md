# Implementation audit: m5-stampfly-fpv-autonomy

Audited: <https://github.com/yuiseki/m5-stampfly-fpv-autonomy>, commit
`d5bdd82733541f790a8a903394c119d9af2a6ec3`. Line numbers are not given, names are.

Three different things are kept apart here:

- **Proved**: a statement in Lean. It says something about the mathematics, not about the program.
- **Reproduced**: the program, called with the input given here, does what the theorem says.
- **Bug**: none is claimed. Whether a reproduced effect matters in flight has only been measured where a
  number is given; the rest is for whoever maintains the program to decide.

Lean names without a library are in `StateEstimation.Kalman` of this repository. `Geo`, `Body`, `Ctl` stand for
LeanGeometricEstimation, LeanRigidBodyDynamics and LeanControlTheory.

## Running the inputs

```sh
R=<checkout of m5-stampfly-fpv-autonomy>
$R/sim/.venv/bin/python audit/probe_filter.py $R                          # A to H
$R/sim/.venv/bin/python ../LeanRigidBodyDynamics/audit/probe_mixer.py $R  # M
g++ -std=c++17 -I $R/firmware/app audit/probe_floor.cpp -o /tmp/probe_floor && /tmp/probe_floor   # L
```

They write nothing into the checkout. The outputs quoted below are from the audited commit.

## Summary

| Finding | Program | Status | Weight, as far as measured |
|---|---|---|---|
| Frame corners taken for the opening's fit perfectly | `_alone`, `_start_from` | reproduced: starts 0.30 m off with 0.000 px residual | high if the network ever confuses them; not known whether it does |
| A slow change of the floor counts as own motion | `floor_step.hpp` | reproduced: height wrong by the whole rise | high over ramps; none over steps |
| The mixer has no lower limit | `mixer_priority` (both) | reproduced: thrust 2.4 times what was asked, 58 % of the torque | only at low thrust and large torque |
| Late positions: gain for constant velocity, residual from the history | `position`, `_way_since` | reproduced: 0.39 m against 0 m in a made-up case | grows with delay times velocity correction |
| A constant error of the mounting angle never shows in the covariance | `_corners` | reproduced: 7.6 mm at a claimed 5 mm | small |
| Three agreeing map positions are believed | `position` | reproduced: 0.30 m off, claimed 0.03 m | needs a consistently wrong map match |
| The landing integral counts calls, not time; it winds up | `LandPhase.step` | reproduced | right at 50 Hz; winds up to its clamp of 0.5 |
| Residuals computed once, applied in turn | `_advance` | reproduced | negligible: at most 1.1 mm/s in made-up flights |
| The scale is clipped, the rest is not | `_advance`, `_corners` | reproduced | only at the edge of the range |

## P0-1 Sequential updates: `GateFilter._advance`, `_scalar`

`_advance` computes four residuals `r` and rows `H` from the predicted state, then calls `_scalar` for each. The covariance
is carried from one to the next, the residuals are not computed again.

| | |
|---|---|
| Proved, holds | `sequential_isKalmanGain`, `sequential_mean`, `sequential_cov`: one after the other is all at once, with innovations of the corrected state. `sequential_comm`: then the order does not matter |
| Proved, fails | `stale_counterexample`: prior `N(0,1)`, twice `1` with variance `1`: `5/6` instead of `2/3`, same variance. `stale_unbounded`: no bound for more rows. `stale_order_counterexample`, `gate_order_counterexample` |
| Exact error | `stale_sub_sequential`: `K₂ H₂ K₁ r₁` |
| Needs | independent errors, and either fresh innovations or `H₂ P H₁ᵀ = 0` (`stale_eq_of_uncorrelated`). With refusals also that both orders accept everything (`gate_order_of_accepted`) |
| Program | does not meet it: the velocity rows share the flow scale and the heading, height and climb share `PW`, `VW` |
| Input, result | A1: velocities `vu`, `vv` with variance 1 and correlation 0.9, both measured 0.4: `(0.2455, 0.3472)`; with recomputed innovations `(0.2436, 0.2436)`. A2: four flights of `sim/tests/test_gate_filter.py`: rms the same to 0.01 mm, largest difference 1.1 mm/s |
| Change to test | `r[j] - H[j] @ (x - x_before)` in the call of `_scalar` |

## P0-2 The same information again: `_advance`, `_at`, `_corners`, `position`

| | |
|---|---|
| Proved | `claimed_tendsto_zero`, `actual_tendsto`, `overconfidence_unbounded`: with a common error of variance `s` the claimed variance goes to `0`, the actual one to `s`. `reuse_counterexample`: used twice, claimed `1/3`, actual `5/9`, after once `1/2`. `steady_state_le`: also with process noise, `N` times as often makes the claim smaller by `√N`. `correlated_var_ge`: correlation `ρ` leaves `ρ s`. `interpolated_var_ge`: rows between two measurements give no more than the two. `accepted_not_gaussian`, `refused_not_gaussian` |
| See also | LeanBayesianStatistics, `Finite/Provenance.lean` (`posterior_duplicate`) and `Counterexamples/DoubleCounting.lean`: the same for finite distributions |
| Needs | errors that are independent from row to row, from corner to corner, and between corners and map |
| Program | cannot meet it exactly: `_at` interpolates 50 Hz telemetry at every step, eight corners come from one picture with `px² I`, and corners and map may use the same picture. The comment in `_advance` knows the first and answers with a wide noise; whether it is wide enough is a question for flight data |
| Input, result | B1: one second of the same telemetry, asked for at 41, 200 and 1000 Hz: claimed sd of `vu` 0.157, 0.147, 0.135 m/s. The effect exists and is small, because the noise per second is large |
| Input, result | D1: the mounting angle locked 0.3° wrong, standing still: `w` is off by 7.6 mm at 2, 8 and 20 s, claimed 4.6 to 5.1 mm. The variance of the angle is put back after every picture and its correlation with the position cleared, so the common error looks new every time |
| Not looked at | how much the errors of the corners of one picture are correlated. It takes labelled pictures |

## P0-3 Late observations: `position`, `_way_since`, `_at`

The residual uses the way along the velocities of then, `H` that of now (`-back` on `VU..VW`).

| | |
|---|---|
| Proved | `mismatch_error`, `mismatch_cov_sub`: the actual covariance is `joseph G P R K` where `G` is the derivative of the residual. `mismatch_counterexample`: claimed velocity variance `2/3`, actual `11/9`, before `1`: the observation makes it worse. `way_error_of_constant`: the models agree if the velocity was wrong by the same all the time. `way_error_of_corrected`: otherwise `∑ dt c` is left |
| Proved | `late_eq_in_order`: with the covariance between then and now late is as good as in time. `late_as_current_counterexample`: `2/5` claimed `2/5`, instead of `1/5`, `3/5`. `Kalman/Delay.lean`: the general case and what process noise does |
| Proved | `time_offset_unidentifiable`, `time_error_le`: a clock error `δ` is an offset `δ v`. `lever_error`: a heading error `δ` moves the camera by `2 sin(δ/2)` times its lever. `buffer_insufficient` |
| Program | `H` is right between two corrections of the velocity, not across one. The heading is missing in `H`: 0.025 m of lever, so 2 mm at 5°. Beyond the oldest entry of `went` the oldest velocity is held |
| Input, result | C1: 1 m/s believed for 0.4 s, then corrected to 0: `_way_since` gives 0.3875 m, `H` stands for 0 m. C2: the derivative of the program's residual by `vu` is -0.0125 s, `H` says -0.4 s. C3: 5 s back with 2.4 s of history: 1.299 m, nearly all of it from the held velocity |
| Change to test | move the history by the correction when the velocity is corrected, or keep a past state and its covariance with the present one |

## P1-1 The filter as a whole

| Question | Lean | Program |
|---|---|---|
| Jacobian of the transition | `transition_mismatch`: `4` actual, `1` claimed | `_advance`: read and compared by hand, `F` agrees with the step, except that the lift part of `VW` has no term for attitude |
| Iterating or repeating | `iterated_linear`, `iekf_fixed_iff_deriv`; repeating is `claimedVar` | `_corners` iterates from the prior, as it should |
| Joseph's form | `joseph_eq_short_iff` | `_corners` uses it. `_scalar` and `position` use the short one with the exact gain: the same |
| Clipping | `clip_error_le`: the clipped value gets no worse. `clip_counterexample`: `eᵀ C⁻¹ e` from `4` to `324/19 > 16`, the program's gate | E1: scale 1.25, speed 1, measured 1.9: scale clipped to 1.3, speed 1.308, product 1.70. The covariance keeps an sd of 0.244 for the scale |
| Fixing, resetting | `decouple_posSemidef`, `diagonal_reset_not_posSemidef` | cross terms are cleared, so the matrix stays valid; the common error is lost, see D1 |
| Agreement | `agreement_blind`, `agreement_counterexample` | F1: three positions wrong by 0.3 m: believed, claimed sd 0.03 m |

**A positive semidefinite covariance is not a correct one**: `posDef_not_consistent`. A test that only looks at the
eigenvalues cannot find any of the effects above; compare errors with claimed deviations on flights with known truth.

## P1-2 Corners: `_corners`, `_alone`, `_start_from`

| | |
|---|---|
| Proved | `Geo.size_confusion`: corners of a square of half width `b` taken for those of `a` fit without residual, from everywhere, with the camera at `a/b` of its distance. `Geo.size_confusion_frames`: all pictures agree. `Geo.relabel_fits`, `Geo.front_back_ambiguity`: symmetries. `Geo.mount_confusion`. `Geo.repeat_injective_iff`: more of the same pictures determine nothing new |
| Proved, holds | `Geo.gate_pose_unique`: right labels and a known tilt determine the pose. `Geo.estimate_error_le`: residuals bound the error of the pose, **if** the labels are right and the map from poses to pictures does not shrink distances below a constant. `Geo` Conditioning, Gate: that constant for sets of corners |
| Proved, fails | `Geo.difference_quotient_unbounded`: finite differences in depth are off by `x h / (z² (z + h))`. With `h = 1e-5` and the program's `depth > 0.03` that is at most a relative 3e-4 |
| Program | with all eight corners in view and labelled right the sizes contradict a confusion. With four of one square nothing in the picture does, and `_start` accepts four. The height from the range sensor would show it when the camera is not level with the gate's centre, but `_start_from` does not compare it |
| Input, result | G1: true position `(-1.5, 0.1, 0.05)`, the four frame corners labelled as the opening's. Theorem: `(-1.202, 0.079, 0.042)`. `_alone`: the same, residual 0.000 px. The filter starts there |
| Change to test | at the start with four corners: also fit the other square, and refuse if both fit |

## P1-3 Height, floor, bias: `floor_step.hpp`

| | |
|---|---|
| Proved | `StateEstimation.indistinguishable_iff`: range and accelerometer leave exactly a common movement `d₀ + d₁ t + d₂ t²` of vehicle and floor open, `d₂` being an accelerometer bias of `-2 d₂`. `no_floor_detector`: whatever it computes, a detector is wrong while hovering or while climbing with a rising floor. `threshold_misses`. `coasting_error_le`: without the range at most `e₀ + e₁ t + β t²/2`. `camera_heights_determine`: three heights from elsewhere settle it |
| Program | works for steps, as it is meant to. Steady changes of the floor are own motion to it; this cannot be repaired within range and accelerometer |
| Input, result | L: height 1.00 m kept, floor rising for 3 s at 0.05, 0.2, 0.5 m/s: own height 0.850, 0.399, -0.502 m, floor 0.000 each time |
| Change to test | the gate or the map as a third source, where one is in view |

## P1-4 Motors: `mixer_priority` in `vehicle.py` and `mixer_priority.hpp`

| | |
|---|---|
| Proved | `Body.exists_thrust_iff`: torques are possible with some thrust iff the motors' parts differ by at most `top`; `Body.exists_thrust_iff_roll_pitch`. `Body.priority_le_top_iff`: the upper limit is kept iff the largest part is within it. `Body.priority_nonneg_iff`, `Body.priority_negative`: the lower one is not. `Body.priority_eq_iff`, `Body.yawScale_eq_one_iff`: when it gives what was asked |
| Proved | `Body.clip_counterexample`: `top = 1`, thrust `2/5`, `a = b = 1/5`: after cutting off thrust `7/10`, `a = b = 1/8`, yaw `-3/40`; the thrust `2` would have given all torques. `Body.battery_counterexample`, `Body.offset_feasible_iff` |
| Program | "roll and pitch stay whole" holds for what the function returns, not for the motors when an entry is negative: `thrust_to_duty` makes it 0. In `LandPhase` the throttle is at least 0.25 |
| Input, result | M, 3.8 V: thrust 0.0672 N, roll and pitch 5.2e-3 N m: motors `(0.0168, -0.0962, 0.0168, 0.1298)` N, after the limits thrust 0.163 N, roll and pitch 2.99e-3, yaw -3.9e-4. At half thrust: 0.0039 of 0.0052 |
| Change to test | `Body.raised_feasible`: `each = max(min(thrust/4, top - max part), -min part)`. It keeps both limits whenever that is possible, and gives more thrust than asked for: a decision about flying, not about mathematics |

## P2 Steps and phases: `vehicle.py`, `landing.py`, `runner.py`

| | |
|---|---|
| Proved | `Ctl.trapezoid_exact`. `Ctl.fixed_step_error`, `Ctl.fixed_step_ratio`: an integral that assumes the step `h` is off by `h/dt`. `Ctl.pid_integral_mem`, `Ctl.pid_held`. `Ctl.clamped_unwind`: only clamped, it takes `L/(h e)` steps to come down. `Ctl.held_input_error`: `A t²/2`. `Ctl.stop_safe_iff`, `Ctl.stop_point_const`. `Ctl.reset_jump`, `Ctl.reset_bumpless` |
| Program | `pid_compute` uses `dt` and holds its integral at the limit: meets the hypotheses. `LandPhase.step` adds `0.02 err` per call and is only clamped to 0.5 |
| Input, result | H1: climb rate off by 0.1 m/s for one second, called at 25, 50, 100 Hz: 0.05, 0.1, 0.2. H2: 2 s with 0.6 m/s missing: the integral is at its clamp, 0.5; after a change of sign with 0.6 m/s it takes at least 42 calls to reach 0 |
| Resets | the filter can jump (`_start_from`, three positions in `position`), `LandPhase.sum` is not told. The output jumps by gain times jump: 1.6 · 4.0 per second squared horizontally, within the tilt limit |
| Lost estimate | `LandPhase` and `GatePhase` end when the state is `None`; what happens then is the caller's. `Ctl.stop_point_const` says which quantity to hold to: the point of the stop. Not checked in the callers |
| Not done | jitter and loss of the real link; reachable sets with the full attitude dynamics |

## Limits of this audit

The program was read and called on made-up inputs. No flight data was used, nothing was flown, and no change was made to it. The
theorems treat linear or one-dimensional models of the code; where the code is nonlinear the probes are the only link.
