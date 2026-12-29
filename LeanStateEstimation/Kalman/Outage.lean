import LeanStateEstimation.Kalman.Covariance

/-!
# How the error grows while nothing is observed

One axis with position and velocity, steps of length `dt`, and a disturbance that adds the
variance `q` to the velocity in every step.

* `coast_eq`: after `n` steps the position variance is
  `p + 2 n dt c + (n dt)² v + q dt² (n-1) n (2n-1) / 6`.
* `coast_position_ge`: it grows at least like `q dt² (n-1)³ / 3` for uncorrelated beginnings:
  with the cube of the time.
* `randomWalk_eq`: an error that is a random walk grows only linearly.
-/

open Matrix

namespace StateEstimation.Kalman

/-- The transition of position and velocity. -/
def coastF (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, dt; 0, 1]

/-- The covariance after `n` steps without observations. -/
def coast (dt q : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => P
  | n + 1 => predictCov (coastF dt) (coast dt q P n) !![0, 0; 0, q]

/-- **The covariance during an outage, in closed form.** -/
theorem coast_eq (dt q p c v : ℝ) (n : ℕ) :
    coast dt q !![p, c; c, v] n =
      !![p + 2 * (n * dt) * c + (n * dt) ^ 2 * v + q * dt ^ 2 * ((n - 1) * n * (2 * n - 1) / 6),
          c + n * dt * v + q * dt * (n * (n - 1) / 2);
        c + n * dt * v + q * dt * (n * (n - 1) / 2), v + n * q] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [coast]
  | succ n ih =>
    have ht : (coastF dt)ᵀ = !![1, 0; dt, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coastF]
    rw [coast, ih, predictCov, ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coastF] <;> ring

/-- **The error grows with the cube of the time.** -/
theorem coast_position_ge {dt q p c v : ℝ} (hdt : 0 ≤ dt) (hq : 0 ≤ q) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (n : ℕ) :
    q * dt ^ 2 * ((n : ℝ) ^ 3 / 3) ≤ coast dt q !![p, c; c, v] (n + 1) 0 0 := by
  rw [coast_eq]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 0 ≤ 2 * ((n + 1) * dt) * c + ((n + 1) * dt) ^ 2 * v := by positivity
  have h2 : (n : ℝ) ^ 3 / 3 ≤ n * (n + 1) * (2 * n + 1) / 6 := by nlinarith [sq_nonneg (n : ℝ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q * dt ^ 2 by positivity)
  simp
  ring_nf at h1 h3 ⊢
  linarith

/-- A random walk: the variance grows with the time itself. -/
theorem randomWalk_eq (p q : ℝ) (n : ℕ) : (fun x => x + q)^[n] p = p + n * q := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

end StateEstimation.Kalman
