import LeanRigidBodyDynamics.Kinematics

/-!
# Preintegration

Between two camera images many inertial readings arrive. The step
`R⁺ = R D k`, `v⁺ = v + h (R s k + g)`, `p⁺ = p + h v + h² / 2 (R s k + g)`
uses the turn `D k` from the gyroscope and the specific force `s k` from the accelerometer.

* `preintegration`: **the readings can be summed once, without knowing the state**: the result of
  `n` steps from any start is obtained from `delta D s h n`, which starts at rest without gravity.
* `delta_bias`: an accelerometer bias enters these sums exactly linearly, so that it can be
  corrected afterwards without integrating again.
-/

open Matrix ComputationalGeometry.Camera RigidBodyDynamics

namespace StateEstimation.Inertial

/-- Attitude, velocity, position. -/
@[ext] structure Nav where
  R : Mat3
  v : Vec3
  p : Vec3

/-- One step of navigation. -/
noncomputable def navStep (g : Vec3) (h : ℝ) (D : Mat3) (s : Vec3) (x : Nav) : Nav :=
  ⟨x.R * D, x.v + h • (x.R *ᵥ s + g), x.p + h • x.v + (h ^ 2 / 2) • (x.R *ᵥ s + g)⟩

/-- `n` steps with the readings `D k`, `s k`. -/
noncomputable def navigate (g : Vec3) (h : ℝ) (D : ℕ → Mat3) (s : ℕ → Vec3) (x : Nav) : ℕ → Nav
  | 0 => x
  | n + 1 => navStep g h (D n) (s n) (navigate g h D s x n)

/-- The summed readings: navigation from rest at the origin without gravity. -/
noncomputable def delta (h : ℝ) (D : ℕ → Mat3) (s : ℕ → Vec3) : ℕ → Nav :=
  navigate 0 h D s ⟨1, 0, 0⟩

/-- **Preintegration is exact** for every initial state. -/
theorem preintegration (g : Vec3) (h : ℝ) (D : ℕ → Mat3) (s : ℕ → Vec3) (x : Nav) (n : ℕ) :
    navigate g h D s x n =
      ⟨x.R * (delta h D s n).R,
        x.v + (n * h) • g + x.R *ᵥ (delta h D s n).v,
        x.p + (n * h) • x.v + ((n * h) ^ 2 / 2) • g + x.R *ᵥ (delta h D s n).p⟩ := by
  induction n with
  | zero => simp [navigate, delta]
  | succ n ih =>
    have e : delta h D s (n + 1) = navStep 0 h (D n) (s n) (delta h D s n) := rfl
    rw [navigate, ih, e]
    simp only [navStep, add_zero, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
    push_cast
    refine Nav.ext rfl ?_ ?_ <;> simp only <;> module

/-- The sums that multiply an accelerometer bias, for velocity and position. -/
noncomputable def biasGain (h : ℝ) (D : ℕ → Mat3) (s : ℕ → Vec3) : ℕ → Mat3 × Mat3
  | 0 => (0, 0)
  | n + 1 => ((biasGain h D s n).1 + h • (delta h D s n).R,
      (biasGain h D s n).2 + h • (biasGain h D s n).1 + (h ^ 2 / 2) • (delta h D s n).R)

/-- **An accelerometer bias can be corrected afterwards**, exactly. -/
theorem delta_bias (h : ℝ) (D : ℕ → Mat3) (s : ℕ → Vec3) (b : Vec3) (n : ℕ) :
    delta h D (fun k => s k - b) n =
      ⟨(delta h D s n).R, (delta h D s n).v - (biasGain h D s n).1 *ᵥ b,
        (delta h D s n).p - (biasGain h D s n).2 *ᵥ b⟩ := by
  induction n with
  | zero => simp [navigate, delta, biasGain]
  | succ n ih =>
    have e : ∀ s : ℕ → Vec3, delta h D s (n + 1) = navStep 0 h (D n) (s n) (delta h D s n) :=
      fun _ => rfl
    rw [e, e, ih]
    simp only [navStep, biasGain, add_zero, mulVec_sub, add_mulVec, smul_mulVec]
    refine Nav.ext rfl ?_ ?_ <;> simp only <;> module

end StateEstimation.Inertial
