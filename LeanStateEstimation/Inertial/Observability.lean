import LeanStateEstimation.Observability
import LeanRigidBodyDynamics.Kinematics

/-!
# What makes the errors of inertial navigation visible

The linearised error at constant velocity and attitude is `x = (p, v, θ, βa, βg)`: position,
velocity, attitude, accelerometer bias, gyroscope bias, with
`p' = v`, `v' = g × θ + βa`, `θ' = βg` and constant biases. `errorMap g` is this map `x ↦ x'`;
`C (errorMap g ^ k x)` is the `k`-th time derivative of the output `C x`.

* `position_unobservable_iff`: **with positions alone** a tilt cannot be told from a horizontal
  accelerometer bias, and neither the heading nor the gyroscope bias about the vertical shows.
  `vertical_bias_observable`, `level_gyro_bias_observable`: what does show.
* `pose_observable`: **with positions and attitudes** everything shows.
* `tilt_bias_determined_iff`: acceleration helps: attitude error and accelerometer bias are
  determined iff no axis is parallel to all changes of the specific force.
* `accel_bias_of_vertical_turn`: so does turning about the vertical while hovering.
-/

open Matrix ComputationalGeometry.Camera RigidBodyDynamics

namespace StateEstimation.Inertial

/-- Position, velocity, attitude, accelerometer bias, gyroscope bias. -/
abbrev ErrorState := Fin 5 → Vec3

/-- The time derivative of the linearised error. -/
def errorMap (g : Vec3) : ErrorState →ₗ[ℝ] ErrorState where
  toFun x := ![x 1, g ⨯₃ x 2 + x 3, x 4, 0, 0]
  map_add' x y := by
    ext i j; fin_cases i <;> simp; ring
  map_smul' c x := by
    ext i j; fin_cases i <;> simp; ring

theorem errorMap_apply (g : Vec3) (x : ErrorState) :
    errorMap g x = ![x 1, g ⨯₃ x 2 + x 3, x 4, 0, 0] := rfl

theorem errorMap_two (g : Vec3) (x : ErrorState) :
    (errorMap g ^ 2) x = ![g ⨯₃ x 2 + x 3, g ⨯₃ x 4, 0, 0, 0] := by
  rw [pow_two, Module.End.mul_apply, errorMap_apply, errorMap_apply]
  simp

theorem errorMap_three (g : Vec3) (x : ErrorState) :
    (errorMap g ^ 3) x = ![g ⨯₃ x 4, 0, 0, 0, 0] := by
  rw [pow_succ', Module.End.mul_apply, errorMap_two, errorMap_apply]
  simp

/-- The errors die out after four derivatives: they are polynomials of degree three in time. -/
theorem errorMap_of_four_le (g : Vec3) (x : ErrorState) {k : ℕ} (hk : 4 ≤ k) :
    (errorMap g ^ k) x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : (errorMap g ^ 4) x = 0 := by
    rw [pow_succ', Module.End.mul_apply, errorMap_three, errorMap_apply]
    ext i j; fin_cases i <;> simp
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

/-- The output "position". -/
def position : ErrorState →ₗ[ℝ] Vec3 := LinearMap.proj 0

/-- The output "position and attitude". -/
def pose : ErrorState →ₗ[ℝ] Vec3 × Vec3 := (LinearMap.proj 0).prod (LinearMap.proj 2)

/-- A vector that is both parallel and perpendicular to `g ≠ 0` is zero. -/
theorem eq_zero_of_cross_dot {g u : Vec3} (hg : g ≠ 0) (h : g ⨯₃ u = 0) (h' : g ⬝ᵥ u = 0) :
    u = 0 := by
  have h1 : (g ⬝ᵥ g) * (u ⬝ᵥ u) = 0 := by
    have := cross_dot_cross g u g u
    rw [h, h', zero_dotProduct, zero_mul, sub_zero] at this
    exact this.symm
  exact dotProduct_self_eq_zero.mp
    ((mul_eq_zero.mp h1).resolve_left fun e => hg (dotProduct_self_eq_zero.mp e))

/-- **What positions do not show**, however long they are observed: a tilt compensated by an
accelerometer bias, any rotation about the vertical, and a gyroscope bias about the vertical. -/
theorem position_unobservable_iff (g : Vec3) {n : ℕ} (hn : 4 ≤ n) (x : ErrorState) :
    x ∈ unobservable (errorMap g) position n ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 3 = -(g ⨯₃ x 2) ∧ g ⨯₃ x 4 = 0 := by
  rw [mem_unobservable]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    rw [errorMap_two] at h2
    rw [errorMap_three] at h3
    rw [pow_one, errorMap_apply] at h1
    exact ⟨h0, h1, eq_neg_of_add_eq_zero_right h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ k -
    match k with
    | 0 => exact h0
    | 1 => rw [pow_one, errorMap_apply]; exact h1
    | 2 =>
      rw [errorMap_two]
      change g ⨯₃ x 2 + x 3 = 0
      rw [h2, add_neg_cancel]
    | 3 => rw [errorMap_three]; exact h3
    | k + 4 => rw [errorMap_of_four_le g x (by omega), map_zero]

/-- **The vertical accelerometer bias shows** in the positions. -/
theorem vertical_bias_observable {g : Vec3} {n : ℕ} (hn : 4 ≤ n) {x : ErrorState}
    (h : x ∈ unobservable (errorMap g) position n) : g ⬝ᵥ x 3 = 0 := by
  rw [((position_unobservable_iff g hn x).mp h).2.2.1, dotProduct_neg, dot_self_cross, neg_zero]

/-- **A gyroscope bias about a level axis shows** in the positions. -/
theorem level_gyro_bias_observable {g : Vec3} (hg : g ≠ 0) {n : ℕ} (hn : 4 ≤ n) {x : ErrorState}
    (h : x ∈ unobservable (errorMap g) position n) (hl : g ⬝ᵥ x 4 = 0) : x 4 = 0 :=
  eq_zero_of_cross_dot hg ((position_unobservable_iff g hn x).mp h).2.2.2 hl

/-- **Positions and attitudes show everything**, biases included. -/
theorem pose_observable (g : Vec3) {n : ℕ} (hn : 3 ≤ n) :
    unobservable (errorMap g) pose n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_unobservable] at hx
  have h0 := hx 0 (by omega)
  have h1 := hx 1 (by omega)
  have h2 := hx 2 (by omega)
  rw [errorMap_two] at h2
  rw [pow_one, errorMap_apply] at h1
  have e0 : x 0 = 0 := congrArg Prod.fst h0
  have e2 : x 2 = 0 := congrArg Prod.snd h0
  have e1 : x 1 = 0 := congrArg Prod.fst h1
  have e4 : x 4 = 0 := congrArg Prod.snd h1
  have e3 : g ⨯₃ x 2 + x 3 = 0 := congrArg Prod.fst h2
  rw [e2, map_zero, zero_add] at e3
  rw [Submodule.mem_bot]
  ext i j; fin_cases i <;> simp [e0, e1, e2, e3, e4]

/-! ## What manoeuvres add -/

/-- The error of the acceleration at the times `T`, for the specific force `f` in the world, the
attitude error `θ` and an accelerometer bias `β`; the attitude does not change. -/
def accelError {T : Type*} (f : T → Vec3) (x : Vec3 × Vec3) : T → Vec3 :=
  fun t => x.1 ⨯₃ f t + x.2

/-- **Attitude error and accelerometer bias are both determined** iff no axis is parallel to all
changes of the specific force. At constant velocity there are no changes; accelerating along one
line leaves one axis; two different directions are enough. -/
theorem tilt_bias_determined_iff {T : Type*} [Nonempty T] (f : T → Vec3) :
    Function.Injective (accelError f) ↔ ∀ θ : Vec3, (∀ s t, θ ⨯₃ (f s - f t) = 0) → θ = 0 := by
  constructor
  · intro h θ hθ
    obtain ⟨t₀⟩ := ‹Nonempty T›
    have := @h (θ, -(θ ⨯₃ f t₀)) (0, 0) (funext fun t => by
      have := hθ t t₀
      rw [map_sub] at this
      change θ ⨯₃ f t + -(θ ⨯₃ f t₀) = 0 ⨯₃ f t + 0
      rw [← sub_eq_add_neg, this, map_zero, LinearMap.zero_apply, add_zero])
    exact congrArg Prod.fst this
  · rintro h ⟨θ, β⟩ ⟨θ', β'⟩ e
    have e' : ∀ t, θ ⨯₃ f t + β = θ' ⨯₃ f t + β' := fun t => congrFun e t
    have h1 : θ = θ' := sub_eq_zero.mp (h _ fun s t => by
      have h2 := congrArg₂ (· - ·) (e' s) (e' t)
      simp only [add_sub_add_right_eq_sub] at h2
      rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_sub_sub_comm, h2,
        sub_self])
    subst h1
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact Prod.ext rfl (add_left_cancel (e' t₀))

/-- **Turning about the vertical while hovering** separates the accelerometer bias from the tilt:
`f` is the constant specific force, `β` the bias in the body, and the two attitudes `R`, `S`
differ by a turn about `f` that moves everything else. -/
theorem accel_bias_of_vertical_turn {R S : Mat3} {f θ β : Vec3} (hf : f ≠ 0) (hR : IsRot R)
    (hRf : R *ᵥ f = f) (hturn : ∀ u, R *ᵥ u = S *ᵥ u → f ⨯₃ u = 0)
    (h1 : θ ⨯₃ f + R *ᵥ β = 0) (h2 : θ ⨯₃ f + S *ᵥ β = 0) : β = 0 ∧ θ ⨯₃ f = 0 := by
  have h3 : f ⨯₃ β = 0 := hturn β (add_left_cancel (h1.trans h2.symm))
  have h4 : f ⬝ᵥ β = 0 := by
    rw [← hR.dot f β, hRf, eq_neg_of_add_eq_zero_right h1, dotProduct_neg, dot_cross_self,
      neg_zero]
  have h5 := eq_zero_of_cross_dot hf h3 h4
  exact ⟨h5, by rwa [h5, mulVec_zero, add_zero] at h1⟩

end StateEstimation.Inertial
