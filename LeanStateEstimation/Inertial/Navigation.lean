import LeanRigidBodyDynamics.Dynamics

/-!
# Inertial navigation: from the readings to the motion, and how errors grow

A gyroscope reads `ω + b_g`, an accelerometer the specific force `f = Rᵀ (a - g)` plus `b_a`.
Navigation integrates them from an initial state with some estimate of the biases; `βg`, `βa` are
what remains of the biases in the corrected readings.

* `specificForce_eq`: for a rigid body the accelerometer at the centre of mass reads the applied
  force divided by the mass. Gravity is not in the reading.
* `attitude_error_deriv`: **the error `E = R̂ Rᵀ` of the attitude obeys `E' = E (hat (R βg))`
  exactly**, whatever the motion; `attitude_error_const`: without a gyroscope bias it is constant.
* `acceleration_error`: `â - a = (E - 1) R f + E R βa`, exactly.
* `tilt_drift`: at constant velocity a constant attitude error moves the position by
  `t² / 2 (g - E g)`; `heading_no_drift`: an error of the heading does not.
* `error_growth`: the linearised errors at constant velocity and attitude: a gyroscope bias enters
  the position with `t³ / 6`.
-/

open Matrix ComputationalGeometry.Camera RigidBodyDynamics

namespace StateEstimation.Inertial

/-- What an accelerometer without bias reads in the attitude `R` at the acceleration `a`. -/
def specificForce (R : Mat3) (g a : Vec3) : Vec3 := Rᵀ *ᵥ (a - g)

/-- The acceleration from the reading. -/
theorem acceleration_eq {R : Mat3} (hR : IsRot R) (g a : Vec3) :
    R *ᵥ specificForce R g a + g = a := by
  rw [specificForce, mulVec_mulVec, hR.mul_transpose, one_mulVec, sub_add_cancel]

/-- **An accelerometer feels the applied force and not gravity.** -/
theorem specificForce_eq {m : ℝ} (hm : m ≠ 0) {J : Mat3} {g : Vec3} {f τ p v ω a α : ℝ → Vec3}
    {R : ℝ → Mat3} (h : Solves m J g f τ p v R ω a α) (t : ℝ) :
    specificForce (R t) g (a t) = m⁻¹ • f t := by
  have h1 : a t - g = m⁻¹ • (R t *ᵥ f t) := by
    rw [eq_inv_smul_iff₀ hm, smul_sub, h.newton, add_sub_cancel_left]
  rw [specificForce, h1, mulVec_smul, mulVec_mulVec, (h.isRot t).transpose_mul, one_mulVec]

theorem hat_add (a b : Vec3) : hat (a + b) = hat a + hat b :=
  ext_mulVec fun v => by simp [add_mulVec, hat_mulVec]

variable {R S : ℝ → Mat3} {ω β : Vec3} {t : ℝ}

/-- **The exact equation of the attitude error.** The true attitude `R` turns with `ω`, the
computed one `S` with `ω + β`. The motion itself drops out. -/
theorem attitude_error_deriv (hrot : IsRot (R t)) (hR : HasDerivAt R (R t * hat ω) t)
    (hS : HasDerivAt S (S t * hat (ω + β)) t) :
    HasDerivAt (fun s => S s * (R s)ᵀ) (S t * (R t)ᵀ * hat (R t *ᵥ β)) t := by
  have h := hasDerivAt_mul hS (hasDerivAt_transpose hR)
  have e : S t * (R t)ᵀ * hat (R t *ᵥ β) =
      S t * hat (ω + β) * (R t)ᵀ + S t * (R t * hat ω)ᵀ := by
    calc _ = S t * ((R t)ᵀ * R t) * hat β * (R t)ᵀ := by
          rw [hat_conj hrot]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hrot.transpose_mul, Matrix.mul_one, transpose_mul, hat_transpose, hat_add]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]
          abel
  rw [e]
  exact h

/-- **Without a gyroscope bias the attitude error never changes**, however the body turns. -/
theorem attitude_error_const {w : ℝ → Vec3} (hrot : ∀ t, IsRot (R t))
    (hR : ∀ t, HasDerivAt R (R t * hat (w t)) t) (hS : ∀ t, HasDerivAt S (S t * hat (w t)) t)
    (s t : ℝ) : S s * (R s)ᵀ = S t * (R t)ᵀ := by
  have h : ∀ t, HasDerivAt (fun s => S s * (R s)ᵀ) 0 t := fun t => by
    have h1 := attitude_error_deriv (β := 0) (hrot t) (hR t) (by rw [add_zero]; exact hS t)
    have e : S t * (R t)ᵀ * hat (R t *ᵥ 0) = 0 := by
      rw [mulVec_zero, show hat 0 = 0 from ext_mulVec fun v => by simp [hat_mulVec],
        Matrix.mul_zero]
    rwa [e] at h1
  ext i j
  exact const_of_hasDerivAt_zero
    (fun t => hasDerivAt_pi.mp (hasDerivAt_pi.mp (h t) i) j) s t

/-- **The exact error of the acceleration**, for a corrected reading `f + β`. -/
theorem acceleration_error {R S : Mat3} (hR : IsRot R) (f β g : Vec3) :
    (S *ᵥ (f + β) + g) - (R *ᵥ f + g) =
      (S * Rᵀ - 1) *ᵥ (R *ᵥ f) + (S * Rᵀ) *ᵥ (R *ᵥ β) := by
  have h : S * Rᵀ * R = S := by rw [Matrix.mul_assoc, hR.transpose_mul, Matrix.mul_one]
  rw [sub_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec, h, mulVec_add]
  abel

/-- Integrating an acceleration `a + t b` twice. -/
theorem position_of_linear_acceleration {p v : ℝ → Vec3} {a b : Vec3}
    (hp : ∀ t, HasDerivAt p (v t) t) (hv : ∀ t, HasDerivAt v (a + t • b) t) (t : ℝ) :
    v t = v 0 + t • a + (t ^ 2 / 2) • b ∧
      p t = p 0 + t • v 0 + (t ^ 2 / 2) • a + (t ^ 3 / 6) • b := by
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id
  have d2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := fun s =>
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by simp)
  have d3 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 3 / 6) (s ^ 2 / 2) s := fun s =>
    ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by simp; ring)
  have hv' : ∀ t, v t = v 0 + t • a + (t ^ 2 / 2) • b := fun t => by
    have := const_of_hasDerivAt_zero (F := fun s => v s - (s • a + (s ^ 2 / 2) • b)) (fun s =>
      ((hv s).fun_sub (((d1 s).smul_const a).fun_add ((d2 s).smul_const b))).congr_deriv
        (by simp)) t 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, sub_zero] at this
    rw [← this]; abel
  refine ⟨hv' t, ?_⟩
  have := const_of_hasDerivAt_zero
    (F := fun s => p s - (s • v 0 + (s ^ 2 / 2) • a + (s ^ 3 / 6) • b)) (fun s =>
    ((hp s).fun_sub ((((d1 s).smul_const (v 0)).fun_add ((d2 s).smul_const a)).fun_add
      ((d3 s).smul_const b))).congr_deriv (by rw [hv' s]; simp)) t 0
  simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at this
  rw [← this]; abel

/-- **Drift from a tilt**, exactly: the body moves at constant velocity, so that `R f = -g`, the
attitude error `E` is constant and there are no biases. `e` is the error of the position. -/
theorem tilt_drift {E : Mat3} {g : Vec3} {e e' : ℝ → Vec3} (he : ∀ t, HasDerivAt e (e' t) t)
    (he' : ∀ t, HasDerivAt e' ((E - 1) *ᵥ (-g)) t) (t : ℝ) :
    e t = e 0 + t • e' 0 + (t ^ 2 / 2) • (g - E *ᵥ g) := by
  have h := (position_of_linear_acceleration (b := 0) he (fun t => by simpa using he' t) t).2
  rw [h, smul_zero, add_zero, mulVec_neg, sub_mulVec, one_mulVec, neg_sub]

/-- **An error of the heading alone causes no drift** at constant velocity. -/
theorem heading_no_drift {E : Mat3} {g : Vec3} (hE : E *ᵥ g = g) {e e' : ℝ → Vec3}
    (he : ∀ t, HasDerivAt e (e' t) t) (he' : ∀ t, HasDerivAt e' ((E - 1) *ᵥ (-g)) t) (t : ℝ) :
    e t = e 0 + t • e' 0 := by
  rw [tilt_drift he he', hE, sub_self, smul_zero, add_zero]

/-- **The linearised errors** at constant velocity and constant attitude, with the biases given in
the world frame: a tilt `θ` and an accelerometer bias act with `t²`, a gyroscope bias with `t³`. -/
theorem error_growth {g βa βg : Vec3} {p v θ : ℝ → Vec3} (hp : ∀ t, HasDerivAt p (v t) t)
    (hv : ∀ t, HasDerivAt v (g ⨯₃ θ t + βa) t) (hθ : ∀ t, HasDerivAt θ βg t) (t : ℝ) :
    p t = p 0 + t • v 0 + (t ^ 2 / 2) • (g ⨯₃ θ 0 + βa) + (t ^ 3 / 6) • (g ⨯₃ βg) := by
  have h1 : ∀ t, θ t = θ 0 + t • βg := fun t => by
    have := (position_of_linear_acceleration (p := θ) (v := fun _ => βg) (a := 0) (b := 0) hθ
      (fun t => by simpa using hasDerivAt_const t βg) t).2
    simpa using this
  refine (position_of_linear_acceleration hp (fun s => (hv s).congr_deriv ?_) t).2
  rw [h1 s, map_add, map_smul]
  abel

end StateEstimation.Inertial
