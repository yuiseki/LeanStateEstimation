import LeanStateEstimation.Identifiability

/-!
# Which motions reveal the calibration of a velocity sensor

A sensor measures a horizontal velocity in a frame turned by an unknown heading `ψ`, with an
unknown scale `k` and an unknown constant bias. With the plane as `ℂ` a reading is
`z * v + b`, where `z = k e^(-iψ)`, and `v` is the true velocity, known from elsewhere.

* `calibration_determined_iff`: **scale, heading and bias are determined iff the velocity takes
  two different values.** At constant velocity they are not, however long it lasts.
* `gain_determined_iff`: without a bias one nonzero velocity is enough, and needed.
* `scale_heading_of_gain`: `z` determines `k > 0`, and `ψ` up to full turns.
* `mount_level_determined`: the pitch and roll at which a camera is mounted, and the heading,
  follow from its orientation while the vehicle is level, unless it looks straight up or down.
-/

open Matrix Complex

namespace StateEstimation

variable {T : Type*}

/-- The readings at the times `T` for the velocity `v`. -/
def readings (v : T → ℂ) (p : ℂ × ℂ) : T → ℂ := fun t => p.1 * v t + p.2

/-- **Two different velocities are needed and enough.** -/
theorem calibration_determined_iff [Nonempty T] (v : T → ℂ) :
    Function.Injective (readings v) ↔ ∃ s t, v s ≠ v t := by
  constructor
  · intro h
    by_contra hv
    push Not at hv
    obtain ⟨t₀⟩ := ‹Nonempty T›
    have := @h (1, 0) (0, v t₀) (funext fun t => by simp [readings, hv t t₀])
    simp at this
  · rintro ⟨s, t, hst⟩ ⟨z, b⟩ ⟨z', b'⟩ h
    have h1 := congrFun h s
    have h2 := congrFun h t
    simp only [readings] at h1 h2
    have hz : z = z' := by
      have : (z - z') * (v s - v t) = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hst))
    subst hz
    exact Prod.ext rfl (add_left_cancel h1)

/-- Without a bias: one nonzero velocity. A sensor that only hovers tells neither. -/
theorem gain_determined_iff (v : T → ℂ) :
    Function.Injective (fun (z : ℂ) t => z * v t) ↔ ∃ t, v t ≠ 0 := by
  constructor
  · intro h
    by_contra hv
    push Not at hv
    exact one_ne_zero (@h 1 0 (funext fun t => by simp [hv t]))
  · rintro ⟨t, ht⟩ z z' h
    exact mul_right_cancel₀ ht (congrFun h t)

/-- The scale is determined, and the heading up to full turns. -/
theorem scale_heading_of_gain {k k' ψ ψ' : ℝ} (hk : 0 < k) (hk' : 0 < k')
    (h : (k : ℂ) * exp (-ψ * I) = k' * exp (-ψ' * I)) :
    k = k' ∧ ∃ n : ℤ, ψ = ψ' + n * (2 * Real.pi) := by
  have hn : ∀ x : ℝ, ‖exp (-(x : ℂ) * I)‖ = 1 := fun x => by
    rw [← ofReal_neg]; exact norm_exp_ofReal_mul_I _
  have h1 : k = k' := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, hn, hn, mul_one, mul_one, norm_real, norm_real,
      Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hk'.le] at this
  subst h1
  refine ⟨rfl, ?_⟩
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (ofReal_ne_zero.mpr hk.ne') h)
  refine ⟨-n, ?_⟩
  have h2 := congrArg im hn
  simp at h2
  push_cast
  linarith

/-- Roll, then pitch, then yaw: body (forward, right, down) to level frame. -/
noncomputable def bodyRot (roll pitch yaw : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos yaw * Real.cos pitch, Real.cos yaw * Real.sin pitch * Real.sin roll - Real.sin yaw * Real.cos roll,
      Real.cos yaw * Real.sin pitch * Real.cos roll + Real.sin yaw * Real.sin roll;
    Real.sin yaw * Real.cos pitch, Real.sin yaw * Real.sin pitch * Real.sin roll + Real.cos yaw * Real.cos roll,
      Real.sin yaw * Real.sin pitch * Real.cos roll - Real.cos yaw * Real.sin roll;
    -Real.sin pitch, Real.cos pitch * Real.sin roll, Real.cos pitch * Real.cos roll]

/-- **The mounting angles and the heading from the camera's orientation**, for a level vehicle:
all three are determined (up to full turns) if the camera looks neither straight up nor down. -/
theorem mount_level_determined {r p y r' p' y' : ℝ} (hp : 0 < Real.cos p) (hp' : 0 < Real.cos p')
    (h : bodyRot r p y = bodyRot r' p' y') :
    (Real.sin p = Real.sin p' ∧ Real.cos p = Real.cos p') ∧
      (Real.sin r = Real.sin r' ∧ Real.cos r = Real.cos r') ∧
      (Real.sin y = Real.sin y' ∧ Real.cos y = Real.cos y') := by
  have e : ∀ i j, bodyRot r p y i j = bodyRot r' p' y' i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e10 := e 1 0
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  simp [bodyRot] at e00 e10 e20 e21 e22
  have hc : Real.cos p = Real.cos p' := by
    have h1 := Real.sin_sq_add_cos_sq p
    have h2 := Real.sin_sq_add_cos_sq p'
    rw [e20] at h1
    exact (sq_eq_sq₀ hp.le hp'.le).mp (by linarith)
  rw [hc] at e00 e10 e21 e22
  exact ⟨⟨e20, hc⟩, ⟨mul_left_cancel₀ hp'.ne' e21, mul_left_cancel₀ hp'.ne' e22⟩,
    ⟨mul_right_cancel₀ hp'.ne' e10, mul_right_cancel₀ hp'.ne' e00⟩⟩

/-- Looking straight down, heading and mounting roll cannot be told apart. -/
theorem mount_gimbal_lock (r y δ : ℝ) :
    bodyRot (r + δ) (Real.pi / 2) (y + δ) = bodyRot r (Real.pi / 2) y := by
  have h1 : Real.sin (y + δ - (r + δ)) = Real.sin (y - r) := by ring_nf
  have h2 : Real.cos (y + δ - (r + δ)) = Real.cos (y - r) := by ring_nf
  rw [Real.sin_sub, Real.sin_sub] at h1
  rw [Real.cos_sub, Real.cos_sub] at h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bodyRot] <;> linarith

end StateEstimation
