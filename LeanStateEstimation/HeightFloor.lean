import LeanStateEstimation.Identifiability

/-!
# The vehicle climbs, or the floor sinks

A range sensor looking down measures `h t - f t`, the height of the vehicle less that of the floor
below it. An accelerometer measures `h'' + b` with a constant bias `b`.

* `same_range_iff`: the range leaves open exactly a common movement of vehicle and floor.
* `indistinguishable`, `indistinguishable_iff`: **with the accelerometer as well a common movement
  `d₀ + d₁ t + d₂ t²` is left**: a ramp of the floor is a climb rate, and a floor that curves is a bias.
* `no_floor_detector`: **every detector of changes of the floor is wrong in some flight**, whatever it
  computes from range and accelerometer.
* `threshold_misses`: a threshold on the change per sample lets a floor pass that rises above every
  bound.
* `coasting_error_le`: while the range is not used, the height is wrong by at most
  `e₀ + e₁ t + β t² / 2`.
* `camera_heights_determine`: three heights from elsewhere, at different times, settle everything.
-/

namespace StateEstimation

/-- The range determines height and floor up to a common movement. -/
theorem same_range_iff {T : Type*} (h f h' f' : T → ℝ) :
    (∀ t, h t - f t = h' t - f' t) ↔ ∃ d : T → ℝ, ∀ t, h' t = h t + d t ∧ f' t = f t + d t := by
  constructor
  · intro e
    exact ⟨fun t => h' t - h t, fun t => ⟨by ring, by linarith [e t]⟩⟩
  · rintro ⟨d, e⟩ t
    rw [(e t).1, (e t).2]; ring

/-- A flight: height, climb rate, acceleration, the floor below, the bias of the accelerometer. -/
structure VerticalFlight where
  h : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  f : ℝ → ℝ
  b : ℝ
  hv : ∀ t, HasDerivAt h (v t) t
  ha : ∀ t, HasDerivAt v (a t) t

/-- What is measured: range and accelerometer. -/
def VerticalFlight.measured (x : VerticalFlight) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t => x.h t - x.f t, fun t => x.a t + x.b)

/-- The same flight with a common movement of vehicle and floor added. -/
def VerticalFlight.shift (x : VerticalFlight) (d₀ d₁ d₂ : ℝ) : VerticalFlight where
  h t := x.h t + (d₀ + d₁ * t + d₂ * t ^ 2)
  v t := x.v t + (d₁ + 2 * d₂ * t)
  a t := x.a t + 2 * d₂
  f t := x.f t + (d₀ + d₁ * t + d₂ * t ^ 2)
  b := x.b - 2 * d₂
  hv t := by
    refine (x.hv t).fun_add ?_
    have h1 := ((hasDerivAt_id t).const_mul d₁).const_add d₀
    exact (h1.fun_add ((hasDerivAt_pow 2 t).const_mul d₂)).congr_deriv (by simp; ring)
  ha t := by
    refine (x.ha t).fun_add ?_
    exact (((hasDerivAt_id t).const_mul (2 * d₂)).const_add d₁).congr_deriv (by simp)

/-- **What range and accelerometer cannot tell.** -/
theorem indistinguishable (x : VerticalFlight) (d₀ d₁ d₂ : ℝ) :
    (x.shift d₀ d₁ d₂).measured = x.measured := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
    simp only [VerticalFlight.measured, VerticalFlight.shift] <;> ring

/-- **And nothing else is left open.** -/
theorem indistinguishable_iff (x y : VerticalFlight) :
    y.measured = x.measured ↔ ∃ d₀ d₁ d₂ : ℝ,
      (∀ t, y.h t = x.h t + (d₀ + d₁ * t + d₂ * t ^ 2)) ∧
        (∀ t, y.f t = x.f t + (d₀ + d₁ * t + d₂ * t ^ 2)) ∧ y.b = x.b - 2 * d₂ := by
  constructor
  · intro e
    have e₁ : ∀ t, y.h t - y.f t = x.h t - x.f t := fun t => congrFun (congrArg Prod.fst e) t
    have e₂ : ∀ t, y.a t + y.b = x.a t + x.b := fun t => congrFun (congrArg Prod.snd e) t
    set c := x.b - y.b with hc
    have k₁ : ∀ t, HasDerivAt (fun t => y.v t - x.v t - c * t) 0 t := fun t =>
      (((y.ha t).fun_sub (x.ha t)).fun_sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by
        rw [hc]; linarith [e₂ t])
    have v₁ : ∀ t, y.v t - x.v t = (y.v 0 - x.v 0) + c * t := fun t => by
      have := is_const_of_deriv_eq_zero (fun t => (k₁ t).differentiableAt)
        (fun t => (k₁ t).deriv) t 0
      linarith
    have k₂ : ∀ t, HasDerivAt
        (fun t => y.h t - x.h t - ((y.v 0 - x.v 0) * t + c / 2 * t ^ 2)) 0 t := fun t =>
      (((y.hv t).fun_sub (x.hv t)).fun_sub (((hasDerivAt_id t).const_mul (y.v 0 - x.v 0)).fun_add
        ((hasDerivAt_pow 2 t).const_mul (c / 2)))).congr_deriv (by
          simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; linarith [v₁ t])
    have h₁ : ∀ t, y.h t = x.h t + ((y.h 0 - x.h 0) + (y.v 0 - x.v 0) * t + c / 2 * t ^ 2) :=
      fun t => by
        have := is_const_of_deriv_eq_zero (fun t => (k₂ t).differentiableAt)
          (fun t => (k₂ t).deriv) t 0
        linarith
    exact ⟨_, _, _, h₁, fun t => by linarith [h₁ t, e₁ t], by rw [hc]; ring⟩
  · rintro ⟨d₀, d₁, d₂, h₁, h₂, h₃⟩
    rw [← indistinguishable x d₀ d₁ d₂]
    have k : ∀ t, y.h t = (x.shift d₀ d₁ d₂).h t := h₁
    have kv : ∀ t, y.v t = (x.shift d₀ d₁ d₂).v t := fun t =>
      (y.hv t).unique (((x.shift d₀ d₁ d₂).hv t).congr_of_eventuallyEq (.of_forall k))
    have ka : ∀ t, y.a t = (x.shift d₀ d₁ d₂).a t := fun t =>
      (y.ha t).unique (((x.shift d₀ d₁ d₂).ha t).congr_of_eventuallyEq (.of_forall kv))
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
    · simp only [VerticalFlight.measured, k t, h₂ t]; rfl
    · simp only [VerticalFlight.measured, ka t, h₃]; rfl

/-- Standing at the height `1` over a floor at `0`, with a perfect accelerometer. -/
def hovering : VerticalFlight where
  h _ := 1
  v _ := 0
  a _ := 0
  f _ := 0
  b := 0
  hv t := hasDerivAt_const t 1
  ha t := hasDerivAt_const t 0

/-- **No detector of a changing floor is always right.** `D` may compute anything from the whole
history. For every slope `s ≠ 0` it is wrong while hovering over a level floor or while climbing at
the rate `s` with a floor that rises as fast. -/
theorem no_floor_detector (D : (ℝ → ℝ) × (ℝ → ℝ) → Prop) {s : ℝ} (hs : s ≠ 0) :
    ∃ x ∈ ({hovering, hovering.shift 0 s 0} : Set VerticalFlight),
      ¬(D x.measured ↔ ∃ t t', x.f t ≠ x.f t') := by
  by_cases h : D hovering.measured
  · refine ⟨hovering, by simp, fun e => ?_⟩
    obtain ⟨t, t', ht⟩ := e.mp h
    exact ht rfl
  · refine ⟨hovering.shift 0 s 0, by simp, fun e => h ?_⟩
    rw [← indistinguishable hovering 0 s 0]
    exact e.mpr ⟨0, 1, by simpa [VerticalFlight.shift, hovering] using hs.symm⟩

/-- **A threshold on the change from sample to sample** lets any height pass, slowly enough. -/
theorem threshold_misses {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ (∀ n, |f (n + 1) - f n| ≤ θ) ∧ ∃ N, M < f N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / θ)
  refine ⟨fun n => n * θ, by simp, fun n => ?_, N, ?_⟩
  · push_cast
    rw [show ((n : ℝ) + 1) * θ - n * θ = θ by ring, abs_of_pos hθ]
  · rwa [div_lt_iff₀ hθ] at hN

/-- **While the range is not used**: a height integrated from an accelerometer that is wrong by at
most `β`. `e` is the error of the height and `e'` that of the climb rate. -/
theorem coasting_error_le {e e' e'' : ℝ → ℝ} {β : ℝ} (h : ∀ t, HasDerivAt e (e' t) t)
    (h' : ∀ t, HasDerivAt e' (e'' t) t) (hβ : ∀ t, |e'' t| ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    |e t| ≤ |e 0| + |e' 0| * t + β * t ^ 2 / 2 := by
  have hv : ∀ s ∈ Set.Icc 0 t, |e' s| ≤ |e' 0| + β * s := fun s hs => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := e') (a := 0) (b := t)
      (fun x _ => (h' x).hasDerivWithinAt) (fun x _ => hβ x) s hs
    rw [Real.norm_eq_abs, sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (e' s) (e' 0)]
  have hB : ∀ x : ℝ, HasDerivAt (fun x => |e 0| + |e' 0| * x + β * x ^ 2 / 2) (|e' 0| + β * x) x :=
    fun x => by
      have h1 := ((hasDerivAt_id x).const_mul |e' 0|).const_add |e 0|
      exact (h1.fun_add (((hasDerivAt_pow 2 x).const_mul β).div_const 2)).congr_deriv (by
        simp; ring)
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := e) (a := 0) (b := t)
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).hasDerivWithinAt)
    (B := fun x => |e 0| + |e' 0| * x + β * x ^ 2 / 2) (by simp)
    (fun x _ => (hB x).continuousAt.continuousWithinAt) (fun x _ => (hB x).hasDerivWithinAt)
    (fun x hx => hv x ⟨hx.1, hx.2.le⟩) (Set.right_mem_Icc.mpr ht)
  simpa using this

/-- **Three heights from elsewhere**, at different times, settle height, floor and bias. -/
theorem camera_heights_determine {x y : VerticalFlight} (h : y.measured = x.measured)
    {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) (e₁ : y.h t₁ = x.h t₁)
    (e₂ : y.h t₂ = x.h t₂) (e₃ : y.h t₃ = x.h t₃) :
    (∀ t, y.h t = x.h t) ∧ (∀ t, y.f t = x.f t) ∧ y.b = x.b := by
  obtain ⟨d₀, d₁, d₂, k₁, k₂, k₃⟩ := (indistinguishable_iff x y).mp h
  have z₁ : d₀ + d₁ * t₁ + d₂ * t₁ ^ 2 = 0 := by linarith [k₁ t₁]
  have z₂ : d₀ + d₁ * t₂ + d₂ * t₂ ^ 2 = 0 := by linarith [k₁ t₂]
  have z₃ : d₀ + d₁ * t₃ + d₂ * t₃ ^ 2 = 0 := by linarith [k₁ t₃]
  have s₁ : d₁ + d₂ * (t₁ + t₂) = 0 :=
    (mul_eq_zero.mp (show (t₁ - t₂) * (d₁ + d₂ * (t₁ + t₂)) = 0 by
      linear_combination z₁ - z₂)).resolve_left (sub_ne_zero.mpr h₁₂)
  have s₂ : d₁ + d₂ * (t₁ + t₃) = 0 :=
    (mul_eq_zero.mp (show (t₁ - t₃) * (d₁ + d₂ * (t₁ + t₃)) = 0 by
      linear_combination z₁ - z₃)).resolve_left (sub_ne_zero.mpr h₁₃)
  have w₂ : d₂ = 0 :=
    (mul_eq_zero.mp (show (t₂ - t₃) * d₂ = 0 by
      linear_combination s₁ - s₂)).resolve_left (sub_ne_zero.mpr h₂₃)
  have w₁ : d₁ = 0 := by rw [w₂] at s₁; linarith
  have w₀ : d₀ = 0 := by rw [w₂, w₁] at z₁; linarith
  exact ⟨fun t => by rw [k₁, w₀, w₁, w₂]; ring, fun t => by rw [k₂, w₀, w₁, w₂]; ring,
    by rw [k₃, w₂]; ring⟩

end StateEstimation
