import LeanStateEstimation.HeightFloor

/-!
# What has to be added to tell a climb from a sinking floor

Range and accelerometer leave a common movement `d₀ + d₁ t + d₂ t²` open (`indistinguishable_iff`).

* `heights_determine_iff`: **heights from elsewhere at the times `S` settle everything exactly if `S`
  has three different times.**
* `heights_determine_of_bias_iff`: exactly two if the bias is known.
* `floor_heights_iff`: heights of the floor do as well as those of the vehicle.
* `level_floor_leaves`: knowing that the floor is level at both flights leaves one constant, so one
  height is enough then.
-/

namespace StateEstimation

/-- Not all in one pair: three different times. -/
theorem exists_three_iff (S : Set ℝ) : (¬∃ a b, S ⊆ {a, b}) ↔
    ∃ t₁ ∈ S, ∃ t₂ ∈ S, ∃ t₃ ∈ S, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
  constructor
  · intro h
    push Not at h
    obtain ⟨t₁, h₁, -⟩ := Set.not_subset.mp (h 0 0)
    obtain ⟨t₂, h₂, h₂'⟩ := Set.not_subset.mp (h t₁ t₁)
    obtain ⟨t₃, h₃, h₃'⟩ := Set.not_subset.mp (h t₁ t₂)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h₂' h₃'
    exact ⟨t₁, h₁, t₂, h₂, t₃, h₃, fun e => h₂'.1 e.symm, fun e => h₃'.1 e.symm,
      fun e => h₃'.2 e.symm⟩
  · rintro ⟨t₁, h₁, t₂, h₂, t₃, h₃, n₁, n₂, n₃⟩ ⟨a, b, h⟩
    have k₁ := h h₁; have k₂ := h h₂; have k₃ := h h₃
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k₁ k₂ k₃
    rcases k₁ with rfl | rfl <;> rcases k₂ with rfl | rfl <;> rcases k₃ with rfl | rfl <;>
      simp_all

/-- **How many heights are needed, exactly.** -/
theorem heights_determine_iff (S : Set ℝ) :
    (∀ x y : VerticalFlight, y.measured = x.measured → (∀ t ∈ S, y.h t = x.h t) →
      (∀ t, y.h t = x.h t) ∧ (∀ t, y.f t = x.f t) ∧ y.b = x.b) ↔
      ∃ t₁ ∈ S, ∃ t₂ ∈ S, ∃ t₃ ∈ S, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
  constructor
  · intro H
    rw [← exists_three_iff]
    rintro ⟨a, b, h⟩
    have := (H hovering (hovering.shift (a * b) (-(a + b)) 1) (indistinguishable _ _ _ _)
      fun t ht => ?_).2.2
    · norm_num [VerticalFlight.shift, hovering] at this
    · have hz : (t - a) * (t - b) = 0 := by
        rcases h ht with rfl | h'
        · simp
        · rw [Set.mem_singleton_iff.mp h']; simp
      simp only [VerticalFlight.shift, hovering]
      linear_combination hz
  · rintro ⟨t₁, h₁, t₂, h₂, t₃, h₃, n₁, n₂, n₃⟩ x y e hS
    exact camera_heights_determine e n₁ n₂ n₃ (hS _ h₁) (hS _ h₂) (hS _ h₃)

/-- **With a known bias two are needed**, and enough. -/
theorem heights_determine_of_bias_iff (S : Set ℝ) :
    (∀ x y : VerticalFlight, y.measured = x.measured → y.b = x.b → (∀ t ∈ S, y.h t = x.h t) →
      (∀ t, y.h t = x.h t) ∧ ∀ t, y.f t = x.f t) ↔ ∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≠ t₂ := by
  constructor
  · intro H
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ : ∃ a, ∀ t ∈ S, t = a := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨0, fun t ht => absurd ht (Set.notMem_empty t)⟩
      · exact ⟨a, fun t ht => h t ht a ha⟩
    have := (H hovering (hovering.shift (-a) 1 0) (indistinguishable _ _ _ _)
      (by simp [VerticalFlight.shift]) fun t ht => ?_).1 (a + 1)
    · norm_num [VerticalFlight.shift, hovering] at this
    · rw [ha t ht]; simp [VerticalFlight.shift, hovering]
  · rintro ⟨t₁, h₁, t₂, h₂, n⟩ x y e hb hS
    obtain ⟨d₀, d₁, d₂, k₁, k₂, k₃⟩ := (indistinguishable_iff x y).mp e
    have w₂ : d₂ = 0 := by linarith
    subst w₂
    have z₁ := k₁ t₁; have z₂ := k₁ t₂
    rw [hS _ h₁] at z₁; rw [hS _ h₂] at z₂
    have w₁ : d₁ = 0 := (mul_eq_zero.mp (show (t₁ - t₂) * d₁ = 0 by
      linear_combination z₂ - z₁)).resolve_left (sub_ne_zero.mpr n)
    subst w₁
    have w₀ : d₀ = 0 := by linarith
    subst w₀
    exact ⟨fun t => by rw [k₁]; ring, fun t => by rw [k₂]; ring⟩

/-- **Heights of the floor** say the same as those of the vehicle. -/
theorem floor_heights_iff {x y : VerticalFlight} (h : y.measured = x.measured) (t : ℝ) :
    y.f t = x.f t ↔ y.h t = x.h t := by
  have : y.h t - y.f t = x.h t - x.f t := congrFun (congrArg Prod.fst h) t
  constructor <;> intro e <;> linarith

/-- **A floor known to be level** leaves only one constant open: rate, acceleration and bias are
settled, and one height settles the rest. -/
theorem level_floor_leaves {x y : VerticalFlight} (h : y.measured = x.measured)
    (hx : ∀ t, x.f t = x.f 0) (hy : ∀ t, y.f t = y.f 0) :
    ∃ d, (∀ t, y.h t = x.h t + d) ∧ (∀ t, y.f t = x.f t + d) ∧ y.b = x.b := by
  obtain ⟨d₀, d₁, d₂, k₁, k₂, k₃⟩ := (indistinguishable_iff x y).mp h
  have e₀ := k₂ 0; have e₁ := k₂ 1; have e₂ := k₂ (-1)
  rw [hy, hx] at e₁ e₂
  have w₂ : d₂ = 0 := by linarith
  have w₁ : d₁ = 0 := by linarith
  subst w₂ w₁
  exact ⟨d₀, fun t => by rw [k₁]; ring, fun t => by rw [k₂]; ring, by rw [k₃]; ring⟩

end StateEstimation
