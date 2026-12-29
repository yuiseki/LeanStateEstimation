import LeanStateEstimation.Identifiability

/-!
# A landmark that is wrongly placed in the map, or an own error?

The plane is `ℂ`, with the landmark at `0`. The vehicle is at `p` with the heading `ψ`. It sees the
landmark from its own frame, at `sight p ψ = e^(-iψ) (-p)`. A map that has the landmark in the
wrong place by `o` reports the position `p + o`.

* `offset_eq`: `o = m + e^(iψ) b` for the map's position `m` and the sight `b`.
* `ambiguous_iff`: **without the heading, exactly the turns about the landmark are left**: `p`
  becomes `u p` and `o` becomes `o + (1 - u) p`, for any `u` with `|u| = 1`.
* `offset_determined_iff_of_views`: **several views with known turns in between determine
  everything iff the vehicle has moved.** Standing still or turning on the spot does not help.
* `offset_error_eq`, `offset_error_le`: a heading that is wrong by `ε` puts the offset wrong by
  `2 |sin (ε / 2)| d ≤ |ε| d`; `error_opposite`: the position is wrong by the opposite, so that their
  sum fits the map's position and nothing looks wrong.
* `offset_error_cubic`: if the error of the heading grows with `d²`, that of the offset with `d³`.
* `heading_from_motion`: the error of the heading that follows from having moved.
* `fused_error_le`, `fused_variance_ge`, `fused_variance_eq`: what a second heading, from the map,
  is worth; `map_heading_useless`: nothing, if the map may be turned by an unknown angle.
-/

open Complex

namespace StateEstimation

/-- The direction `e^(iψ)` of a heading. -/
noncomputable def dir (ψ : ℝ) : ℂ := exp (ψ * I)

theorem norm_dir (ψ : ℝ) : ‖dir ψ‖ = 1 := norm_exp_ofReal_mul_I ψ
theorem dir_ne_zero (ψ : ℝ) : dir ψ ≠ 0 := exp_ne_zero _
theorem dir_add (ψ φ : ℝ) : dir (ψ + φ) = dir ψ * dir φ := by
  rw [dir, dir, dir, ← exp_add]; push_cast; ring_nf

/-- The landmark as the vehicle sees it. -/
noncomputable def sight (p : ℂ) (ψ : ℝ) : ℂ := (dir ψ)⁻¹ * -p

theorem position_eq (p : ℂ) (ψ : ℝ) : p = -(dir ψ * sight p ψ) := by
  rw [sight, mul_inv_cancel_left₀ (dir_ne_zero ψ), neg_neg]

/-- **With the heading the offset is determined.** -/
theorem offset_eq (p o : ℂ) (ψ : ℝ) : o = (p + o) + dir ψ * sight p ψ := by
  rw [sight, mul_inv_cancel_left₀ (dir_ne_zero ψ)]; ring

/-- The same sight means: turned about the landmark. -/
theorem sight_eq_iff {p p' : ℂ} {ψ ψ' : ℝ} :
    sight p' ψ' = sight p ψ ↔ p' = dir ψ' / dir ψ * p := by
  have h := dir_ne_zero ψ
  have h' := dir_ne_zero ψ'
  rw [sight, sight]
  constructor
  · intro e
    field_simp at e ⊢
    linear_combination -e
  · rintro rfl
    field_simp

/-- **What sight and map leave open** when the heading is not known. -/
theorem ambiguous_iff {p p' o o' : ℂ} {ψ ψ' : ℝ} :
    (sight p' ψ' = sight p ψ ∧ p' + o' = p + o) ↔
      p' = dir ψ' / dir ψ * p ∧ o' = o + (1 - dir ψ' / dir ψ) * p := by
  rw [sight_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1] at h2; linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1, h2]; ring⟩

/-- One view without the heading determines the offset only from the landmark itself. -/
theorem offset_determined_iff {p o : ℂ} {ψ : ℝ} :
    (∀ p' o' ψ', sight p' ψ' = sight p ψ → p' + o' = p + o → o' = o) ↔ p = 0 := by
  constructor
  · intro h
    have e : dir (ψ + Real.pi) / dir ψ = -1 := by
      rw [dir_add, mul_div_cancel_left₀ _ (dir_ne_zero ψ), dir, exp_pi_mul_I]
    have h1 := h (-p) (o + 2 * p) (ψ + Real.pi) (sight_eq_iff.mpr (by rw [e]; ring)) (by ring)
    simpa using h1
  · rintro rfl p' o' ψ' h1 h2
    have := (ambiguous_iff.mp ⟨h1, h2⟩).2
    simpa using this

/-- **Several views**: at `p t`, with the heading `ψ + κ t`, where only the turns `κ` are known.
Offset and heading are determined iff two of the positions differ. -/
theorem offset_determined_iff_of_views {T : Type*} [Nonempty T] (p : T → ℂ) (κ : T → ℝ) (o : ℂ)
    (ψ : ℝ) :
    (∀ (p' : T → ℂ) (o' : ℂ) (ψ' : ℝ),
      (∀ t, sight (p' t) (ψ' + κ t) = sight (p t) (ψ + κ t) ∧ p' t + o' = p t + o) →
        o' = o ∧ dir ψ' = dir ψ) ↔ ∃ s t, p s ≠ p t := by
  have hq : ∀ ψ' t, dir (ψ' + κ t) / dir (ψ + κ t) = dir ψ' / dir ψ := fun ψ' t => by
    rw [dir_add, dir_add, mul_div_mul_right _ _ (dir_ne_zero _)]
  constructor
  · intro h
    by_contra hp
    push Not at hp
    obtain ⟨t₀⟩ := ‹Nonempty T›
    have e : dir (ψ + Real.pi) = -dir ψ := by
      rw [dir_add, dir, dir, exp_pi_mul_I, mul_neg_one]
    have e' : dir (ψ + Real.pi) / dir ψ = -1 := by
      rw [e, neg_div, div_self (dir_ne_zero ψ)]
    have h1 := (h (fun t => -p t) (o + 2 * p t₀) (ψ + Real.pi) fun t =>
      ⟨sight_eq_iff.mpr (by rw [hq, e']; ring), by rw [hp t t₀]; ring⟩).2
    rw [e] at h1
    exact dir_ne_zero ψ (self_eq_neg.mp h1.symm)
  · rintro ⟨s, t, hst⟩ p' o' ψ' h
    have h1 := (ambiguous_iff.mp (h s)).2
    have h2 := (ambiguous_iff.mp (h t)).2
    rw [hq] at h1 h2
    have h3 : (1 - dir ψ' / dir ψ) * (p s - p t) = 0 := by linear_combination h2 - h1
    have h4 := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hst)
    refine ⟨by rw [h1, h4]; ring, ?_⟩
    exact ((div_eq_one_iff_eq (dir_ne_zero ψ)).mp (sub_eq_zero.mp h4).symm)

/-! ## Errors -/

/-- The offset computed from the map's position `m`, the sight `b` and a heading. -/
noncomputable def offsetOf (m b : ℂ) (ψ : ℝ) : ℂ := m + dir ψ * b

theorem norm_dir_sub (ψ ε : ℝ) : ‖dir (ψ + ε) - dir ψ‖ = 2 * |Real.sin (ε / 2)| := by
  have h : dir (ψ + ε) - dir ψ = dir ψ * (exp (I * ε) - 1) := by
    rw [dir_add, dir, dir, mul_comm I]; ring
  rw [h, norm_mul, norm_dir, one_mul, norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two,
    Real.norm_eq_abs]

/-- **The error of the offset**, exactly, for a heading that is wrong by `ε`. -/
theorem offset_error_eq (p o : ℂ) (ψ ε : ℝ) :
    ‖offsetOf (p + o) (sight p ψ) (ψ + ε) - o‖ = 2 * |Real.sin (ε / 2)| * ‖p‖ := by
  have h : offsetOf (p + o) (sight p ψ) (ψ + ε) - o = (dir (ψ + ε) - dir ψ) * sight p ψ := by
    rw [offsetOf]; linear_combination -(offset_eq p o ψ)
  rw [h, norm_mul, norm_dir_sub, sight, norm_mul, norm_inv, norm_dir, norm_neg, inv_one, one_mul]

theorem two_abs_sin_half_le (ε : ℝ) : 2 * |Real.sin (ε / 2)| ≤ |ε| := by
  have h := Real.abs_sin_le_abs (x := ε / 2)
  rw [abs_div, abs_two] at h
  linarith

/-- **With errors of the map's position and of the sight** as well. -/
theorem offset_error_le (p o m b : ℂ) (ψ ε : ℝ) :
    ‖offsetOf m b (ψ + ε) - o‖ ≤ ‖m - (p + o)‖ + ‖b - sight p ψ‖ + |ε| * ‖p‖ := by
  have h : offsetOf m b (ψ + ε) - o = (m - (p + o)) + dir (ψ + ε) * (b - sight p ψ) +
      (offsetOf (p + o) (sight p ψ) (ψ + ε) - o) := by simp only [offsetOf]; ring
  rw [h]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_dir, one_mul, offset_error_eq]
  gcongr
  exact two_abs_sin_half_le ε

/-- **Position and offset are wrong by opposite amounts**: together they fit the map's position,
whatever the heading. -/
theorem error_opposite (m b : ℂ) (ψ : ℝ) : -(dir ψ * b) + offsetOf m b ψ = m := by
  rw [offsetOf]; ring

/-- An error of the heading that grows with the square of the distance. -/
theorem offset_error_cubic (p o : ℂ) (ψ : ℝ) {ε κ : ℝ} (h : |ε| ≤ κ * ‖p‖ ^ 2) :
    ‖offsetOf (p + o) (sight p ψ) (ψ + ε) - o‖ ≤ κ * ‖p‖ ^ 3 := by
  rw [offset_error_eq]
  calc _ ≤ (κ * ‖p‖ ^ 2) * ‖p‖ :=
        mul_le_mul_of_nonneg_right ((two_abs_sin_half_le ε).trans h) (norm_nonneg _)
    _ = _ := by ring

/-- **The heading from having moved.** `B` is the change of the (turned back) sight, `M` that of the
map's position, and `M = -u B` for the direction `u` of the heading. Measured with errors, `B'` and
`M'` give `u` with an error that is that of the positions over the distance moved. -/
theorem heading_from_motion {u B M B' M' : ℂ} (hu : ‖u‖ = 1) (h : M = -(u * B)) (hB : B' ≠ 0) :
    ‖-(M' / B') - u‖ ≤ (‖M' - M‖ + ‖B' - B‖) / ‖B'‖ := by
  have e : -(M' / B') - u = -((M' - M) + u * (B' - B)) / B' := by
    rw [h]; field_simp; ring
  rw [e, norm_div, norm_neg]
  gcongr
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, hu, one_mul])

/-! ## A second heading -/

/-- The weighted mean of two headings with the errors `ε₁` and `ε₂`. -/
theorem fused_error_le (p o : ℂ) (ψ ε₁ ε₂ : ℝ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ‖offsetOf (p + o) (sight p ψ) (w * (ψ + ε₁) + (1 - w) * (ψ + ε₂)) - o‖ ≤
      (w * |ε₁| + (1 - w) * |ε₂|) * ‖p‖ := by
  rw [show w * (ψ + ε₁) + (1 - w) * (ψ + ε₂) = ψ + (w * ε₁ + (1 - w) * ε₂) by ring,
    offset_error_eq]
  gcongr
  refine (two_abs_sin_half_le _).trans ((abs_add_le _ _).trans_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]

/-- **No weights do better** than the variance `s₁ s₂ / (s₁ + s₂)` for independent errors of the
variances `s₁` and `s₂`. -/
theorem fused_variance_ge {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : 0 < s₂) (w : ℝ) :
    s₁ * s₂ / (s₁ + s₂) ≤ w ^ 2 * s₁ + (1 - w) ^ 2 * s₂ := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (w * (s₁ + s₂) - s₂)]

/-- **These weights reach it.** It is less than either variance. -/
theorem fused_variance_eq {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : 0 < s₂) :
    (s₂ / (s₁ + s₂)) ^ 2 * s₁ + (1 - s₂ / (s₁ + s₂)) ^ 2 * s₂ = s₁ * s₂ / (s₁ + s₂) ∧
      s₁ * s₂ / (s₁ + s₂) < s₁ ∧ s₁ * s₂ / (s₁ + s₂) < s₂ := by
  have h : 0 < s₁ + s₂ := by positivity
  refine ⟨by field_simp; ring, ?_, ?_⟩ <;> rw [div_lt_iff₀ h] <;> nlinarith

/-- **A map that may itself be turned** by an unknown angle `φ` reports `ψ + φ`. That excludes no
heading, and hence no offset that was possible before. -/
theorem map_heading_useless (ψ φ ψ' : ℝ) : ∃ φ', ψ' + φ' = ψ + φ := ⟨ψ + φ - ψ', by ring⟩

end StateEstimation
