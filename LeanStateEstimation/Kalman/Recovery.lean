import LeanStateEstimation.Kalman.Gate

/-!
# Does a filter that refuses its observations come back?

The estimate is wrong. Observations with `rᵀ S⁻¹ r > γ` are refused, `S = A + R`, where `A = H P Hᵀ`
is the covariance of the predicted observation; after each refusal `A` becomes at least `k` times
as large.

* `accepted_within`: **a bound for the number of refusals**: if `A₀ ≥ λ`, `R ≥ ρ` and the
  innovations are at most `B`, one of the observations `0, …, N` is accepted, with
  `N = ⌈log_k ((B² / γ - ρ) / λ)⌉`.
* `residual_eq`, `residual_mahal_le`, `residual_le`: **what is left after the first accepted
  observation does not depend on how wrong the estimate was**: at most `√(γ R)` plus the error of the
  observation, in what is observed.
* `correction_sq_le`: any other quantity moves by at most `√γ` times its standard deviation, which
  the refusals have increased.
* `accepted_iff`: for one component and exact growth: refused exactly the first
  `⌈log_k ((r² / γ - R) / P₀)⌉` times. **The test sees only `r`**, so this is also when a repeated
  wrong observation is accepted; `never_accepted`: a condition that it is not, with process noise.
-/

open Matrix

namespace StateEstimation.Kalman

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-! ## How many refusals -/

omit [Fintype κ] [DecidableEq κ] in
theorem growth {A : ℕ → Matrix κ κ ℝ} {k : ℝ} (hk : 0 ≤ k) {n : ℕ}
    (h : ∀ j < n, (A (j + 1) - k • A j).PosSemidef) : (A n - k ^ n • A 0).PosSemidef := by
  induction n with
  | zero => simpa using PosSemidef.zero
  | succ n ih =>
    have h1 := (ih fun j hj => h j (by omega)).smul hk
    have h2 := (h n (by omega)).add h1
    convert h2 using 1
    rw [smul_sub, smul_smul, ← pow_succ']
    abel

/-- The statistic for a covariance that is at least `s`. -/
theorem mahal_le_div {S : Matrix κ κ ℝ} {s : ℝ} (hs : 0 < s)
    (h : (S - s • (1 : Matrix κ κ ℝ)).PosSemidef) (r : κ → ℝ) : mahal r S ≤ (r ⬝ᵥ r) / s := by
  have h1 : (s • (1 : Matrix κ κ ℝ)).PosDef := PosDef.one.smul hs
  have h2 : S.PosDef := by simpa using PosDef.posSemidef_add h h1
  refine (mahal_antitone h1 h2 h r).trans_eq ?_
  rw [mahal_smul PosDef.one r hs.ne', mahal, inv_one, one_mulVec, div_eq_inv_mul]

/-- **The filter accepts again**, at the latest after `⌈log_k ((B² / γ - ρ) / l)⌉` refusals.
`A j` is the covariance `H P Hᵀ` at the `j`-th observation. -/
theorem accepted_within {A : ℕ → Matrix κ κ ℝ} {R : Matrix κ κ ℝ} {r : ℕ → κ → ℝ}
    {k γ l ρ B : ℝ} (hk : 1 < k) (hγ : 0 < γ) (hl : 0 < l) (hρ : 0 ≤ ρ)
    (hA : (A 0 - l • (1 : Matrix κ κ ℝ)).PosSemidef) (hR : (R - ρ • (1 : Matrix κ κ ℝ)).PosSemidef)
    (hB : ∀ j, r j ⬝ᵥ r j ≤ B ^ 2)
    (hgrow : ∀ j, γ < mahal (r j) (A j + R) → (A (j + 1) - k • A j).PosSemidef) :
    ∃ j ≤ ⌈Real.logb k ((B ^ 2 / γ - ρ) / l)⌉₊, mahal (r j) (A j + R) ≤ γ := by
  set N := ⌈Real.logb k ((B ^ 2 / γ - ρ) / l)⌉₊ with hN
  by_contra hcon
  push Not at hcon
  have hk0 : 0 < k := by linarith
  have h1 := growth hk0.le fun j (hj : j < N) => hgrow j (hcon j hj.le)
  have hs : 0 < k ^ N * l + ρ := by positivity
  have h2 : (A N + R - (k ^ N * l + ρ) • (1 : Matrix κ κ ℝ)).PosSemidef := by
    have h3 := (h1.add (hA.smul (pow_nonneg hk0.le N))).add hR
    convert h3 using 1
    rw [smul_sub, smul_smul, add_smul]
    abel
  have h3 := mahal_le_div hs h2 (r N)
  have h4 : (B ^ 2 / γ - ρ) / l ≤ k ^ N := by
    rcases le_or_gt ((B ^ 2 / γ - ρ) / l) 0 with h | h
    · exact h.trans (by positivity)
    · have h' := (Real.logb_le_iff_le_rpow (y := (N : ℝ)) hk h).mp (Nat.le_ceil _)
      rwa [Real.rpow_natCast] at h'
  have h5 : B ^ 2 ≤ γ * (k ^ N * l + ρ) := by
    rw [div_le_iff₀ hl, sub_le_iff_le_add, div_le_iff₀ hγ] at h4
    linarith
  have h6 : (r N ⬝ᵥ r N) / (k ^ N * l + ρ) ≤ γ := (div_le_iff₀ hs).mpr ((hB N).trans h5)
  exact absurd (h3.trans h6) (not_le.mpr (hcon N le_rfl))

/-! ## After the first accepted observation -/

variable {H : Matrix κ ι ℝ} {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}

/-- **The error that is left**, in what is observed. `e` is the error of the prediction, `n` that of
the observation, and `H e + n` the innovation. -/
theorem residual_eq (hP : P.PosSemidef) (hR : R.PosDef) (e : ι → ℝ) (n : κ → ℝ) :
    H *ᵥ (e - (P * Hᵀ * (innovationCov H P R)⁻¹) *ᵥ (H *ᵥ e + n)) =
      R *ᵥ ((innovationCov H P R)⁻¹ *ᵥ (H *ᵥ e + n)) - n := by
  have hu : IsUnit (innovationCov H P R).det :=
    (isUnit_iff_isUnit_det _).mp (innovationCov_posDef H hP hR).isUnit
  set r := H *ᵥ e + n with hr
  set S := innovationCov H P R with hS
  have h1 : S *ᵥ (S⁻¹ *ᵥ r) = r := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 : (H * P * Hᵀ) *ᵥ (S⁻¹ *ᵥ r) = r - R *ᵥ (S⁻¹ *ᵥ r) := by
    rw [eq_sub_iff_add_eq, ← add_mulVec]; exact h1
  rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec, h2, hr]
  abel

/-- **Its size, for an accepted innovation**: at most `γ` in the measure of the observation's own
covariance, however wrong the prediction was. -/
theorem residual_mahal_le (hP : P.PosSemidef) (hR : R.PosDef) (r : κ → ℝ) :
    mahal (R *ᵥ ((innovationCov H P R)⁻¹ *ᵥ r)) R ≤ mahal r (innovationCov H P R) := by
  have hS := innovationCov_posDef H hP hR
  have hu : IsUnit (innovationCov H P R).det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have hu' : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR.isUnit
  set u := (innovationCov H P R)⁻¹ *ᵥ r with hu1
  have h1 : innovationCov H P R *ᵥ u = r := by
    rw [hu1, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 := (conj_posSemidef hP H).dotProduct_mulVec_nonneg u
  rw [star_trivial] at h2
  have h3 : u ⬝ᵥ innovationCov H P R *ᵥ u = u ⬝ᵥ (H * P * Hᵀ) *ᵥ u + u ⬝ᵥ R *ᵥ u := by
    rw [innovationCov, add_mulVec, dotProduct_add]
  have h4 : ∀ u, mahal (R *ᵥ u) R = u ⬝ᵥ R *ᵥ u := fun u => by
    rw [mahal, mulVec_mulVec, nonsing_inv_mul _ hu', one_mulVec, dotProduct_comm]
  rw [h4, mahal, ← hu1, dotProduct_comm r, ← h1, h3]
  linarith

/-- **For one component**: at most `√(γ R)` and the error of the observation are left. -/
theorem residual_le {P R γ e n : ℝ} (hP : 0 ≤ P) (hR : 0 < R)
    (h : (e + n) ^ 2 / (P + R) ≤ γ) :
    |e - P / (P + R) * (e + n)| ≤ √(γ * R * (R / (P + R))) + |n| ∧
      √(γ * R * (R / (P + R))) ≤ √(γ * R) := by
  have hS : 0 < P + R := by linarith
  have hγ : 0 ≤ γ := le_trans (by positivity) h
  constructor
  · have e1 : e - P / (P + R) * (e + n) = R / (P + R) * (e + n) - n := by field_simp; ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add_left (Real.abs_le_sqrt ?_) _)
    calc (R / (P + R) * (e + n)) ^ 2 = R * (R / (P + R)) * ((e + n) ^ 2 / (P + R)) := by
          field_simp
      _ ≤ R * (R / (P + R)) * γ := by gcongr
      _ = _ := by ring
  · refine Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) ?_)
    rw [div_le_one hS]; linarith

/-- **How far an accepted observation moves any quantity** `g · x`: at most `√γ` times its standard
deviation. After refusals that deviation is large, also for what is not observed itself. -/
theorem correction_sq_le (hP : P.PosSemidef) (hR : R.PosDef) {γ : ℝ} {r : κ → ℝ}
    (h : mahal r (innovationCov H P R) ≤ γ) (g : ι → ℝ) :
    (g ⬝ᵥ (P * Hᵀ * (innovationCov H P R)⁻¹) *ᵥ r) ^ 2 ≤ γ * (g ⬝ᵥ P *ᵥ g) := by
  classical
  have hS := innovationCov_posDef H hP hR
  have hu : IsUnit (innovationCov H P R).det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have hSi : ((innovationCov H P R)⁻¹)ᵀ = (innovationCov H P R)⁻¹ :=
    transpose_eq hS.inv.posSemidef
  have hPt := transpose_eq hP
  set S := innovationCov H P R with hSd
  set u := S⁻¹ *ᵥ (H *ᵥ (P *ᵥ g)) with hu1
  have h1 : g ⬝ᵥ (P * Hᵀ * S⁻¹) *ᵥ r = u ⬝ᵥ r := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_mul, transpose_transpose,
      hSi, hPt, ← mulVec_mulVec, ← mulVec_mulVec]
  have h2 : S *ᵥ u = H *ᵥ (P *ᵥ g) := by
    rw [hu1, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h3 : u ⬝ᵥ S *ᵥ u ≤ g ⬝ᵥ P *ᵥ g := by
    have h4 := (update_posSemidef hP hR.posSemidef
      (isKalmanGain_inv H hP hR)).dotProduct_mulVec_nonneg g
    rw [star_trivial, sub_mulVec, dotProduct_sub, ← hSd, Matrix.mul_assoc (P * Hᵀ * S⁻¹),
      ← mulVec_mulVec, ← mulVec_mulVec g H P] at h4
    have h5 : g ⬝ᵥ (P * Hᵀ * S⁻¹) *ᵥ (H *ᵥ (P *ᵥ g)) = u ⬝ᵥ S *ᵥ u := by
      rw [h2, dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_mul,
        transpose_transpose, hSi, hPt, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [h5] at h4
    linarith
  have h6 : 0 ≤ u ⬝ᵥ S *ᵥ u := by
    have := hS.posSemidef.dotProduct_mulVec_nonneg u
    rwa [star_trivial] at this
  have h7 : ∀ s : ℝ, 2 * (s * (u ⬝ᵥ r)) - s ^ 2 * (u ⬝ᵥ S *ᵥ u) ≤ γ := fun s => by
    have := (le_mahal hS r (s • u)).trans h
    rw [smul_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [smul_eq_mul] at this
    linarith
  have hγ : 0 ≤ γ := by simpa using h7 0
  rw [h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hγ)
  set a := u ⬝ᵥ r
  set b := u ⬝ᵥ S *ᵥ u
  rcases h6.eq_or_lt with hb | hb
  · rw [← hb] at h7 ⊢
    by_cases ha : a = 0
    · rw [ha]; simp
    · have := h7 ((γ + 1) / a)
      rw [div_mul_cancel₀ _ ha] at this
      linarith
  · have := h7 (a / b)
    have e : 2 * (a / b * a) - (a / b) ^ 2 * b = a ^ 2 / b := by field_simp; ring
    rwa [e, div_le_iff₀ hb] at this

/-! ## Repeated wrong observations -/

/-- **When an innovation `r` is accepted**, for one component: after exactly
`⌈log_k ((r² / γ - R) / P₀)⌉` refusals, right or wrong. -/
theorem accepted_iff {k γ P₀ R r : ℝ} (hk : 1 < k) (hγ : 0 < γ) (hP : 0 < P₀) (hR : 0 ≤ R)
    (hr : γ * R < r ^ 2) (j : ℕ) :
    r ^ 2 / (k ^ j * P₀ + R) ≤ γ ↔ ⌈Real.logb k ((r ^ 2 / γ - R) / P₀)⌉₊ ≤ j := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < (r ^ 2 / γ - R) / P₀ := by
    refine div_pos (sub_pos.mpr ?_) hP
    rw [lt_div_iff₀ hγ]; linarith
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow hk h1, Real.rpow_natCast, div_le_iff₀ hP,
    sub_le_iff_le_add, div_le_iff₀ hγ, div_le_iff₀ (by positivity), mul_comm γ]

/-- The variance after `j` refusals if each step also adds at most `Q`. -/
theorem variance_le {P : ℕ → ℝ} {k Q : ℝ} (hk : 1 < k)
    (h : ∀ j, P (j + 1) ≤ k * P j + Q) (n : ℕ) :
    P n + Q / (k - 1) ≤ k ^ n * (P 0 + Q / (k - 1)) := by
  have hk1 : 0 < k - 1 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have e : k * P n + Q + Q / (k - 1) = k * (P n + Q / (k - 1)) := by field_simp; ring
    calc _ ≤ k * P n + Q + Q / (k - 1) := by linarith [h n]
      _ ≤ k * (k ^ n * (P 0 + Q / (k - 1))) := by rw [e]; gcongr
      _ = _ := by ring

/-- **A run of `n` wrong observations is refused altogether** if they are at least `D` away and
`D² > γ (k^(n-1) (P₀ + Q / (k - 1)) + R)`. -/
theorem never_accepted {P r : ℕ → ℝ} {k γ Q R D : ℝ} {n : ℕ} (hk : 1 < k) (hγ : 0 < γ)
    (hQ : 0 ≤ Q) (hR : 0 < R) (hP : ∀ j, 0 ≤ P j) (h : ∀ j, P (j + 1) ≤ k * P j + Q)
    (hr : ∀ j, D ^ 2 ≤ r j ^ 2)
    (hD : γ * (k ^ (n - 1) * (P 0 + Q / (k - 1)) + R) < D ^ 2) :
    ∀ j < n, γ < r j ^ 2 / (P j + R) := by
  intro j hj
  have hk1 : 0 < k - 1 := by linarith
  have h1 := variance_le hk h j
  have h2 : 0 ≤ Q / (k - 1) := by positivity
  have h3 : k ^ j * (P 0 + Q / (k - 1)) ≤ k ^ (n - 1) * (P 0 + Q / (k - 1)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.le (by omega)) (add_nonneg (hP 0) h2)
  rw [lt_div_iff₀ (by linarith [hP j])]
  refine lt_of_le_of_lt ?_ (hD.trans_le (hr j))
  gcongr
  linarith

end StateEstimation.Kalman
