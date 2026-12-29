import Mathlib

/-!
# The covariance matrices of a Kalman filter

Everything here is matrix algebra; the probabilistic meaning is in `Kalman/Filter.lean`.

* `predictCov`, `innovationCov`, `joseph`: prediction, the covariance of the innovation, and
  the covariance after a correction with an arbitrary gain. Each preserves positive
  semidefiniteness (`joseph_posSemidef` needs no condition on the gain).
* `IsKalmanGain`, `joseph_eq_of_isKalmanGain`: for the optimal gain Joseph's form is `P - K H P`.
* `joseph_sub_joseph`, `joseph_optimal`: any other gain is worse by `(L - K) S (L - K)ᵀ`.
* `update_le_prior`: a correction never increases the covariance.
* `short_form_not_posSemidef`: with another gain `P - K H P` need not be a covariance.
* `rescale_posSemidef`, `decouple_posSemidef`: inflating coordinates, and fixing some
  coordinates at given variances, keep a covariance a covariance.
* `diagonal_reset_not_posSemidef`: lowering a variance while keeping the correlations may not.
-/

open Matrix

namespace StateEstimation.Kalman

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The covariance after `x' = F x + w`, with `w` of covariance `Q`. -/
def predictCov (F P Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := F * P * Fᵀ + Q

/-- The covariance of the innovation `y - H m` for `y = H x + v`, with `v` of covariance `R`. -/
def innovationCov (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  H * P * Hᵀ + R

/-- `K` is the optimal gain. With an invertible innovation covariance `S` it is `P Hᵀ S⁻¹`. -/
def IsKalmanGain (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) :
    Prop := K * innovationCov H P R = P * Hᵀ

/-- Joseph's form: the covariance of the error after a correction with the gain `K`. -/
def joseph [DecidableEq ι] (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ

theorem conj_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (A : Matrix κ ι ℝ) :
    (A * P * Aᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same A

omit [Fintype ι] in
theorem transpose_eq {P : Matrix ι ι ℝ} (hP : P.PosSemidef) : Pᵀ = P := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq

theorem predictCov_posSemidef (F : Matrix ι ι ℝ) {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : (predictCov F P Q).PosSemidef :=
  (conj_posSemidef hP F).add hQ

theorem innovationCov_posSemidef (H : Matrix κ ι ℝ) {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) : (innovationCov H P R).PosSemidef :=
  (conj_posSemidef hP H).add hR

theorem innovationCov_posDef (H : Matrix κ ι ℝ) {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : (innovationCov H P R).PosDef :=
  PosDef.posSemidef_add (conj_posSemidef hP H) hR

/-- `P Hᵀ S⁻¹` is the optimal gain. -/
theorem isKalmanGain_inv [DecidableEq κ] (H : Matrix κ ι ℝ) {P : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    IsKalmanGain H P R (P * Hᵀ * (innovationCov H P R)⁻¹) := by
  have h : IsUnit (innovationCov H P R).det :=
    (isUnit_iff_isUnit_det _).mp (innovationCov_posDef H hP hR).isUnit
  rw [IsKalmanGain, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]

section Update
variable [DecidableEq ι] {H : Matrix κ ι ℝ} {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
  {K : Matrix ι κ ℝ}

/-- **Joseph's form is a covariance for every gain**, optimal or not. -/
theorem joseph_posSemidef (H : Matrix κ ι ℝ) (hP : P.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix ι κ ℝ) : (joseph H P R K).PosSemidef :=
  (conj_posSemidef hP _).add (conj_posSemidef hR K)

/-- Joseph's form written out. -/
theorem joseph_expand (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) :
    joseph H P R K = P - K * H * P - P * Hᵀ * Kᵀ + K * innovationCov H P R * Kᵀ := by
  simp only [joseph, innovationCov, transpose_sub, transpose_one, transpose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem joseph_eq_of_isKalmanGain (hK : IsKalmanGain H P R K) :
    joseph H P R K = P - K * H * P := by
  rw [joseph_expand, hK]; abel

/-- **What a gain loses against the optimal one.** -/
theorem joseph_sub_joseph (hP : P.PosSemidef) (hR : R.PosSemidef) (hK : IsKalmanGain H P R K)
    (L : Matrix ι κ ℝ) :
    joseph H P R L - joseph H P R K = (L - K) * innovationCov H P R * (L - K)ᵀ := by
  have hS := transpose_eq (innovationCov_posSemidef H hP hR)
  have h2 : innovationCov H P R * Kᵀ = H * P := by
    have := congrArg transpose hK
    rwa [transpose_mul, transpose_mul, transpose_transpose, hS, transpose_eq hP] at this
  rw [joseph_expand, joseph_eq_of_isKalmanGain hK, transpose_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc L _ Kᵀ, Matrix.mul_assoc K _ Kᵀ, h2, hK,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  abel

/-- **The Kalman gain is optimal** among all linear corrections, in the order of matrices. -/
theorem joseph_optimal (hP : P.PosSemidef) (hR : R.PosSemidef) (hK : IsKalmanGain H P R K)
    (L : Matrix ι κ ℝ) : (joseph H P R L - joseph H P R K).PosSemidef := by
  rw [joseph_sub_joseph hP hR hK]
  exact conj_posSemidef (innovationCov_posSemidef H hP hR) _

/-- The covariance after an optimal correction is positive semidefinite. -/
theorem update_posSemidef (hP : P.PosSemidef) (hR : R.PosSemidef) (hK : IsKalmanGain H P R K) :
    (P - K * H * P).PosSemidef :=
  joseph_eq_of_isKalmanGain hK ▸ joseph_posSemidef H hP hR K

/-- **A correction never increases the covariance.** -/
theorem update_le_prior (hP : P.PosSemidef) (hR : R.PosSemidef) (hK : IsKalmanGain H P R K) :
    (P - (P - K * H * P)).PosSemidef := by
  have h := joseph_optimal hP hR hK 0
  rwa [joseph_eq_of_isKalmanGain hK, show joseph H P R 0 = P by simp [joseph]] at h

end Update

/-- With a gain that is not the optimal one, `P - K H P` need not be positive semidefinite,
while Joseph's form always is. -/
theorem short_form_not_posSemidef :
    ∃ H P R K : Matrix (Fin 1) (Fin 1) ℝ, P.PosDef ∧ R.PosDef ∧ ¬ (P - K * H * P).PosSemidef := by
  refine ⟨1, 1, 1, 2, PosDef.one, PosDef.one, fun h => ?_⟩
  have := h.diag_nonneg (i := 0)
  norm_num [Matrix.mul_apply, Matrix.ofNat_apply] at this

/-! ## Changing a covariance by hand -/

section ByHand
variable [DecidableEq ι] {P : Matrix ι ι ℝ}

/-- Multiplying the standard deviations of the coordinates by `d` keeps the correlations. -/
theorem rescale_posSemidef (hP : P.PosSemidef) (d : ι → ℝ) :
    (diagonal d * P * diagonal d).PosSemidef := by
  simpa using conj_posSemidef hP (diagonal d)

/-- The coordinates outside `s` are cut off from the rest and given the variances `q`. -/
def decouple (s : ι → Prop) [DecidablePred s] (P : Matrix ι ι ℝ) (q : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => if s i ∧ s j then P i j else if i = j then q i else 0

/-- **Fixing some coordinates**: clearing their rows and columns and setting their variances
keeps a covariance a covariance. -/
theorem decouple_posSemidef (s : ι → Prop) [DecidablePred s] (hP : P.PosSemidef) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) : (decouple s P q).PosSemidef := by
  have h : decouple s P q = diagonal (fun i => if s i then 1 else 0) * P *
      diagonal (fun i => if s i then 1 else 0) + diagonal fun i => if s i then 0 else q i := by
    ext i j
    by_cases hi : s i <;> by_cases hj : s j <;> by_cases hij : i = j <;>
      simp_all [decouple]
  rw [h]
  exact (rescale_posSemidef hP _).add
    (PosSemidef.diagonal fun i => by dsimp only [Pi.zero_apply]; split_ifs <;> simp [hq])

end ByHand

/-- Lowering one variance and leaving the correlations is not allowed. -/
theorem diagonal_reset_not_posSemidef :
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬ (!![(1 / 4 : ℝ), 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  constructor
  · have h := conj_posSemidef (PosSemidef.one (n := Fin 1) (R := ℝ)) (of fun (_ : Fin 2) _ => 1)
    convert h using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · intro h
    have := h.det_nonneg
    norm_num [det_fin_two_of] at this

end StateEstimation.Kalman
