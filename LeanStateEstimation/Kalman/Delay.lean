import LeanStateEstimation.Kalman.Filter
import LeanStateEstimation.Kalman.Gate

/-!
# Observations that arrive late

The state was `x ~ N(m, P)`, the observation `z = H x + v` was made then, and it arrives when
the state is `x' = F x + b + w`, with `w ~ N(0, Q)`.

* `delayedJoint_eq`, `delayed_joint_ae_eq`: the exact conditional law of `x'` given `z`. It is the correction applied
  in the past and then predicted ("replay"), and also a correction of the present with the
  gain `F K` (`delayed_cov_eq`).
* `delayed_optimal`: no other gain does better.
* `retrodiction_exact`: carrying the state back, `z = H E x' + v` with `E F = 1`, is exact if
  there is no process noise.
* `innovationCov_retrodiction`: otherwise it overstates the innovation covariance by
  `H E Q (H E)ᵀ`; `retrodiction_overconfident`: and it may promise more than is possible.

The state is now a position and a velocity, and the observation the position a time `s` ago.

* `innovation_position`: the covariance of the predicted position is `A - s (B + Bᵀ) + s² D`.
* `gateCov`: the same without the correlation `B`.
* `mahal_gateCov_le_two_mul`: leaving `B` out at most doubles the gating statistic;
  `mahal_gateCov_le`: and lowers it when `s (B + Bᵀ)` is positive semidefinite, which is what
  prediction produces (`coast_correlation`); `gateCov_unboundedly_loose`: by any factor.
-/

open MeasureTheory ProbabilityTheory Matrix
open BayesianStatistics.General BayesianStatistics.Gaussian

namespace StateEstimation.Kalman

/-! ## The exact conditional law -/

section General
variable {X X' Z : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z]

/-- The law of the late observation and the present state. -/
noncomputable def delayedJoint (μ : Measure X) (T : Kernel X X') (O : Kernel X Z) :
    Measure (Z × X') := μ.bind (O ×ₖ T)

/-- **Replay is exact**: condition the past state, then predict. -/
theorem delayedJoint_eq [StandardBorelSpace X] [Nonempty X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : Kernel X X') [IsMarkovKernel T] (O : Kernel X Z)
    [IsMarkovKernel O] : delayedJoint μ T O = (O ∘ₘ μ) ⊗ₘ (T ∘ₖ posterior O μ) := by
  ext s hs
  have hm : Measurable fun p : Z × X => T p.2 (Prod.mk p.1 ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left (κ := T.comap Prod.snd measurable_snd)
      (t := (fun q : (Z × X) × X' => (q.1.1, q.2)) ⁻¹' s) (hs.preimage (by fun_prop))
  have hm2 : Measurable fun p : X × Z => T p.1 (Prod.mk p.2 ⁻¹' s) := hm.comp measurable_swap
  have h1 : ∫⁻ p, T p.2 (Prod.mk p.1 ⁻¹' s) ∂((O ∘ₘ μ) ⊗ₘ posterior O μ) =
      ∫⁻ p, T p.1 (Prod.mk p.2 ⁻¹' s) ∂(μ ⊗ₘ O) := by
    rw [compProd_posterior_eq_map_swap, lintegral_map hm measurable_swap]; rfl
  rw [Measure.lintegral_compProd hm,
    Measure.lintegral_compProd hm2] at h1
  rw [delayedJoint, Measure.bind_apply hs (Kernel.aemeasurable _), Measure.compProd_apply hs]
  refine Eq.trans (lintegral_congr fun x => ?_) (h1.symm.trans (lintegral_congr fun z => ?_))
  · rw [Kernel.prod_apply, Measure.prod_apply hs]
  · rw [Kernel.comp_apply, Measure.bind_apply (measurable_prodMk_left hs) (Kernel.aemeasurable _)]

end General

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {F P Q E : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {K G : Matrix ι κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Replay seen from the present: the gain is `F K`. -/
theorem delayed_cov_eq (F Q : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ)
    (K : Matrix ι κ ℝ) :
    predictCov F (P - K * H * P) Q = predictCov F P Q - F * K * H * P * Fᵀ := by
  simp only [predictCov, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem linMap_mul (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    linMap (A * B) x = linMap A (linMap B x) := by
  ext i
  simp only [linMap_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **The exact law of the present state given a late observation**, for almost every value of
the observation: mean `F m + b + F K (z - H m)`, covariance `F P Fᵀ + Q - F K H P Fᵀ`. -/
theorem delayed_joint_ae_eq (m b : EuclideanSpace ℝ ι) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) (hK : IsKalmanGain H P R K) :
    ∀ᵐ z ∂(linearObservation H R ∘ₘ multivariateGaussian m P),
      (affineStep F b Q ∘ₖ posterior (linearObservation H R) (multivariateGaussian m P)) z =
        multivariateGaussian (linMap F m + b + linMap (F * K) (z - linMap H m))
          (predictCov F P Q - F * K * H * P * Fᵀ) := by
  filter_upwards [posterior_linearObservation m hP hR hK] with z hz
  rw [Kernel.comp_apply, hz, affineStep_comp_gaussian _ _ _ (update_posSemidef hP hR hK) hQ,
    delayed_cov_eq, map_add, linMap_mul]
  congr 1
  abel

omit [DecidableEq ι] [DecidableEq κ] in
/-- **No other gain does better on a late observation.** The left matrix is the covariance of
`x' - (F m + b + L (z - H m))`. -/
theorem delayed_optimal (hP : P.PosSemidef) (hR : R.PosSemidef) (F Q : Matrix ι ι ℝ)
    (hK : IsKalmanGain H P R K) (L : Matrix ι κ ℝ) :
    ((F - L * H) * P * (F - L * H)ᵀ + L * R * Lᵀ + Q -
      (predictCov F P Q - F * K * H * P * Fᵀ)).PosSemidef := by
  have hS := transpose_eq (innovationCov_posSemidef H hP hR)
  have h2 : innovationCov H P R * Kᵀ = H * P := by
    have := congrArg transpose hK
    rwa [transpose_mul, transpose_mul, transpose_transpose, hS, transpose_eq hP] at this
  have h : (F - L * H) * P * (F - L * H)ᵀ + L * R * Lᵀ + Q -
      (predictCov F P Q - F * K * H * P * Fᵀ) =
      (L - F * K) * innovationCov H P R * (L - F * K)ᵀ := by
    have e1 : F * K * innovationCov H P R = F * (P * Hᵀ) := by rw [Matrix.mul_assoc, hK]
    have e2 : L * innovationCov H P R * (F * K)ᵀ = L * (H * P) * Fᵀ := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (innovationCov H P R), h2,
        ← Matrix.mul_assoc]
    have e3 : F * (P * Hᵀ) * (F * K)ᵀ = F * K * H * P * Fᵀ := by
      rw [← e1, transpose_mul, Matrix.mul_assoc (F * K), ← Matrix.mul_assoc _ Kᵀ, h2]
      simp only [Matrix.mul_assoc]
    have e4 : (L - F * K) * innovationCov H P R * (L - F * K)ᵀ =
        L * innovationCov H P R * Lᵀ - L * (H * P) * Fᵀ -
          (F * (P * Hᵀ) * Lᵀ - F * K * H * P * Fᵀ) := by
      rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3]
    rw [e4]
    simp only [innovationCov, predictCov, transpose_sub, transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [h]
  exact conj_posSemidef (innovationCov_posSemidef H hP hR) _

/-! ## Carrying the state back -/

omit [Fintype κ] [DecidableEq κ] in
/-- **Process noise makes the retrodicted innovation look too uncertain.** -/
theorem innovationCov_retrodiction (hE : E * F = 1) :
    innovationCov (H * E) (predictCov F P Q) R =
      innovationCov H P R + H * E * Q * (H * E)ᵀ := by
  have h : H * E * F = H := by rw [Matrix.mul_assoc, hE, Matrix.mul_one]
  have h' : Fᵀ * (H * E)ᵀ = Hᵀ := by rw [← transpose_mul, h]
  have h3 : H * E * (F * P * Fᵀ) * (H * E)ᵀ = H * P * Hᵀ := by
    calc _ = H * E * F * P * (Fᵀ * (H * E)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, h']
  rw [innovationCov, predictCov, Matrix.mul_add, Matrix.add_mul, h3, innovationCov]
  abel

omit [DecidableEq κ] in
/-- **Without process noise carrying the state back is exact**: `F K` is the optimal gain for
`z = H E x' + v`, and the covariance is that of replay. -/
theorem retrodiction_exact (hE : E * F = 1) (hK : IsKalmanGain H P R K) :
    IsKalmanGain (H * E) (predictCov F P 0) R (F * K) ∧
      predictCov F P 0 - F * K * (H * E) * predictCov F P 0 =
        predictCov F (P - K * H * P) 0 := by
  have h : H * E * F = H := by rw [Matrix.mul_assoc, hE, Matrix.mul_one]
  have h' : Fᵀ * (H * E)ᵀ = Hᵀ := by rw [← transpose_mul, h]
  constructor
  · rw [IsKalmanGain, innovationCov_retrodiction hE, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_assoc, hK, predictCov, add_zero, Matrix.mul_assoc (F * P), h', Matrix.mul_assoc]
  · rw [delayed_cov_eq]
    congr 1
    calc _ = F * K * (H * E * F) * P * Fᵀ := by simp only [predictCov, add_zero, Matrix.mul_assoc]
      _ = _ := by rw [h]

/-- With process noise it can promise more than is possible: the past was known exactly, so the
late observation says nothing and the variance stays `1`, but it is said to fall to `1/2`. -/
theorem retrodiction_overconfident :
    ∃ F E P Q H R K G : Matrix (Fin 1) (Fin 1) ℝ, E * F = 1 ∧ P.PosSemidef ∧ Q.PosSemidef ∧
      R.PosDef ∧ IsKalmanGain H P R K ∧ IsKalmanGain (H * E) (predictCov F P Q) R G ∧
      predictCov F (P - K * H * P) Q = 1 ∧
      predictCov F P Q - G * (H * E) * predictCov F P Q = (1 / 2 : ℝ) • 1 := by
  refine ⟨1, 1, 0, 1, 1, 1, 0, (1 / 2 : ℝ) • 1, by simp, .zero, .one, .one, ?_, ?_, ?_, ?_⟩
  · simp [IsKalmanGain]
  · ext i j; fin_cases i; fin_cases j
    norm_num [innovationCov, predictCov, Matrix.mul_apply, Matrix.ofNat_apply]
  · simp [predictCov]
  · ext i j; fin_cases i; fin_cases j
    norm_num [predictCov, Matrix.mul_apply]

/-! ## Position and velocity -/

section Position
variable {n : Type*} [Fintype n] [DecidableEq n] {A B D : Matrix n n ℝ} {R : Matrix n n ℝ}

/-- The state is `(position, velocity)`; the position a time `s` ago was `p - s v`. -/
def backPosition (n : Type*) [DecidableEq n] (s : ℝ) : Matrix n (n ⊕ n) ℝ := fromCols 1 ((-s) • 1)

/-- The covariance of the position a time `s` ago if the correlation between position and
velocity is left out. -/
def gateCov (A D : Matrix n n ℝ) (s : ℝ) : Matrix n n ℝ := A + s ^ 2 • D

theorem innovation_position (A B D R : Matrix n n ℝ) (s : ℝ) :
    innovationCov (backPosition n s) (fromBlocks A B Bᵀ D) R =
      gateCov A D s - s • (B + Bᵀ) + R := by
  rw [innovationCov, backPosition, transpose_fromCols, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, gateCov]
  simp only [Matrix.one_mul, transpose_one, Matrix.mul_one, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul, sq]
  module

/-- `A - s (B + Bᵀ) + s² D` is positive semidefinite for every `s`. -/
theorem back_posSemidef (h : (fromBlocks A B Bᵀ D).PosSemidef) (s : ℝ) :
    (gateCov A D s - s • (B + Bᵀ)).PosSemidef := by
  have := innovation_position A B D 0 s
  rw [add_zero, innovationCov, add_zero] at this
  exact this ▸ conj_posSemidef h _

theorem gateCov_posSemidef (h : (fromBlocks A B Bᵀ D).PosSemidef) (s : ℝ) :
    (gateCov A D s).PosSemidef := by
  have h1 := ((back_posSemidef h s).add (back_posSemidef h (-s))).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  convert h1 using 1
  simp only [gateCov, neg_sq]
  module

/-- **Leaving out the correlation at most doubles the statistic**, so whatever the exact
gate accepts at the threshold `γ / 2`, this one accepts at `γ`. -/
theorem mahal_gateCov_le_two_mul (h : (fromBlocks A B Bᵀ D).PosSemidef) (hR : R.PosDef) (s : ℝ)
    (r : n → ℝ) : mahal r (gateCov A D s + R) ≤
      2 * mahal r (innovationCov (backPosition n s) (fromBlocks A B Bᵀ D) R) := by
  have h1 : (gateCov A D s + R).PosDef := PosDef.posSemidef_add (gateCov_posSemidef h s) hR
  have h2 := mahal_antitone (innovationCov_posDef (backPosition n s) h hR)
    (h1.smul (show (0 : ℝ) < 2 by norm_num)) (r := r) (by
      convert ((back_posSemidef h (-s)).add hR.posSemidef) using 1
      rw [innovation_position]
      simp only [gateCov, neg_sq]
      module)
  rw [mahal_smul h1 r two_ne_zero] at h2
  linarith

/-- **When position and velocity are positively correlated the gate is too loose.** -/
theorem mahal_gateCov_le (h : (fromBlocks A B Bᵀ D).PosSemidef) (hR : R.PosDef) {s : ℝ}
    (hB : (s • (B + Bᵀ)).PosSemidef) (r : n → ℝ) : mahal r (gateCov A D s + R) ≤
      mahal r (innovationCov (backPosition n s) (fromBlocks A B Bᵀ D) R) := by
  refine mahal_antitone (innovationCov_posDef _ h hR)
    (PosDef.posSemidef_add (gateCov_posSemidef h s) hR) ?_ r
  convert hB using 1
  rw [innovation_position]
  abel

/-- **By any factor**: the exact statistic can be more than `c` times that of the gate. -/
theorem gateCov_unboundedly_loose (c : ℝ) :
    ∃ A B D : Matrix (Fin 1) (Fin 1) ℝ, (fromBlocks A B Bᵀ D).PosSemidef ∧
      c * mahal (fun _ => 1) (gateCov A D 1 + 1) <
        mahal (fun _ => 1) (innovationCov (backPosition (Fin 1) 1) (fromBlocks A B Bᵀ D) 1) := by
  set q : ℝ := |c| with hq
  have hq0 : 0 ≤ q := abs_nonneg c
  refine ⟨q • 1, q • 1, q • 1, ?_, ?_⟩
  · have h := (conj_posSemidef (PosSemidef.one (n := Fin 1) (R := ℝ))
      (fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))).smul hq0
    convert h using 1
    rw [Matrix.mul_one, transpose_fromRows, fromRows_mul_fromCols, fromBlocks_smul]
    simp
  · have e1 : gateCov (q • 1) (q • 1) 1 + 1 = (2 * q + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [gateCov]; module
    have e2 : innovationCov (backPosition (Fin 1) 1)
        (fromBlocks (q • 1) (q • 1) (q • 1)ᵀ (q • 1)) 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [innovation_position, gateCov, transpose_smul, transpose_one]; module
    rw [e2, e1, mahal_smul .one _ (by positivity)]
    simp only [mahal, inv_one, one_mulVec, dotProduct, Finset.univ_unique, Finset.sum_const,
      Finset.card_singleton, one_smul, mul_one]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [le_abs_self c]

/-- **Prediction makes position and velocity positively correlated**: over a time `t` without
observations the correlation grows by `t D`. -/
theorem coast_correlation (A B D : Matrix n n ℝ) (t : ℝ) :
    predictCov (fromBlocks 1 (t • 1) 0 1) (fromBlocks A B Bᵀ D) 0 =
      fromBlocks (A + t • (B + Bᵀ) + t ^ 2 • D) (B + t • D) (Bᵀ + t • D) D := by
  rw [predictCov, add_zero, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, transpose_one, transpose_zero,
    Matrix.mul_one, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, zero_add, smul_add,
    smul_smul, sq]
  congr 1
  abel

end Position

end StateEstimation.Kalman
