import LeanStateEstimation.Kalman.Covariance
import LeanBayesianStatistics.Gaussian.LinearModel
import LeanBayesianStatistics.General.Filtering

/-!
# The Kalman filter is the exact Bayesian filter of a linear Gaussian model

A model `Model ι κ` consists of a Gaussian law of the first state and, for every step,
`x' = F x + b + w` with `w ~ N(0, Q)` and `y = H x' + v` with `v ~ N(0, R)`, all independent.
Everything may change from step to step, and all covariances may be singular. A step without an
observation is one with `H = 0`.

* `Model.joint n`: the law of the first `n` observations and the state after them, defined
  from the model without reference to any filter.
* `Model.mean`, `Model.cov`: the recursion of the Kalman filter.
* `Model.joint_eq`: **the joint law is the law of the observations followed by
  `N(mean, cov)`**, for every `n`.
* `Model.condKernel_ae_eq`: hence `N(mean, cov)` is the conditional law of the state given all
  observations so far, for almost every sequence of observations.
* `advance_compProd`: the step that carries the induction, for arbitrary state and observation
  spaces.
-/

open MeasureTheory ProbabilityTheory Matrix
open BayesianStatistics.General BayesianStatistics.Gaussian

namespace StateEstimation.Kalman

/-! ## One step on general spaces -/

section General
variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

/-- From the law of a history and a state to that of the history with one more observation and
the next state. -/
noncomputable def advance (J : Measure (H × X)) (T : Kernel X X) (O : Kernel X Y) :
    Measure ((H × Y) × X) :=
  (J ⊗ₘ (T ⊗ₖ O.comap Prod.snd measurable_snd).comap Prod.snd measurable_snd).map
    fun p => ((p.1.1, p.2.2), p.2.1)

variable (ν : Measure H) [IsProbabilityMeasure ν] (B : Kernel H X) [IsMarkovKernel B]
  (T : Kernel X X) [IsMarkovKernel T] (O : Kernel X Y) [IsMarkovKernel O]

theorem advance_eq_stepJoint :
    advance (ν ⊗ₘ B) T O = (ν ⊗ₘ stepJoint B T O).map MeasurableEquiv.prodAssoc.symm := by
  ext s hs
  have hm : Measurable fun p : (H × X) × X × Y => ((p.1.1, p.2.2), p.2.1) := by fun_prop
  rw [advance, Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm hs)),
    Measure.map_apply (MeasurableEquiv.measurable _) hs,
    Measure.compProd_apply (MeasurableEquiv.measurable _ hs)]
  refine lintegral_congr fun h => ?_
  have h1 := measurable_prodMk_left (x := h) (MeasurableEquiv.prodAssoc.symm.measurable hs)
  rw [stepJoint_apply, Measure.map_apply measurable_swap h1,
    Measure.compProd_apply (measurable_swap h1), predict, Kernel.comp_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _)
      (Kernel.measurable_kernel_prodMk_left (measurable_swap h1)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Kernel.comap_apply, Kernel.compProd_apply (measurable_prodMk_left (hm hs))]
  rfl

variable [StandardBorelSpace X] [Nonempty X]

/-- **One step of filtering.** If `G` is, for every history, a posterior of the predicted law,
then the joint law stays of the form "law of the history, then belief". -/
theorem advance_compProd (G : Kernel (H × Y) X) [IsMarkovKernel G]
    (hG : ∀ h, (fun y => G (h, y)) =ᵐ[O ∘ₘ predict B T h] posterior O (predict B T h)) :
    advance (ν ⊗ₘ B) T O = (ν ⊗ₘ nextObservation B T O) ⊗ₘ G := by
  have : IsMarkovKernel (nextObservation B T O) := by unfold nextObservation; infer_instance
  have h : stepJoint B T O = nextObservation B T O ⊗ₖ G := by
    ext h : 1
    rw [stepJoint_apply, ← compProd_posterior_eq_map_swap, Kernel.compProd_apply_eq_compProd_sectR,
      nextObservation, Kernel.comp_apply]
    exact Measure.compProd_congr (by filter_upwards [hG h] with y hy; rw [← hy]; rfl)
  rw [advance_eq_stepJoint, h]
  exact Measure.compProd_assoc

end General

/-! ## The linear Gaussian model -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The kernel `x ↦ N(F x + b, Q)`. -/
noncomputable def affineStep (F : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (Q : Matrix ι ι ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  shiftKernel (multivariateGaussian 0 Q) (fun x => linMap F x + b) (by fun_prop)

instance (F : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (Q : Matrix ι ι ℝ) :
    IsMarkovKernel (affineStep F b Q) := by unfold affineStep; infer_instance

theorem affineStep_apply (F : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (Q : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    affineStep F b Q x = multivariateGaussian (linMap F x + b) Q := by
  rw [affineStep, shiftKernel_apply, multivariateGaussian_map_add, add_zero]

/-- **The law of `H x + v`** for `x ~ N(m, P)` and independent `v ~ N(0, R)`. -/
theorem linearObservation_comp_gaussian (m : EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ)
    {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef) :
    linearObservation H R ∘ₘ multivariateGaussian m P =
      multivariateGaussian (linMap H m) (innovationCov H P R) := by
  have h1 : linearObservation H R ∘ₘ multivariateGaussian m P =
      (modelMeasure m P R).map fun p => linMap H p.1 + p.2 := by
    rw [← Measure.snd_compProd, linearObservation, compProd_shiftKernel, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop)]
    rfl
  have h2 : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => linMap H p.1 + p.2) =
      fun p => WithLp.toLp 2 fun j => obs H j p := by
    funext p; ext j; simp [linMap_apply, obs, param, noise]
  rw [h1, h2, map_toLp_eq_multivariateGaussian (hasGaussianLaw_param_obs m P H R).snd,
    covMat_obs m H hP hR]
  congr 1
  ext j
  simp [integral_obs]

/-- **Prediction**: `x' = F x + b + w` for a Gaussian `x`. -/
theorem affineStep_comp_gaussian (m : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    affineStep F b Q ∘ₘ multivariateGaussian m P =
      multivariateGaussian (linMap F m + b) (predictCov F P Q) := by
  have h : affineStep F b Q = (linearObservation F Q).map fun x => b + x := by
    ext1 x
    rw [Kernel.map_apply _ (by fun_prop), affineStep_apply, linearObservation_apply,
      multivariateGaussian_map_add, add_comm]
  rw [h, ← Measure.map_comp _ _ (by fun_prop), linearObservation_comp_gaussian m F hP hQ,
    multivariateGaussian_map_add, add_comm]
  rfl

/-- A linear Gaussian model that may change from step to step. -/
structure Model (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- mean and covariance of the first state -/
  m₀ : EuclideanSpace ℝ ι
  P₀ : Matrix ι ι ℝ
  /-- the transition `x' = F x + b + w`, with `w ~ N(0, Q)` -/
  F : ℕ → Matrix ι ι ℝ
  b : ℕ → EuclideanSpace ℝ ι
  Q : ℕ → Matrix ι ι ℝ
  /-- the observation `y = H x' + v`, with `v ~ N(0, R)` -/
  H : ℕ → Matrix κ ι ℝ
  R : ℕ → Matrix κ κ ℝ
  hP₀ : P₀.PosSemidef
  hQ : ∀ n, (Q n).PosSemidef
  hR : ∀ n, (R n).PosSemidef

/-- The first `n` observations. -/
def Hist (κ : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => Hist κ n × EuclideanSpace ℝ κ

instance instMeasurableSpaceHist : ∀ n, MeasurableSpace (Hist κ n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceHist n) inferInstance

namespace Model
variable (M : Model ι κ)

/-- The law of the first `n` observations and the state after them. -/
noncomputable def joint : ∀ n, Measure (Hist κ n × EuclideanSpace ℝ ι)
  | 0 => (Measure.dirac PUnit.unit).prod (multivariateGaussian M.m₀ M.P₀)
  | n + 1 => advance (joint n) (affineStep (M.F n) (M.b n) (M.Q n))
      (linearObservation (M.H n) (M.R n))

/-- A choice of optimal gains; `P Hᵀ S⁻¹` whenever the innovation covariance is invertible. -/
def IsGainSeq (K : ℕ → Matrix ι κ ℝ) (P : ℕ → Matrix ι ι ℝ) : Prop :=
  P 0 = M.P₀ ∧ ∀ n, IsKalmanGain (M.H n) (predictCov (M.F n) (P n) (M.Q n)) (M.R n) (K n) ∧
    P (n + 1) = predictCov (M.F n) (P n) (M.Q n) -
      K n * M.H n * predictCov (M.F n) (P n) (M.Q n)

theorem exists_gain (H : Matrix κ ι ℝ) {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) : ∃ K, IsKalmanGain H P R K :=
  exists_linearGain H hP hR

open Classical in
/-- An optimal gain, if there is one. -/
noncomputable def gainOf (H : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι κ ℝ := if h : ∃ K, IsKalmanGain H P R K then h.choose else 0

/-- The covariance of the Kalman filter after `n` observations. It does not depend on them. -/
noncomputable def cov : ℕ → Matrix ι ι ℝ
  | 0 => M.P₀
  | n + 1 =>
    let P := predictCov (M.F n) (cov n) (M.Q n)
    P - gainOf (M.H n) P (M.R n) * M.H n * P

/-- The covariance predicted for step `n`. -/
noncomputable def predCov (n : ℕ) : Matrix ι ι ℝ := predictCov (M.F n) (M.cov n) (M.Q n)

/-- The gain of step `n`. -/
noncomputable def gain (n : ℕ) : Matrix ι κ ℝ := gainOf (M.H n) (M.predCov n) (M.R n)

/-- The mean of the Kalman filter after the observations `h`. -/
noncomputable def mean : ∀ n, Hist κ n → EuclideanSpace ℝ ι
  | 0, _ => M.m₀
  | n + 1, h =>
    let m := linMap (M.F n) (mean n h.1) + M.b n
    m + linMap (M.gain n) (h.2 - linMap (M.H n) m)

theorem cov_posSemidef_and_gain : ∀ n, (M.cov n).PosSemidef ∧
    IsKalmanGain (M.H n) (M.predCov n) (M.R n) (M.gain n)
  | 0 => by
    have h : (M.predCov 0).PosSemidef := predictCov_posSemidef _ M.hP₀ (M.hQ 0)
    have he := exists_gain (M.H 0) h (M.hR 0)
    exact ⟨M.hP₀, by rw [gain, gainOf, dite_eq_left he]; exact he.choose_spec⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cov_posSemidef_and_gain n
    have h3 : (M.cov (n + 1)).PosSemidef :=
      update_posSemidef (predictCov_posSemidef _ h1 (M.hQ n)) (M.hR n) h2
    have h : (M.predCov (n + 1)).PosSemidef := predictCov_posSemidef _ h3 (M.hQ _)
    have he := exists_gain (M.H (n + 1)) h (M.hR (n + 1))
    exact ⟨h3, by rw [gain, gainOf, dite_eq_left he]; exact he.choose_spec⟩

theorem cov_posSemidef (n : ℕ) : (M.cov n).PosSemidef := (M.cov_posSemidef_and_gain n).1

theorem gain_isKalmanGain (n : ℕ) : IsKalmanGain (M.H n) (M.predCov n) (M.R n) (M.gain n) :=
  (M.cov_posSemidef_and_gain n).2

theorem predCov_posSemidef (n : ℕ) : (M.predCov n).PosSemidef :=
  predictCov_posSemidef _ (M.cov_posSemidef n) (M.hQ n)

/-- With positive definite observation noise the gain is the usual formula. -/
theorem gain_eq (n : ℕ) (hR : (M.R n).PosDef) :
    M.gain n = M.predCov n * (M.H n)ᵀ * (innovationCov (M.H n) (M.predCov n) (M.R n))⁻¹ := by
  have h : IsUnit (innovationCov (M.H n) (M.predCov n) (M.R n)).det :=
    (isUnit_iff_isUnit_det _).mp (innovationCov_posDef _ (M.predCov_posSemidef n) hR).isUnit
  rw [← M.gain_isKalmanGain n, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one]

theorem measurable_mean : ∀ n, Measurable (M.mean n)
  | 0 => measurable_const
  | n + 1 => by
    have h : Measurable fun h : Hist κ n × EuclideanSpace ℝ κ => M.mean n h.1 :=
      (measurable_mean n).comp measurable_fst
    have h2 : Measurable fun h : Hist κ n × EuclideanSpace ℝ κ => h.2 := measurable_snd
    have h1 : Measurable fun h : Hist κ n × EuclideanSpace ℝ κ =>
        linMap (M.F n) (M.mean n h.1) + M.b n :=
      ((linMap (M.F n)).continuous.measurable.comp h).add_const _
    exact h1.add ((linMap (M.gain n)).continuous.measurable.comp
      (h2.sub ((linMap (M.H n)).continuous.measurable.comp h1)))

/-- The belief of the Kalman filter, as a kernel on the observations. -/
noncomputable def belief (n : ℕ) : Kernel (Hist κ n) (EuclideanSpace ℝ ι) :=
  shiftKernel (multivariateGaussian 0 (M.cov n)) (M.mean n) (M.measurable_mean n)

instance instIsMarkovKernelBelief (n : ℕ) : IsMarkovKernel (M.belief n) := by unfold belief; infer_instance

theorem belief_apply (n : ℕ) (h : Hist κ n) :
    M.belief n h = multivariateGaussian (M.mean n h) (M.cov n) := by
  rw [belief, shiftKernel_apply, multivariateGaussian_map_add, add_zero]

/-- The law of the first `n` observations. -/
noncomputable def histLaw : ∀ n, Measure (Hist κ n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => histLaw n ⊗ₘ nextObservation (M.belief n) (affineStep (M.F n) (M.b n) (M.Q n))
      (linearObservation (M.H n) (M.R n))

instance instIsProbabilityMeasureHistLaw : ∀ n, IsProbabilityMeasure (M.histLaw n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | n + 1 => by
    have := instIsProbabilityMeasureHistLaw n
    have h : IsMarkovKernel (nextObservation (M.belief n) (affineStep (M.F n) (M.b n) (M.Q n))
        (linearObservation (M.H n) (M.R n))) := by unfold nextObservation; infer_instance
    change @IsProbabilityMeasure (Hist κ n × EuclideanSpace ℝ κ) _ (M.histLaw n ⊗ₘ _)
    infer_instance

/-- **The next observation**, given the ones so far, is `N(H m, S)` around its prediction. -/
theorem nextObservation_apply (n : ℕ) (h : Hist κ n) :
    nextObservation (M.belief n) (affineStep (M.F n) (M.b n) (M.Q n))
      (linearObservation (M.H n) (M.R n)) h =
      multivariateGaussian (linMap (M.H n) (linMap (M.F n) (M.mean n h) + M.b n))
        (innovationCov (M.H n) (M.predCov n) (M.R n)) := by
  rw [nextObservation, Kernel.comp_apply, predict, Kernel.comp_apply, belief_apply,
    affineStep_comp_gaussian _ _ _ (M.cov_posSemidef n) (M.hQ n),
    ← predCov, linearObservation_comp_gaussian _ _ (M.predCov_posSemidef n) (M.hR n)]

/-- **The Kalman filter is exact.** The law of the first `n` observations and the state is the
law of the observations followed by `N(mean, cov)`. -/
theorem joint_eq : ∀ n, M.joint n = M.histLaw n ⊗ₘ M.belief n
  | 0 => by
    have h : M.belief 0 = Kernel.const _ (multivariateGaussian M.m₀ M.P₀) := by
      ext1 h; rw [belief_apply]; rfl
    rw [h, Measure.compProd_const]; rfl
  | n + 1 => by
    change advance (M.joint n) _ _ = _
    rw [joint_eq n]
    have hK : @IsMarkovKernel (Hist κ n × EuclideanSpace ℝ κ) _ _ _ (M.belief (n + 1)) :=
      instIsMarkovKernelBelief M (n + 1)
    refine advance_compProd _ _ _ _ (M.belief (n + 1)) fun h => ?_
    have hp : predict (M.belief n) (affineStep (M.F n) (M.b n) (M.Q n)) h =
        multivariateGaussian (linMap (M.F n) (M.mean n h) + M.b n) (M.predCov n) := by
      rw [predict, Kernel.comp_apply, belief_apply,
        affineStep_comp_gaussian _ _ _ (M.cov_posSemidef n) (M.hQ n)]
      rfl
    have key : ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
        μ = multivariateGaussian (linMap (M.F n) (M.mean n h) + M.b n) (M.predCov n) →
        ∀ᵐ y ∂(linearObservation (M.H n) (M.R n) ∘ₘ μ),
          M.belief (n + 1) (h, y) = posterior (linearObservation (M.H n) (M.R n)) μ y := by
      rintro μ _ rfl
      filter_upwards [posterior_linearObservation _ (M.predCov_posSemidef n) (M.hR n)
        (M.gain_isKalmanGain n)] with y hy
      rw [hy]
      exact M.belief_apply (n + 1) (h, y)
    exact key _ hp

instance (n : ℕ) : IsProbabilityMeasure (M.joint n) := by rw [joint_eq]; infer_instance

theorem joint_fst (n : ℕ) : (M.joint n).fst = M.histLaw n := by
  rw [joint_eq, Measure.fst_compProd]

/-- **The belief of the Kalman filter is the conditional law of the state given all the
observations so far**, for almost every sequence of observations. -/
theorem condKernel_ae_eq (n : ℕ) :
    ∀ᵐ h ∂(M.joint n).fst, (M.joint n).condKernel h =
      multivariateGaussian (M.mean n h) (M.cov n) := by
  have h : M.joint n = (M.joint n).fst ⊗ₘ M.belief n := by rw [joint_fst, ← joint_eq]
  filter_upwards [eq_condKernel_of_measure_eq_compProd (M.belief n) h] with x hx
  rw [← M.belief_apply]; exact hx.symm

end Model

end StateEstimation.Kalman
