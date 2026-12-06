import Mathlib

/-!
# LeanStateEstimation v0 — frozen specification

General observation, Bayesian inversion, history-dependent filtering and
Hilbert-space optimal estimation. Mathlib is the only dependency.
All declarations in `Goal` are targets, not established results.
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace StateEstimation

noncomputable section

/-! Deterministic observations and their information content. -/

def Determines {X Y Z : Type*} (h : X → Y) (g : X → Z) : Prop :=
  ∀ x x', h x = h x' → g x = g x'

def Recoverable {X Y Z : Type*} (h : X → Y) (g : X → Z) : Prop :=
  ∃ d : Y → Z, ∀ x, d (h x) = g x

/-- Pointwise observational equivalence of statistical experiments. -/
def ObsEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (O : Kernel X Y) (x x' : X) : Prop := O x = O x'

/-- An estimator cannot create information by postprocessing observations. -/
def Distinguishes {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (O : Kernel X Y) : Prop := Function.Injective (fun x => O x)

/-! History-dependent filtering. `B h` is the current belief, `T` the
transition, `O` the next observation. The history type H is arbitrary. -/

section Filtering
variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

def predict (B : Kernel H X) (T : Kernel X X) : Kernel H X := T ∘ₖ B

/-- The joint conditional law of next observation and next state, given history. -/
def stepJoint (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y) : Kernel H (Y × X) :=
  ((predict B T) ⊗ₖ (O.comap Prod.snd measurable_snd)).map Prod.swap

def nextObservation (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y) : Kernel H Y :=
  O ∘ₖ predict B T

/-- Preflight repair (instances only): prediction by Markov kernels is Markov. -/
instance instIsMarkovKernelPredict (B : Kernel H X) (T : Kernel X X)
    [IsMarkovKernel B] [IsMarkovKernel T] : IsMarkovKernel (predict B T) := by
  unfold predict
  infer_instance

/-- Preflight repair (instances only): the joint step law is Markov. -/
instance instIsMarkovKernelStepJoint (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
    [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O] :
    IsMarkovKernel (stepJoint B T O) := by
  unfold stepJoint
  exact Kernel.IsMarkovKernel.map _ measurable_swap

/-- A jointly measurable Bayesian update, not a pointwise choice of posteriors. -/
def filterStep [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace.CountableOrCountablyGenerated H Y]
    (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
    [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O] : Kernel (H × Y) X :=
  (stepJoint B T O).condKernel

end Filtering

/-! Hilbert-space squared-error estimation. Work in L² to avoid conflating
pointwise versions and a.e. equivalence classes. -/

section L2
variable {Ω E : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The L² conditional expectation, viewed in the ambient L² space. -/
def estimate (hm : m ≤ m₀) (f : Lp E 2 μ) : Lp E 2 μ :=
  (condExpL2 E ℝ hm f : Lp E 2 μ)

def squaredRisk (f g : Lp E 2 μ) : ℝ := ‖f - g‖ ^ 2

end L2

namespace Goal

/-! ## A. Information and identifiability -/

/-- A target is recoverable iff constant on observation fibers. The decoder
need not be measurable; this is the purely set-theoretic theorem. -/
theorem recoverable_iff_determines {X Y Z : Type*} [Nonempty Z]
    (h : X → Y) (g : X → Z) : Recoverable h g ↔ Determines h g := by
  sorry

/-- Exact state recovery is equivalent to injectivity (with a total decoder). -/
theorem state_recoverable_iff_injective {X Y : Type*} [Nonempty X]
    (h : X → Y) : Recoverable h id ↔ Function.Injective h := by
  sorry

/-- Coarsening cannot make an unrecoverable target recoverable. -/
theorem determines_of_coarsen {X Y Z W : Type*} (h : X → Y) (c : Y → W)
    (g : X → Z) (hc : Determines (c ∘ h) g) : Determines h g := by
  sorry

/-- Equal observation laws stay equal under every stochastic postprocessing. -/
theorem obsEquiv_postprocess {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (O : Kernel X Y) (D : Kernel Y Z) {x x' : X}
    (h : ObsEquiv O x x') : ObsEquiv (D ∘ₖ O) x x' := by
  sorry

/-- Exact stochastic reconstruction of a state forces identifiable observation laws. -/
theorem distinguishes_of_exact_decoder {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    (O : Kernel X Y) (D : Kernel Y X)
    (h : D ∘ₖ O = Kernel.id) : Distinguishes O := by
  sorry

/-- Two experiments that are stochastic postprocessings of one another have
identical optimal Bayes risk for every prior and loss (Blackwell equivalence,
one direction only; no converse is asserted). -/
theorem bayesRisk_eq_of_mutual_postprocess {X Y Z A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace A]
    (O : Kernel X Y) (P : Kernel X Z) (D : Kernel Y Z) (E : Kernel Z Y)
    [IsMarkovKernel D] [IsMarkovKernel E]
    (hP : P = D ∘ₖ O) (hO : O = E ∘ₖ P)
    (loss : X → A → ℝ≥0∞) (μ : Measure X) :
    bayesRisk loss O μ = bayesRisk loss P μ := by
  sorry

/-! ## B. Bayesian inversion and exact observations -/

/-- A deterministic observation with a measurable left inverse yields the
Dirac law at that inverse, for almost every observation under the prior. -/
theorem posterior_of_leftInverse {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → Y) (d : Y → X) (hh : Measurable h) (hd : Measurable d)
    (hinv : Function.LeftInverse d h) :
    posterior (Kernel.deterministic h hh) μ =ᵐ[μ.map h] Kernel.deterministic d hd := by
  sorry

/-- A positive-mass observed atom obeys the elementary Bayes formula; the
state space need not be discrete and the observation space need not be finite. -/
theorem posterior_atom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (O : Kernel X Y) [IsMarkovKernel O]
    (y : Y) (hy : (O ∘ₘ μ) {y} ≠ 0) (s : Set X) (hs : MeasurableSet s) :
    posterior O μ y s = ((O ∘ₘ μ) {y})⁻¹ * ∫⁻ x in s, O x {y} ∂μ := by
  sorry

/-! ## C. General filtering, including dependence on history -/

section Filtering
variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
  [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O]

/-- Fixing a history recovers the usual generative law of state and observation. -/
theorem stepJoint_apply (h : H) :
    stepJoint B T O h = ((predict B T h) ⊗ₘ O).map Prod.swap := by
  sorry

/-- The predicted observation distribution is the first marginal of the joint law. -/
theorem stepJoint_fst : (stepJoint B T O).fst = nextObservation B T O := by
  sorry

variable [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace.CountableOrCountablyGenerated H Y]

/-- The updated belief disintegrates the jointly generated observation-state law. -/
theorem filterStep_disintegrates :
    nextObservation B T O ⊗ₖ filterStep B T O = stepJoint B T O := by
  sorry

/-- The jointly measurable update agrees with ordinary Bayesian inversion for
every fixed history, a.e. under that history's predicted observation law. -/
theorem filterStep_ae_posterior (h : H) :
    (fun y => filterStep B T O (h, y)) =ᵐ[nextObservation B T O h]
      (posterior O (predict B T h)) := by
  sorry

/-- For an arbitrary prior law of histories, sequentially generating the new
observation then the updated state reproduces the full joint law. -/
theorem filterStep_joint_law (ν : Measure H) [IsProbabilityMeasure ν] :
    (ν ⊗ₘ stepJoint B T O).map MeasurableEquiv.prodAssoc.symm =
      (ν ⊗ₘ nextObservation B T O) ⊗ₘ filterStep B T O := by
  sorry

/-- Averaging the updated belief over the newly observed data recovers the
predicted state law. This is the calibration / total probability identity. -/
theorem filterStep_average (h : H) :
    (Kernel.comap (filterStep B T O) (fun y : Y => (h, y)) measurable_prodMk_left)
        ∘ₘ nextObservation B T O h = predict B T h := by
  sorry

end Filtering

/-! ## D. Optimal estimation and the value of information -/

section L2
variable {Ω E : Type*} {m₀ m m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Orthogonality gives an exact excess-risk identity, not just optimality. -/
theorem squaredRisk_decomposition (hm : m ≤ m₀) (f g : Lp E 2 μ)
    (hg : AEStronglyMeasurable[m] (g : Ω → E) μ) :
    squaredRisk f g = squaredRisk f (estimate hm f) + squaredRisk (estimate hm f) g := by
  sorry

/-- Conditional expectation minimizes squared-error loss among estimators
measurable with respect to the available information. -/
theorem estimate_optimal (hm : m ≤ m₀) (f g : Lp E 2 μ)
    (hg : AEStronglyMeasurable[m] (g : Ω → E) μ) :
    squaredRisk f (estimate hm f) ≤ squaredRisk f g := by
  sorry

/-- Equality of optimal risks characterizes the unique L² estimator. -/
theorem estimate_unique (hm : m ≤ m₀) (f g : Lp E 2 μ)
    (hg : AEStronglyMeasurable[m] (g : Ω → E) μ)
    (heq : squaredRisk f g = squaredRisk f (estimate hm f)) :
    g = estimate hm f := by
  sorry

/-- Additional information gives an exact nonnegative reduction of optimal risk. -/
theorem information_gain_identity (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀)
    (h₁₂ : m₁ ≤ m₂) (f : Lp E 2 μ) :
    squaredRisk f (estimate h₁ f) = squaredRisk f (estimate h₂ f) +
      squaredRisk (estimate h₂ f) (estimate h₁ f) := by
  sorry

/-- Zero optimal loss is equivalent to the target already being measurable
with respect to the available information, modulo null sets. -/
theorem zero_risk_iff_measurable (hm : m ≤ m₀) (f : Lp E 2 μ) :
    squaredRisk f (estimate hm f) = 0 ↔ AEStronglyMeasurable[m] (f : Ω → E) μ := by
  sorry

end L2

/-! ## E. Regression: partial observability is genuine, not a computational issue. -/

/-- Observing only the first coordinate recovers it, but not the other one. -/
theorem product_observation :
    Recoverable (Prod.fst : ℝ × ℝ → ℝ) Prod.fst ∧
    ¬ Determines (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) := by
  sorry

/-- Adding the missing observation makes the full state recoverable. -/
theorem product_full_observation :
    Recoverable (fun x : ℝ × ℝ => (x.1, x.2)) id := by
  sorry

end Goal
end
end StateEstimation
