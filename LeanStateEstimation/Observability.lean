import LeanStateEstimation.Identifiability

/-!
# What the outputs of a linear system determine

`x (k+1) = A x k`, `y k = C (x k)`, without noise.

* `outputs A C n x`: the first `n` outputs from the state `x`.
* `outputs_determine_iff`: they determine a linear quantity `g x` iff `g` vanishes on every
  state whose first `n` outputs are zero; `state_determined_iff` for the state itself.
* `unobservable_stable`: after `finrank` many outputs further ones add nothing.
* `unobservable_eigenvector`: an eigenvector of `A` in the kernel of `C` can never be seen.

Known inputs and known biases shift the outputs by known amounts and change none of this.
-/

open Module

namespace StateEstimation

variable {𝕜 V W U : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  [AddCommGroup U] [Module 𝕜 U]

/-- The first `n` outputs. -/
def outputs (A : V →ₗ[𝕜] V) (C : V →ₗ[𝕜] W) (n : ℕ) : V →ₗ[𝕜] (Fin n → W) :=
  LinearMap.pi fun k => C ∘ₗ A ^ (k : ℕ)

/-- The states that the first `n` outputs do not distinguish from `0`. -/
def unobservable (A : V →ₗ[𝕜] V) (C : V →ₗ[𝕜] W) (n : ℕ) : Submodule 𝕜 V :=
  LinearMap.ker (outputs A C n)

theorem mem_unobservable {A : V →ₗ[𝕜] V} {C : V →ₗ[𝕜] W} {n : ℕ} {x : V} :
    x ∈ unobservable A C n ↔ ∀ k < n, C ((A ^ k) x) = 0 := by
  simp only [unobservable, LinearMap.mem_ker, funext_iff, outputs, LinearMap.pi_apply,
    LinearMap.comp_apply, Pi.zero_apply]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

/-- **A linear quantity is determined by a linear observation** iff it vanishes on the kernel. -/
theorem linear_determines_iff (h : V →ₗ[𝕜] W) (g : V →ₗ[𝕜] U) :
    Determines h g ↔ LinearMap.ker h ≤ LinearMap.ker g := by
  constructor
  · intro H x hx
    have := H x 0 (by rw [LinearMap.mem_ker.mp hx, map_zero])
    rwa [map_zero] at this
  · intro H x x' hxx
    have : x - x' ∈ LinearMap.ker g := H (by rw [LinearMap.mem_ker, map_sub, hxx, sub_self])
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this

theorem outputs_determine_iff (A : V →ₗ[𝕜] V) (C : V →ₗ[𝕜] W) (n : ℕ) (g : V →ₗ[𝕜] U) :
    Determines (outputs A C n) g ↔ ∀ x ∈ unobservable A C n, g x = 0 :=
  linear_determines_iff _ _

theorem state_determined_iff (A : V →ₗ[𝕜] V) (C : V →ₗ[𝕜] W) (n : ℕ) :
    Function.Injective (outputs A C n) ↔ unobservable A C n = ⊥ :=
  LinearMap.ker_eq_bot.symm

theorem unobservable_antitone (A : V →ₗ[𝕜] V) (C : V →ₗ[𝕜] W) : Antitone (unobservable A C) :=
  fun _ _ h _ hx => mem_unobservable.mpr fun k hk =>
    mem_unobservable.mp hx k (hk.trans_le h)

/-- **Observing longer than the dimension of the state adds nothing** (Cayley–Hamilton). -/
theorem unobservable_stable [FiniteDimensional 𝕜 V] (A : V →ₗ[𝕜] V) (C : V →ₗ[𝕜] W) {n : ℕ}
    (hn : finrank 𝕜 V ≤ n) : unobservable A C n = unobservable A C (finrank 𝕜 V) := by
  refine le_antisymm (unobservable_antitone A C hn) fun x hx => mem_unobservable.mpr fun k _ => ?_
  rw [mem_unobservable] at hx
  rw [LinearMap.pow_eq_aeval_mod_charpoly A k, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hV : finrank 𝕜 V = 0
  · have := finrank_zero_iff.mp hV
    rw [Subsingleton.elim x 0]; simp
  rw [LinearMap.smul_apply, map_smul, hx i ?_, smul_zero]
  have h1 := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) A.charpoly_monic
    (fun h => hV (by rw [← A.charpoly_natDegree, h, Polynomial.natDegree_one]))
  rw [A.charpoly_natDegree] at h1
  exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt h1

/-- An eigenvector that the output does not see stays invisible for ever. -/
theorem unobservable_eigenvector {A : V →ₗ[𝕜] V} {C : V →ₗ[𝕜] W} {x : V} {c : 𝕜}
    (hA : A x = c • x) (hC : C x = 0) (n : ℕ) : x ∈ unobservable A C n := by
  refine mem_unobservable.mpr fun k hk => ?_
  clear hk
  have : (A ^ k) x = c ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hA, smul_smul, pow_succ]
  rw [this, map_smul, hC, smul_zero]

end StateEstimation
