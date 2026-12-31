import LeanStateEstimation.Kalman.Once

/-!
# Resetting after a run of observations that agree

A filter that has refused `n` observations in a row which agree with each other gives up its estimate
and takes theirs. `A i` is the event that the `i`-th of them is wrong.

* `reset_right_of_one`: if they agree within `δ` and **one of them** is right, the new estimate is
  right within `e + δ`; so a wrong reset needs all of them to be wrong (`wrong_reset_subset`).
* `streak_independent`: independent errors make that as rare as the product.
* `streak_repeated`: **repeated observations add nothing**: only the different ones count.
* `streak_common`: **with a common cause of the probability `c` no length brings the risk below
  `c`**; `streak_le`: above that, `c + q ^ n` is a bound.
* `exists_length_iff`: so a length that is long enough for the risk `ε > c` exists, and none for
  `ε < c`.
* `streak_persistent_ge`, `streak_persistent_le`: if a wrong one is followed by a wrong one with the
  probability `ρ`, the risk falls like `ρ ^ n` and not like `p ^ n`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace StateEstimation.Kalman

/-- **One right observation is enough.** -/
theorem reset_right_of_one {κ : Type*} {z : κ → ℝ} {x e δ : ℝ} (h : ∀ i j, |z i - z j| ≤ δ)
    {j : κ} (hj : |z j - x| ≤ e) (i : κ) : |z i - x| ≤ e + δ := by
  have := abs_add_le (z i - z j) (z j - x)
  rw [sub_add_sub_cancel] at this
  linarith [h i j]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- **A wrong reset needs every one of the observations to be wrong.** -/
theorem wrong_reset_subset {κ : Type*} (z : κ → Ω → ℝ) (x : Ω → ℝ) (e δ : ℝ) (i : κ) :
    {ω | (∀ i j, |z i ω - z j ω| ≤ δ) ∧ e + δ < |z i ω - x ω|} ⊆
      ⋂ j, {ω | e < |z j ω - x ω|} := by
  rintro ω ⟨h1, h2⟩
  refine Set.mem_iInter.mpr fun j => ?_
  by_contra h
  exact absurd (reset_right_of_one h1 (not_lt.mp h) i) (not_le.mpr h2)

/-- Independent errors. -/
theorem streak_independent {n : ℕ} {A : Fin n → Set Ω} (h : iIndepSet A μ) :
    μ (⋂ i, A i) = ∏ i, μ (A i) := by
  have := h.meas_biInter Finset.univ
  simpa using this

/-- **Repetitions do not count.** The `i`-th observation is the original `f i`; the risk of `n` that
agree is that of the different ones among them. -/
theorem streak_repeated {κ : Type*} [DecidableEq κ] {n : ℕ} {A : κ → Set Ω} (h : iIndepSet A μ)
    (f : Fin n → κ) : μ (⋂ i, A (f i)) = ∏ k ∈ Finset.univ.image f, μ (A k) := by
  rw [← h.meas_biInter]
  congr 1
  ext ω
  simp

/-- **A common cause** `C` that makes all of them wrong. -/
theorem streak_common {κ : Type*} {A : κ → Set Ω} {C : Set Ω} (h : ∀ i, C ⊆ A i) :
    μ C ≤ μ (⋂ i, A i) :=
  measure_mono (Set.subset_iInter h)

/-- Wrong through the common cause or through causes `B i` of their own, which are independent. -/
theorem streak_le {n : ℕ} {A B : Fin n → Set Ω} {C : Set Ω} {q : ℝ≥0∞} (hB : iIndepSet B μ)
    (hq : ∀ i, μ (B i) ≤ q) (h : ∀ i, A i ⊆ C ∪ B i) : μ (⋂ i, A i) ≤ μ C + q ^ n := by
  have h1 : ⋂ i, A i ⊆ C ∪ ⋂ i, B i := fun ω hω => by
    by_cases hC : ω ∈ C
    · exact Or.inl hC
    · exact Or.inr (Set.mem_iInter.mpr fun i =>
        (h i (Set.mem_iInter.mp hω i)).resolve_left hC)
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  rw [streak_independent hB]
  exact (Finset.prod_le_prod fun i _ => hq i).trans (by simp)

/-- **Which risks can be reached by waiting longer.** `C` is the common cause, and each observation is
wrong exactly through it or through its own cause. Above `μ C` some length is enough, and every
longer one; below it none is. -/
theorem exists_length_iff {B : ℕ → Set Ω} {C : Set Ω} {q : ℝ≥0∞} (hB : iIndepSet B μ)
    (hq : ∀ i, μ (B i) ≤ q) (hq1 : q < 1) (ε : ℝ≥0∞) :
    (μ C < ε → ∃ N, ∀ n ≥ N, μ (⋂ i : Fin n, C ∪ B i) ≤ ε) ∧
      (ε < μ C → ∀ n, ε < μ (⋂ i : Fin n, C ∪ B i)) := by
  constructor
  · intro h
    have h1 := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1).const_add (μ C)
    rw [add_zero] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually_lt_const h)
    refine ⟨N, fun n hn => ?_⟩
    have hi : iIndepSet (fun i : Fin n => B i) μ := hB.precomp Fin.val_injective
    exact (streak_le hi (fun i => hq i) fun i => subset_rfl).trans (hN n hn).le
  · exact fun h n => h.trans_le (streak_common fun i => Set.subset_union_left)

/-- **Errors that last**: whenever the first `k` are wrong the next one is, with the probability `ρ` at
least. -/
theorem streak_persistent_ge {A : ℕ → Set Ω} {ρ : ℝ≥0∞}
    (h : ∀ k ≥ 1, ρ * μ (⋂ i < k, A i) ≤ μ (⋂ i < k + 1, A i)) (n : ℕ) :
    ρ ^ n * μ (A 0) ≤ μ (⋂ i < n + 1, A i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ρ ^ (n + 1) * μ (A 0) = ρ * (ρ ^ n * μ (A 0)) := by rw [pow_succ']; ring
      _ ≤ ρ * μ (⋂ i < n + 1, A i) := by gcongr
      _ ≤ _ := h (n + 1) (by omega)

theorem streak_persistent_le {A : ℕ → Set Ω} {ρ : ℝ≥0∞}
    (h : ∀ k ≥ 1, μ (⋂ i < k + 1, A i) ≤ ρ * μ (⋂ i < k, A i)) (n : ℕ) :
    μ (⋂ i < n + 1, A i) ≤ ρ ^ n * μ (A 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc μ (⋂ i < n + 1 + 1, A i) ≤ ρ * μ (⋂ i < n + 1, A i) := h (n + 1) (by omega)
      _ ≤ ρ * (ρ ^ n * μ (A 0)) := by gcongr
      _ = _ := by rw [pow_succ']; ring

end StateEstimation.Kalman
