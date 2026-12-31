import LeanStateEstimation.Kalman.Reuse

/-!
# Every observation once

An update that uses an observation again is too sure (`overconfidence_unbounded`). Here the filter
remembers which observations it has used, by a name for each: a number, or the time of the picture.

* `claimStep_lt`: the update itself is never idempotent, so **something has to be remembered**.
* `useOnce_idempotent`: with the names remembered, the same observation again changes nothing.
* `foldl_useOnce`: **any sequence with repetitions gives what the sequence without them gives.**
* `foldl_useOnce_eq_of_mem_iff`: if updates commute, only the set of observations counts, neither order nor
  repetitions.
* `newest_sorted`, `newest_refused_iff`: remembering only the latest time is enough against
  repetitions, but **also refuses every observation that comes late**.
* `once_honest`: after one use the claimed variance is the actual one; `twice_not_honest`: after two
  uses it never is.
-/

namespace StateEstimation.Kalman

/-- **An update always makes surer**: applied again it is not without effect. -/
theorem claimStep_lt {T P : ℝ} (hT : 0 < T) (hP : 0 < P) : claimStep T P < P := by
  rw [claimStep, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hP hP]

section Names

variable {σ ν : Type*} [DecidableEq ν] (u : ν → σ → σ)

/-- Use the observation `i` unless its name is among those used. -/
def useOnce (s : Finset ν × σ) (i : ν) : Finset ν × σ :=
  if i ∈ s.1 then s else (insert i s.1, u i s.2)

/-- **The same observation again changes nothing.** -/
theorem useOnce_idempotent (s : Finset ν × σ) (i : ν) :
    useOnce u (useOnce u s i) i = useOnce u s i := by
  by_cases h : i ∈ s.1 <;> simp [useOnce, h]

/-- Nor does one that was used at any time before. -/
theorem useOnce_of_mem {s : Finset ν × σ} {i : ν} (h : i ∈ s.1) : useOnce u s i = s := by
  simp [useOnce, h]

/-- The first occurrence of every name that is not in `m`. -/
def firsts (m : Finset ν) : List ν → List ν
  | [] => []
  | i :: l => if i ∈ m then firsts m l else i :: firsts (insert i m) l

theorem mem_firsts {m : Finset ν} {l : List ν} {i : ν} : i ∈ firsts m l ↔ i ∈ l ∧ i ∉ m := by
  induction l generalizing m with
  | nil => simp [firsts]
  | cons j l ih =>
    by_cases h : j ∈ m
    · rw [firsts, ite_eq_left h, ih, List.mem_cons]
      constructor
      · exact fun h' => ⟨Or.inr h'.1, h'.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h h2
        · exact ⟨h1, h2⟩
    · rw [firsts, ite_eq_right h, List.mem_cons, ih, List.mem_cons, Finset.mem_insert]
      by_cases e : i = j
      · subst e; simp [h]
      · simp [e]

theorem nodup_firsts (m : Finset ν) (l : List ν) : (firsts m l).Nodup := by
  induction l generalizing m with
  | nil => simp [firsts]
  | cons j l ih =>
    by_cases h : j ∈ m
    · rw [firsts, ite_eq_left h]; exact ih m
    · rw [firsts, ite_eq_right h, List.nodup_cons]
      exact ⟨fun h' => (mem_firsts.mp h').2 (Finset.mem_insert_self j m), ih _⟩

/-- **Repetitions have no effect**: the state is that of the plain filter with every observation once,
at its first arrival. -/
theorem foldl_useOnce (l : List ν) (m : Finset ν) (x : σ) :
    (l.foldl (useOnce u) (m, x)).2 = (firsts m l).foldl (fun x i => u i x) x := by
  induction l generalizing m x with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ m
    · rw [List.foldl_cons, useOnce_of_mem u h, ih, firsts, ite_eq_left h]
    · rw [List.foldl_cons, useOnce, ite_eq_right h, ih, firsts, ite_eq_right h, List.foldl_cons]

/-- **Neither order nor repetitions count** where updates commute, as those of a state that does not
move do: two sequences of the same observations give the same. -/
theorem foldl_useOnce_eq_of_mem_iff (hu : ∀ i j x, u i (u j x) = u j (u i x)) {l l' : List ν}
    (h : ∀ i, i ∈ l ↔ i ∈ l') (x : σ) :
    (l.foldl (useOnce u) (∅, x)).2 = (l'.foldl (useOnce u) (∅, x)).2 := by
  rw [foldl_useOnce, foldl_useOnce]
  have hp : (firsts ∅ l).Perm (firsts ∅ l') :=
    (List.perm_ext_iff_of_nodup (nodup_firsts _ _) (nodup_firsts _ _)).mpr fun i => by
      simp [mem_firsts, h i]
  exact hp.foldl_eq' (fun i _ j _ z => hu j i z) x

end Names

/-! ## Remembering only the latest time -/

/-- The observations that are used if only those later than the last one used are. -/
noncomputable def newest (t : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: l => if t < a then a :: newest a l else newest t l

/-- The times used increase strictly, so none is used twice. -/
theorem newest_sorted (t : ℝ) (l : List ℝ) :
    (newest t l).Pairwise (· < ·) ∧ ∀ a ∈ newest t l, t < a := by
  induction l generalizing t with
  | nil => simp [newest]
  | cons a l ih =>
    by_cases h : t < a
    · rw [newest, ite_eq_left h, List.pairwise_cons]
      refine ⟨⟨(ih a).2, (ih a).1⟩, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h
      · exact h.trans ((ih a).2 b hb)
    · rw [newest, ite_eq_right h]; exact ih t

/-- **What it costs**: an observation is refused exactly if it is not later than the last one used,
be it a repetition or new and late. -/
theorem newest_refused_iff (t a : ℝ) : newest t [a] = [] ↔ a ≤ t := by
  by_cases h : t < a
  · simp [newest, h]
  · simp [newest, h, not_lt.mp h]

/-! ## Claimed and actual variance -/

/-- **Used once the filter is right about itself**, whatever part of the error is common. -/
theorem once_honest {P s r : ℝ} (hP : 0 < P) (hT : 0 < s + r) :
    claimedVar P (s + r) 1 = actualVar P s r 1 := by
  have h : s + r + P ≠ 0 := by positivity
  rw [claimedVar, actualVar]; push_cast; rw [one_mul]; field_simp

/-- **Used twice it never is**: the actual variance is larger by `2 P² s / (T + 2 P)²`. -/
theorem twice_not_honest {P s r : ℝ} (hP : 0 < P) (hs : 0 < s) (hr : 0 ≤ r) :
    actualVar P s r 2 - claimedVar P (s + r) 2 = 2 * P ^ 2 * s / (s + r + 2 * P) ^ 2 ∧
      claimedVar P (s + r) 2 < actualVar P s r 2 := by
  have h : s + r + 2 * P ≠ 0 := by positivity
  have e : actualVar P s r 2 - claimedVar P (s + r) 2 = 2 * P ^ 2 * s / (s + r + 2 * P) ^ 2 := by
    rw [claimedVar, actualVar]; push_cast; field_simp; ring
  refine ⟨e, ?_⟩
  have : 0 < 2 * P ^ 2 * s / (s + r + 2 * P) ^ 2 := by positivity
  linarith

end StateEstimation.Kalman
