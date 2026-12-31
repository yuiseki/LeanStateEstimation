import LeanStateEstimation.Kalman.Reuse

/-!
# From real numbers to rounded ones

Theorems about filters are about real numbers; programs round. A rounded operation gives
`x (1 + d)` with `|d| ≤ u`, as long as nothing overflows or becomes subnormal: that is the assumption
to check for a program.

* `rounded_recursion`: **a recursion that shrinks errors by `L < 1` keeps the error from rounding
  at `η / (1 - L)` for ever**; `rounded_recursion_drift`: one that does not shrink them lets it grow without bound.
* `guard_sound`, `guard_sharp`: **a comparison that was proved for real numbers holds if the program
  leaves a margin of the error**, and no smaller margin will do.
* `rounded_claim_pos`, `rounded_claim_error`: `P T / (P + T)` stays positive when rounded, with a
  relative error of about `3 u`.
* `rounded_short_form_negative`: **`(1 - K) P` does not**: one rounding of `K` can make the variance
  negative.
-/

namespace StateEstimation

/-- `y` is `x` rounded, with the relative error `u` at most. -/
def Rounds (u x y : ℝ) : Prop := ∃ d, |d| ≤ u ∧ y = x * (1 + d)

theorem Rounds.pos {u x y : ℝ} (h : Rounds u x y) (hu : u < 1) (hx : 0 < x) : 0 < y := by
  obtain ⟨d, h1, rfl⟩ := h
  exact mul_pos hx (by linarith [(abs_le.mp h1).1])

theorem Rounds.abs_sub_le {u x y : ℝ} (h : Rounds u x y) : |y - x| ≤ u * |x| := by
  obtain ⟨d, h1, rfl⟩ := h
  rw [show x * (1 + d) - x = d * x by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg x)

/-- **Errors of rounding in a recursion** `x (k + 1) = f k (x k)` whose steps bring points closer by the
factor `L`. `y` is what the program computes, off by at most `η` in each step. -/
theorem rounded_recursion {f : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {L η : ℝ} (hL : 0 ≤ L) (hL1 : L < 1)
    (hf : ∀ k a b, |f k a - f k b| ≤ L * |a - b|) (hx : ∀ k, x (k + 1) = f k (x k))
    (hy : ∀ k, |y (k + 1) - f k (y k)| ≤ η) (n : ℕ) :
    |y n - x n| ≤ L ^ n * |y 0 - x 0| + η / (1 - L) := by
  have h1 : 0 < 1 - L := by linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hy 0)
  induction n with
  | zero => simpa using div_nonneg hη h1.le
  | succ n ih =>
    have h2 := abs_add_le (y (n + 1) - f n (y n)) (f n (y n) - f n (x n))
    rw [sub_add_sub_cancel, ← hx] at h2
    have h3 : L * (η / (1 - L)) + η = η / (1 - L) := by field_simp; ring
    calc |y (n + 1) - x (n + 1)| ≤ η + L * (L ^ n * |y 0 - x 0| + η / (1 - L)) := by
          have := mul_le_mul_of_nonneg_left ih hL
          have h4 := hf n (y n) (x n)
          rw [← hx] at h4
          linarith [hy n]
      _ = L ^ (n + 1) * |y 0 - x 0| + η / (1 - L) := by rw [pow_succ]; linarith

/-- A sum, `L = 1`, can be off by `n η` after `n` steps. -/
theorem rounded_recursion_drift (η : ℝ) (hη : 0 ≤ η) : ∃ x y : ℕ → ℝ, x 0 = y 0 ∧
    (∀ k, x (k + 1) = x k) ∧ (∀ k, |y (k + 1) - y k| ≤ η) ∧ ∀ n : ℕ, |y n - x n| = n * η := by
  refine ⟨fun _ => 0, fun n => n * η, by simp, fun _ => rfl, fun k => ?_, fun n => ?_⟩
  · push_cast; rw [show ((k : ℝ) + 1) * η - k * η = η by ring, abs_of_nonneg hη]
  · rw [sub_zero, abs_of_nonneg (by positivity)]

/-- **A guard with a margin** for the error of the computed value. -/
theorem guard_sound {g g' c η : ℝ} (h : |g' - g| ≤ η) (hg : g' ≤ c - η) : g ≤ c := by
  linarith [(abs_le.mp h).1]

/-- With any smaller margin the guard can let a value above `c` pass. -/
theorem guard_sharp {c η m : ℝ} (hη : 0 ≤ η) (hm : m < η) :
    ∃ g g', |g' - g| ≤ η ∧ g' ≤ c - m ∧ c < g :=
  ⟨c - m + η, c - m, by rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg hη], le_rfl,
    by linarith⟩

namespace Kalman

variable {u P T a b c : ℝ}

/-- **`P T / (P + T)` with three rounded operations stays positive.** -/
theorem rounded_claim_pos (hu : u < 1) (hP : 0 < P) (hT : 0 < T) (ha : Rounds u (P * T) a)
    (hb : Rounds u (P + T) b) (hc : Rounds u (a / b) c) : 0 < c :=
  hc.pos hu (div_pos (ha.pos hu (by positivity)) (hb.pos hu (by positivity)))

/-- And its relative error is at most `(1 + u)² / (1 - u) - 1`, about `3 u`. -/
theorem rounded_claim_error (hu : u < 1) (hP : 0 < P) (hT : 0 < T) (ha : Rounds u (P * T) a)
    (hb : Rounds u (P + T) b) (hc : Rounds u (a / b) c) :
    claimStep T P * ((1 - u) ^ 2 / (1 + u)) ≤ c ∧ c ≤ claimStep T P * ((1 + u) ^ 2 / (1 - u)) := by
  obtain ⟨d₁, h₁, rfl⟩ := ha
  obtain ⟨d₂, h₂, rfl⟩ := hb
  obtain ⟨d₃, h₃, rfl⟩ := hc
  obtain ⟨l₁, r₁⟩ := abs_le.mp h₁
  obtain ⟨l₂, r₂⟩ := abs_le.mp h₂
  obtain ⟨l₃, r₃⟩ := abs_le.mp h₃
  have hu0 : 0 ≤ u := (abs_nonneg _).trans h₁
  have p₂ : 0 < 1 + d₂ := by linarith
  have e : P * T * (1 + d₁) / ((P + T) * (1 + d₂)) * (1 + d₃) =
      claimStep T P * ((1 + d₁) * (1 + d₃) / (1 + d₂)) := by
    rw [claimStep]; field_simp
  have h0 : 0 ≤ claimStep T P := by rw [claimStep]; positivity
  rw [e]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ h0
  · exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
      p₂ (by linarith)
  · exact div_le_div₀ (by positivity)
      (by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
      (by linarith) (by linarith)

/-- **The short form `(1 - K) P` can become negative** from a single rounding of the gain
`K = P / (P + T)`, however small `u` is: for an observation that is much more exact than the
estimate. -/
theorem rounded_short_form_negative (hu : 0 < u) :
    ∃ P T k : ℝ, 0 < P ∧ 0 < T ∧ Rounds u (P / (P + T)) k ∧ (1 - k) * P < 0 := by
  refine ⟨1, u / 2, 1 / (1 + u / 2) * (1 + u), one_pos, by positivity, ⟨u, by rw [abs_of_pos hu], rfl⟩,
    ?_⟩
  have : 1 < 1 / (1 + u / 2) * (1 + u) := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
  linarith

end Kalman

end StateEstimation
