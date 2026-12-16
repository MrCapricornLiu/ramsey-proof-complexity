module
public import Ramsey.RobustNumbers

@[expose] public section

/-! # Counting both exceptional cases and vertex permutations

The prefix budget accommodates two batches of tests. The failure bound
from one batch covers all the permutations and the additional exceptions.
-/

noncomputable section
namespace Ramsey.Parity

/-- Number of choices for each test index in one batch. -/
def batches (m : ℕ) : ℕ := 2 ^ (2 * m / 3)

/-- Bound for the number of exceptional cases in the union bound. -/
def exBound (m : ℕ) : ℕ :=
  2 ^ (3 * m) * 2 ^ (3 * m) * ((2 ^ rb m) ^ (3 * m)) ^ 2

/-- Both batches fit within the available prefix space. -/
theorem full_capacity {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    (3 * m) * ((3 * m) * (2 * batches m)) ≤ 2 ^ (m - rb m) := by
  have h : 2 * batches m ≤ copies m := by
    unfold batches copies
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans (robust_params hm).2.2.1

private def exExponent (m : ℕ) : ℕ :=
  3 * m + 3 * m + rb m * (3 * m) * 2

private theorem exBound_eq (m : ℕ) : exBound m = 2 ^ exExponent m := by
  simp only [exBound, exExponent, ← pow_mul, ← pow_add]

/-- The three terms cover the permutations, the exceptional cases plus one,
and the final error exponent. -/
private theorem batches_sq_lower {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    m * 2 ^ m + (exExponent m + 1) + m ≤ batches m * batches m := by
  have h : ∀ n : ℕ, 8 ≤ n → 14 * n + 15 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have hs : m + 8 + 6 * rb m ≤ 2 ^ rb m := by
    unfold rb
    exact le_trans (by omega) (h _ (by omega))
  calc
    _ = m * 2 ^ m + (7 + 6 * rb m) * m + 1 := by unfold exExponent; ring
    _ ≤ m * 2 ^ m + (7 + 6 * rb m) * 2 ^ m + 2 ^ m := by
      have hm' : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      have hone : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      gcongr
    _ = (m + 8 + 6 * rb m) * 2 ^ m := by ring
    _ ≤ 2 ^ rb m * 2 ^ m := Nat.mul_le_mul_right _ hs
    _ ≤ batches m * batches m := by
      unfold batches
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold rb; omega)

/-- The factorial and the exceptional-case count together leave error at most `2⁻ᵐ`. -/
theorem full_union {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    ((2 ^ m : ℕ).factorial : ℝ) *
      ((1 + (exBound m : ℝ)) * (1 / 2 : ℝ) ^ (batches m * batches m)) ≤
        (1 / 2 : ℝ) ^ m := by
  have hf : ((2 ^ m : ℕ).factorial : ℝ) ≤ (2 : ℝ) ^ (m * 2 ^ m) := by
    rw [pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2 ^ m)
  have he : 1 + (exBound m : ℝ) ≤ (2 : ℝ) ^ (exExponent m + 1) := by
    rw [exBound_eq]
    push_cast
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := exExponent m)]
  rw [← mul_assoc]
  calc
    _ ≤ ((2 : ℝ) ^ (m * 2 ^ m) * 2 ^ (exExponent m + 1)) *
        (1 / 2 : ℝ) ^ (m * 2 ^ m + (exExponent m + 1) + m) := by
      exact mul_le_mul (mul_le_mul hf he (by positivity) (by positivity))
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (batches_sq_lower hm))
        (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
      rw [← pow_add, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]

end Ramsey.Parity
