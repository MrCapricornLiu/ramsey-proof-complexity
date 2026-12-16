module
public import Ramsey.AllFields

@[expose] public section

/-! # Numerical bounds for edits, permutations and exceptional cases

Each edit is counted as a choice of an ordered pair of vertices.
The number of test pairs exceeds the base-two logarithm of the resulting
count, with at least `m` units left in the exponent.
-/

noncomputable section
namespace Ramsey.Parity

/-- Maximum number of edits admitted in the counting bound. -/
def editLimit (m b : ℕ) : ℕ := 2 ^ (2 * m - 8 * b)

/-- Number of choices per test index in one batch. -/
def editB (m b : ℕ) : ℕ := 2 ^ (m - 2 * b)

private theorem twice_quartic_le {b : ℕ} (hb : 512 ≤ b) : 2 * b ^ 4 ≤ 2 ^ b := by
  have h : 64 ≤ b := by omega
  clear hb
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ b h ih =>
    have hs : (8 * (b + 1)) ^ 4 ≤ (9 * b) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    simp only [mul_pow] at hs
    rw [pow_succ 2 b]
    omega

/-- The two test batches fit within the available prefix space. -/
theorem edit_capacity {m b : ℕ} (hb : 512 ≤ b) (hm : 8 * b ≤ m) (hk : 3 * m ≤ b ^ 2) :
    (3 * m) * ((3 * m) * (2 * editB m b)) ≤ 2 ^ (m - b) := by
  have hs : 2 * (3 * m) ^ 2 ≤ 2 ^ b := by
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)).trans ?_
    rw [← pow_mul]
    exact twice_quartic_le hb
  calc
    _ = 2 * (3 * m) ^ 2 * editB m b := by ring
    _ ≤ 2 ^ b * editB m b := Nat.mul_le_mul_right _ hs
    _ = 2 ^ (m - b) := by
      unfold editB
      rw [← pow_add, show b + (m - 2 * b) = m - b by omega]

private def editCost (m b : ℕ) : ℕ :=
  m * 2 ^ m + (m + m) * editLimit m b + (3 * m + 3 * m + b * (3 * m) * 2 + 1)

private theorem edit_count_bound (m b : ℕ) :
    ((2 ^ m : ℕ).factorial * ((2 ^ m) * (2 ^ m)) ^ editLimit m b) *
      (1 + exCount m b) ≤ 2 ^ editCost m b := by
  have he : 1 + exCount m b ≤ 2 ^ (3 * m + 3 * m + b * (3 * m) * 2 + 1) := by
    have h : exCount m b = 2 ^ (3 * m + 3 * m + b * (3 * m) * 2) := by
      simp only [exCount, ← pow_mul, ← pow_add]
    rw [h, pow_succ]
    have hp : 1 ≤ 2 ^ (3 * m + 3 * m + b * (3 * m) * 2) := Nat.one_le_two_pow
    omega
  unfold editCost
  rw [pow_add, pow_add, pow_mul 2 m, pow_mul 2 (m + m), pow_add 2 m m]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)) he

private theorem edit_pairs_lower {m b : ℕ} (hb : 512 ≤ b) (hm : 8 * b ≤ m) (hk : 3 * m ≤ b ^ 2) :
    editCost m b + m ≤ editB m b * editB m b := by
  have hlim : 2 ^ m ≤ editLimit m b := Nat.pow_le_pow_right (by decide) (by omega)
  have hm' : m ≤ editLimit m b := Nat.lt_two_pow_self.le.trans hlim
  have hone : 1 ≤ editLimit m b := Nat.one_le_two_pow
  have hs : 3 * m + 8 + 6 * b ≤ 2 ^ (4 * b) := by
    have hsq : 8 + 6 * b ≤ b ^ 2 := by nlinarith
    have hpow : b ^ 2 ≤ b ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact le_trans (by omega) ((twice_quartic_le hb).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  calc
    _ = m * 2 ^ m + (m + m) * editLimit m b + (7 + 6 * b) * m + 1 := by
      unfold editCost
      ring
    _ ≤ m * editLimit m b + (m + m) * editLimit m b +
        (7 + 6 * b) * editLimit m b + editLimit m b := by gcongr
    _ = (3 * m + 8 + 6 * b) * editLimit m b := by ring
    _ ≤ 2 ^ (4 * b) * editLimit m b := Nat.mul_le_mul_right _ hs
    _ = editB m b * editB m b := by
      unfold editLimit editB
      rw [← pow_add, ← pow_add]
      congr 1
      omega

/-- After counting permutations, edits and exceptional cases, the error
bound is at most `2⁻ᵐ`. -/
theorem edit_union {m b : ℕ} (hb : 512 ≤ b) (hm : 8 * b ≤ m) (hk : 3 * m ≤ b ^ 2) :
    (((2 ^ m : ℕ).factorial * ((2 ^ m) * (2 ^ m)) ^ editLimit m b : ℕ) : ℝ) *
      ((1 + (exCount m b : ℝ)) * (1 / 2 : ℝ) ^ (editB m b * editB m b)) ≤
        (1 / 2 : ℝ) ^ m := by
  have hc : (((2 ^ m : ℕ).factorial * ((2 ^ m) * (2 ^ m)) ^ editLimit m b : ℕ) : ℝ) *
      (1 + (exCount m b : ℝ)) ≤ (2 : ℝ) ^ editCost m b := by
    exact_mod_cast edit_count_bound m b
  rw [← mul_assoc]
  calc
    _ ≤ (2 : ℝ) ^ editCost m b * (1 / 2 : ℝ) ^ (editCost m b + m) := by
      exact mul_le_mul hc (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (edit_pairs_lower hb hm hk)) (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
      rw [pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_pow, one_mul]

end Ramsey.Parity
