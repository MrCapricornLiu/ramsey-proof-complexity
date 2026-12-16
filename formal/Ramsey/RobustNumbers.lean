module
public import Ramsey.MainBound

@[expose] public section

/-! # Numerical bounds for simultaneous control of all vertex permutations

The smaller suffix leaves room for many tests on disjoint sets of graph bits.
We bound the total error after summing over all `(2 ^ m)!` permutations.
-/

noncomputable section
namespace Ramsey.Parity

/-- Number of suffix bits per vertex. -/
def rb (m : ℕ) : ℕ := m / 8

/-- Number of choices for each of the two indices of a test. -/
def copies (m : ℕ) : ℕ := 2 ^ (3 * m / 4)

/-- Degree parameter for the affine simulation. -/
def rt (m : ℕ) : ℕ := m ^ 2 / 2 ^ 18

/-- Weight in the dimension estimate. -/
def rz : ℝ := 1 / 2 ^ 24

private theorem positions_sq_le {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    (3 * m) ^ 2 ≤ 2 ^ rb m := by
  have h : ∀ n : ℕ, 32 ≤ n → (48 * n) ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hs : (4 * (n + 1)) ^ 2 ≤ (5 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      simp only [mul_pow] at ih hs ⊢
      rw [pow_succ 2 n]
      omega
  unfold rb
  exact (Nat.pow_le_pow_left (show 3 * m ≤ 48 * (m / 8) by omega) 2).trans (h _ (by omega))

private theorem rt_rounding {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    (m : ℝ) ^ 2 ≤ 2 ^ 19 * (rt m : ℝ) := by
  have h : 2 ^ 19 ≤ m ^ 2 := by nlinarith
  have ht : m ^ 2 ≤ 2 ^ 19 * rt m := by unfold rt; omega
  exact_mod_cast ht

/-- The prefix capacity, degree and dimension inequalities hold simultaneously. -/
theorem robust_params {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    512 ≤ rb m ∧ 3 * m ≤ (rb m) ^ 2 ∧
    (3 * m) * ((3 * m) * copies m) ≤ 2 ^ (m - rb m) ∧
    2 * m + 1 ≤ rt m ∧ 3 * rt m + 2 < threshold (rb m) ∧
    8 * rz * (Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ rt m := by
  have hb : 512 ≤ rb m := by unfold rb; omega
  have hmrb : m ≤ 16 * rb m := by unfold rb; omega
  refine ⟨hb, by nlinarith, ?_, ?_, ?_, ?_⟩
  · calc
      _ = (3 * m) ^ 2 * 2 ^ (3 * m / 4) := by rw [sq, ← mul_assoc, copies]
      _ ≤ 2 ^ rb m * 2 ^ (3 * m / 4) := Nat.mul_le_mul_right _ (positions_sq_le hm)
      _ ≤ 2 ^ (m - rb m) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold rb; omega)
  · unfold rt
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 18)).mpr
    nlinarith
  · have hx : m ≤ 128 * (rb m / 8) := by unfold rb; omega
    have hy : m ≤ 256 * (rb m / 32 + 1) := by unfold rb; omega
    have hbound : m ^ 2 ≤ 32768 * threshold (rb m) := by
      unfold threshold
      nlinarith only [Nat.mul_le_mul hx hy]
    have hlarge : 2 ^ 18 ≤ m ^ 2 := by nlinarith
    unfold rt
    omega
  · have he : Fintype.card (Var (Positions m) (Fin m)) = 3 * m * m + 1 := by
      simp [Var, Positions]
    rw [he]
    push_cast
    unfold rz
    have hm' : (2 : ℝ) ^ 23 ≤ m := by exact_mod_cast hm
    nlinarith [rt_rounding hm]

/-- Absorb the factor of two in the simulated size bound. -/
theorem robust_size {m n : ℕ} (hm : 2 ^ 23 ≤ m)
    (h : Real.exp (rz * rt m / 2) ≤ 2 * (n : ℝ)) :
    Real.exp ((m : ℝ) ^ 2 / 2 ^ 45) ≤ n := by
  have hm' : (2 : ℝ) ^ 23 ≤ m := by exact_mod_cast hm
  have h₁ : 2 ≤ Real.exp ((m : ℝ) ^ 2 / 2 ^ 45) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  have h₂ : (m : ℝ) ^ 2 / 2 ^ 44 ≤ rz * rt m / 2 := by
    unfold rz
    linarith [rt_rounding hm]
  have h₃ := (Real.exp_le_exp.mpr h₂).trans h
  rw [show (m : ℝ) ^ 2 / 2 ^ 44 =
    (m : ℝ) ^ 2 / 2 ^ 45 + (m : ℝ) ^ 2 / 2 ^ 45 by ring, Real.exp_add] at h₃
  nlinarith

private theorem copies_sq_lower {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    m * 2 ^ m + m ≤ copies m * copies m := by
  have h : 2 * m ≤ 2 ^ rb m := (show 2 * m ≤ (3 * m) ^ 2 by nlinarith).trans
    (positions_sq_le hm)
  calc
    _ ≤ m * 2 ^ m + m * 2 ^ m := by
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = 2 * m * 2 ^ m := by ring
    _ ≤ 2 ^ rb m * 2 ^ m := Nat.mul_le_mul_right _ h
    _ ≤ copies m * copies m := by
      unfold copies
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold rb; omega)

/-- The union bound over all permutations leaves failure probability at most `2⁻ᵐ`. -/
theorem robust_union {m : ℕ} (hm : 2 ^ 23 ≤ m) :
    ((2 ^ m : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (copies m * copies m) ≤ (1 / 2 : ℝ) ^ m := by
  have hf : ((2 ^ m : ℕ).factorial : ℝ) ≤ (2 : ℝ) ^ (m * 2 ^ m) := by
    rw [pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2 ^ m)
  calc
    _ ≤ (2 : ℝ) ^ (m * 2 ^ m) * (1 / 2 : ℝ) ^ (m * 2 ^ m + m) := by
      exact mul_le_mul hf (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (copies_sq_lower hm)) (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
      rw [pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_pow, one_mul]

end Ramsey.Parity
