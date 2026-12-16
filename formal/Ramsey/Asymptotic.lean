module
public import Ramsey.Bounds

@[expose] public section

/-! # Explicit error bounds for the Boolean cube

The rank loss exponent is at least `2 ^ (b / 5)`. For `k ≤ b ^ 2` the product
of the remaining factors is at most `exp (8 * b ^ 4)`. Comparing the exponents
gives a uniform bound for every `b ≥ 512`.
-/

noncomputable section
namespace Ramsey
open Filter Topology

private theorem one_sub_cube_gamma_nonneg (b : ℕ) :
    0 ≤ 1 - gamma (b / 8) (2 ^ (b / 4)) := by
  apply sub_nonneg.mpr
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))

private theorem cubeErr_nonneg (b k : ℕ) : 0 ≤ cubeErr b k := by
  unfold cubeErr totalErr levelErr
  have h := one_sub_cube_gamma_nonneg b
  positivity

private theorem cube_gamma_lower (b : ℕ) :
    (2 : ℝ) ^ (b / 5) ≤ ↑(2 ^ (b - b / 32) : ℕ) * gamma (b / 8) (2 ^ (b / 4)) := by
  unfold gamma
  rw [← div_eq_mul_inv]
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2 : ℝ) ^ (b / 5) * (4 ^ (b / 8) * 2 ^ (b / 4) * 4 ^ (b / 8)) := by
      gcongr
      norm_num
    _ = (2 : ℝ) ^ (b / 5 + (2 * (b / 8) + b / 4 + 2 * (b / 8))) := by
      simp only [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    _ ≤ (2 : ℝ) ^ (b - b / 32) := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem cube_decay (b : ℕ) :
    (1 - gamma (b / 8) (2 ^ (b / 4))) ^ (2 ^ (b - b / 32) : ℕ) ≤
      Real.exp (-(2 : ℝ) ^ (b / 5)) := by
  refine (pow_le_pow_left₀ (one_sub_cube_gamma_nonneg b) (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg (cube_gamma_lower b))

/-- Exponent in the bound for the product of all factors other than the rank loss. -/
private def cubeCost (b k : ℕ) : ℕ :=
  3 * k + (1 + b + 2 * (b / 8) + b * k) * (b / 8)

private theorem cube_prefactor (b k : ℕ) :
    (2 : ℝ) ^ k * k * 2 ^ k *
      (2 * ↑(2 ^ (b - b / 32) : ℕ) * 3 ^ (b / 8) * (2 ^ b) ^ k) ^ (b / 8) ≤
        Real.exp (cubeCost b k) := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ k * 2 ^ k * 2 ^ k *
        (2 ^ 1 * 2 ^ b * (2 ^ 2) ^ (b / 8) * (2 ^ b) ^ k) ^ (b / 8) := by
      rw [pow_one]
      gcongr <;> norm_num
    _ = (2 : ℝ) ^ cubeCost b k := by
      simp only [← pow_mul, ← pow_add, cubeCost]
      congr 1
      ring
    _ ≤ Real.exp (cubeCost b k) := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      simpa only [← Real.exp_nat_mul, mul_one] using
        pow_le_pow_left₀ (by norm_num) h (cubeCost b k)

private theorem cubeErr_le_exp_sub (b k : ℕ) :
    cubeErr b k ≤ Real.exp ((cubeCost b k : ℝ) - 2 ^ (b / 5)) := by
  unfold cubeErr totalErr levelErr
  rw [sub_eq_add_neg (cubeCost b k : ℝ), Real.exp_add, mul_comm ((1 - _) ^ _), ← mul_assoc]
  exact mul_le_mul (cube_prefactor b k) (cube_decay b)
    (pow_nonneg (one_sub_cube_gamma_nonneg b) _) (Real.exp_pos _).le

private theorem cubeCost_le {b k : ℕ} (hb : 1 ≤ b) (hk : k ≤ b ^ 2) :
    cubeCost b k ≤ 8 * b ^ 4 := by
  unfold cubeCost
  calc
    _ ≤ 3 * b ^ 2 + (1 + b + 2 * b + b * b ^ 2) * b := by gcongr <;> omega
    _ ≤ 8 * b ^ 4 := by
      have h₁ := Nat.pow_le_pow_right hb (show 1 ≤ 4 by decide)
      have h₂ := Nat.pow_le_pow_right hb (show 2 ≤ 4 by decide)
      nlinarith

/-- For `n ≥ 64` the quartic grows by a factor at most `(9/8)^4 < 2` per step. -/
private theorem quartic_le_two_pow {n : ℕ} (hn : 64 ≤ n) : 8 * (16 * n) ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (8 * (n + 1)) ^ 4 ≤ (9 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    simp only [mul_pow] at ih h ⊢
    rw [pow_succ (2 : ℕ) n]
    omega

/-- Uniform doubly exponential error bound for all `k ≤ b²` and `b ≥ 512`. -/
theorem cubeErr_le_exp {b k : ℕ} (hb : 512 ≤ b) (hk : k ≤ b ^ 2) :
    cubeErr b k ≤ Real.exp (-(2 : ℝ) ^ (b / 8)) := by
  have hcost : cubeCost b k ≤ 2 ^ (b / 8) := by
    calc
      _ ≤ 8 * b ^ 4 := cubeCost_le (by omega) hk
      _ ≤ 8 * (16 * (b / 8)) ^ 4 := by gcongr; omega
      _ ≤ 2 ^ (b / 8) := quartic_le_two_pow (by omega)
  have hcost' : (cubeCost b k : ℝ) ≤ 2 ^ (b / 8) := by exact_mod_cast hcost
  have hdouble : (2 : ℝ) ^ (b / 8) * 2 ≤ 2 ^ (b / 5) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (cubeErr_le_exp_sub b k).trans (Real.exp_le_exp.mpr ?_)
  linarith

/-- The same bound holds eventually, uniformly over each linear range of `k`. -/
theorem cubeErr_eventually_le (C : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ k ≤ C * b, cubeErr b k ≤ Real.exp (-(2 : ℝ) ^ (b / 8)) := by
  filter_upwards [eventually_ge_atTop 512, eventually_ge_atTop C] with b hb hC k hk
  exact cubeErr_le_exp hb (hk.trans (by rw [sq]; gcongr))

/-- Every eventually linearly bounded sequence of color counts has vanishing cube error. -/
theorem cubeErr_tendsto (k : ℕ → ℕ) (C : ℕ) (hk : ∀ᶠ b in atTop, k b ≤ C * b) :
    Tendsto (fun b => cubeErr b (k b)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun b : ℕ => b / 8) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (8 * n)] with b hb
    omega
  have hpow : Tendsto (fun b : ℕ => (2 : ℝ) ^ (b / 8)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp hdiv
  refine squeeze_zero' (Eventually.of_forall fun b => cubeErr_nonneg b (k b)) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow))
  filter_upwards [cubeErr_eventually_le C, hk] with b hb hkb
  exact hb _ hkb

end Ramsey
