module
public import Ramsey.Simultaneous.Estimate
public import Ramsey.Simultaneous.Ball

/-! # A doubly exponential tail after halving the row budget and paying for four minors -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

variable {b k : ℕ}

def revised (b k : ℕ) : ℝ :=
  let A := ((2:ℝ)^b)^k
  total k (b/8) (2^(b-b/32-1)) (2^(bits b)) ((1+4*A^2)*A)

def cost (b k : ℕ) : ℕ :=
  3*k + (1+b+2*(b/8)+3+b*k*3)*(b/8)

theorem decay (hb : 512 ≤ b) :
    (1 - gain (b/8) (2^(bits b))) ^ (2 ^ (b-b/32-1) : ℕ) ≤
      Real.exp (-(2:ℝ)^(b/2+1)) := by
  have hn := sub_nonneg.mpr (gain_range (b/8)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=bits b))).2
  refine (pow_le_pow_left₀ hn (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_nat_mul,mul_neg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  unfold gain
  rw [← div_eq_mul_inv]
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (2:ℝ)^(b/2+1 + (2*(b/8)+bits b)) := by
      simp only [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
    _ ≤ (2:ℝ)^(b-b/32-1) := pow_le_pow_right₀ (by norm_num) (by unfold bits; omega)

theorem cap (A : ℝ) (ha : 1 ≤ A) : (1+4*A^2)*A ≤ 2^3*(A^3) := by
  apply le_trans (b:= (8*A^2)*A)
  · gcongr; linarith [one_le_pow₀ ha (n:=2)]
  exact le_of_eq (by ring)

theorem prefactor (b k : ℕ) :
    (2:ℝ)^k * k * 2^k * (2 * ↑(2^(b-b/32-1):ℕ) * 3^(b/8) *
      ((1+4*((2^b)^k)^2)*(2^b)^k))^(b/8) ≤ Real.exp (cost b k) := by
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  push_cast
  have _hh := cap (((2:ℝ)^b)^k) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  calc
    _ ≤ (2:ℝ)^k * 2^k * 2^k *
        (2^1 * 2^b * (2^2)^(b/8) * (2^3 * ((2^b)^k)^3))^(b/8) := by
      rw [pow_one]
      gcongr <;> first | omega | norm_num
    _ = (2:ℝ)^cost b k := by
      simp only [← pow_mul,← pow_add,cost]
      congr 1
      ring
    _ ≤ Real.exp (cost b k) := by
      have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h (cost b k)

theorem quartic {n : ℕ} (hn : 64 ≤ n) : 16 * (16*n)^4 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (8*(n+1))^4 ≤ (9*n)^4 := Nat.pow_le_pow_left (by omega) 4
    simp only [mul_pow] at ih h ⊢
    rw [pow_succ (2:ℕ) n]
    omega

theorem size (hb : 512 ≤ b) (hk : k ≤ b^2) : cost b k ≤ 2^(b/8) := by
  have hp : 1 ≤ b := by omega
  unfold cost
  calc
    _ ≤ 3*b^2 + (1+b+2*b+3+b*b^2*3)*b := by gcongr <;> omega
    _ ≤ 16*b^4 := by
      have h₁ := Nat.pow_le_pow_right hp (show 1 ≤ 4 by decide)
      have h₂ := Nat.pow_le_pow_right hp (show 2 ≤ 4 by decide)
      nlinarith
    _ ≤ 16*(16*(b/8))^4 := by gcongr; omega
    _ ≤ _ := quartic (by omega)

theorem numeric (hb : 512 ≤ b) (hk : k ≤ b^2) :
    revised b k ≤ Real.exp (-(2:ℝ)^(b/2)) := by
  have hh : (cost b k:ℝ) ≤ 2^(b/8) := by exact_mod_cast size hb hk
  have hd : (cost b k:ℝ) ≤ 2^(b/2) :=
    hh.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hx : (2:ℝ)^(b/2+1) = 2^(b/2) * 2 := pow_succ _ _
  have hn := sub_nonneg.mpr (gain_range (b/8)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=bits b))).2
  unfold revised
  dsimp only [total,loss]
  rw [mul_comm ((1-_)^_),← mul_assoc]
  refine (mul_le_mul (prefactor b k) (decay hb)
    (pow_nonneg hn _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Ramsey.Simultaneous
