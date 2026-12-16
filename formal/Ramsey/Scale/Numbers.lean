module
public import Ramsey.Scale.Induction
public import Ramsey.Scale.Challenge
public import Ramsey.Simultaneous.Numbers

/-! # The cost of a large rank moment is absorbed at the prescribed finite threshold -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

open Ramsey.Simultaneous (cost prefactor quartic size)
variable {b k : ℕ}


theorem poly (hb : 512 ≤ b) : 16 * b^4 ≤ 2^(b/8) := by
  apply le_trans _ (quartic (by omega : 64 ≤ b/8))
  gcongr; omega

theorem padding (hb : 512 ≤ b) : 16*(b+1) ≤ 2^(b/8) := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ 4 by decide)
  exact le_trans (by nlinarith) (poly hb)

theorem cubic (hb : 512 ≤ b) (hk : k ≤ b^2) : b*k ≤ 2^(b/8) := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) (show 3 ≤ 4 by decide)
  exact le_trans (by nlinarith) (poly hb)

theorem price (hb : 512 ≤ b) (hk : k ≤ b^2) :
    (cost b k + b*k*2^(b/4)) * (16*(b+1)) ≤ scale b := by
  calc
    _ ≤ (2^(b/8)*2^(b/4)+2^(b/8)*2^(b/4))*2^(b/8) := by
      have h := (size hb hk).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (b/4)))
      exact Nat.mul_le_mul (Nat.add_le_add h (Nat.mul_le_mul_right _ (cubic hb hk))) (padding hb)
    _ = 2^(b/8+b/4+1+b/8) := by rw [← mul_two,← pow_add,← pow_succ,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem decay (hb : 512 ≤ b) :
    (1 - gain b (b/8)) ^ (2 ^ (b-b/32-1) : ℕ) ≤ Real.exp (-(2*exponent b)) := by
  have hn := sub_nonneg.mpr (gain_range b (b/8)).2
  refine (pow_le_pow_left₀ hn (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_nat_mul,mul_neg]
  apply le_of_eq
  congr 2
  unfold gain exponent scale
  push_cast
  have hp : (2:ℝ)^(b-b/32-1) = 2^(b-b/32-b/8)*2^(b/8-1) := by
    rw [← pow_add,show b-b/32-b/8+(b/8-1) = b-b/32-1 by omega]
  have hq : (2:ℝ)^(b/8) = 2^(b/8-1)*2 := by
    rw [← pow_succ,show b/8-1+1 = b/8 by omega]
  rw [hp,hq]
  field_simp
  ring

theorem coefficient (hb : 512 ≤ b) (k : ℕ) :
    (2:ℝ)^k * k * 2^k * (4 * 4^(b/8) * ((1+4*((2^b)^k)^2)*(2^b)^k))^(b/8) ≤
      Real.exp (cost b k) := by
  have h := prefactor b k
  push_cast at h
  have ht : (4:ℝ)*4^(b/8) ≤ 2*2^(b-b/32-1)*3^(b/8) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ h
  gcongr

def raw (b k : ℕ) : ℝ :=
  total k b (b/8) (2^(b-b/32-1)) (2^(b/4)) (4*((2^b)^k)^2) ((2^b)^k)

theorem numeric (hb : 512 ≤ b) (hk : k ≤ b^2) :
    raw b k ≤ Real.exp (-exponent b) := by
  have hprice : (cost b k:ℝ) + ↑(b*k*2^(b/4):ℕ) ≤ exponent b := by
    unfold exponent
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast price hb hk
  have hpower : (((2:ℝ)^b)^k)^(2^(b/4):ℕ) ≤ Real.exp (↑(b*k*2^(b/4):ℕ)) := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num) h (b*k*2^(b/4))
  have h₁ := mul_le_mul (coefficient hb k) hpower (by positivity) (Real.exp_pos _).le
  have hn := sub_nonneg.mpr (gain_range b (b/8)).2
  refine le_trans (le_of_eq ?_) ((mul_le_mul h₁ (decay hb) (pow_nonneg hn _)
    (by positivity)).trans ?_)
  · unfold raw total loss
    push_cast
    ring
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

end Ramsey.Scale
