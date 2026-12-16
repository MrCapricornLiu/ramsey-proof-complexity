module
public import Ramsey.Scale.Power
public import Ramsey.Scale.Keep

/-! # Uniform one-step gain and error bound at each depth -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale



variable {b r s L D : ℕ} {N : ℝ}

def gain (b r : ℕ) : ℝ := (4*((b:ℝ)+1)*2^r)⁻¹

theorem gain_range (b r : ℕ) : 0 ≤ gain b r ∧ gain b r ≤ 1 := by
  unfold gain
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) b)]))
    (one_le_pow₀ (by norm_num)))⟩

theorem bound_factor (hb : 2 ≤ b) (hs : 2*s ≤ b) : factor b ^ s ≤ (2:ℝ)^(s+1) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hn : (0:ℝ) < b-1 := by linarith
  have hl : -1 ≤ -1/(b:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
  have hs' : (2:ℝ)*s ≤ b := by exact_mod_cast hs
  have h : (1:ℝ) ≤ (1 + -1/(b:ℝ))^s*2 := by
    have hg : 1 ≤ (1 + (s:ℝ)*(-1/(b:ℝ)))*2 := by field_simp; linarith
    exact hg.trans (mul_le_mul_of_nonneg_right (bernoulli s hl) (by norm_num))
  have he : factor b * (1 + -1/(b:ℝ)) = 2 := by unfold factor; field_simp; ring
  rw [pow_succ]
  calc
    _ ≤ factor b ^ s * ((1 + -1/(b:ℝ))^s*2) := le_mul_of_one_le_right
      (pow_nonneg (by linarith [(factor_range hb).1]) _) h
    _ = _ := by rw [← mul_assoc,← mul_pow,he]

theorem affordable (hb : 2 ≤ b) (hs : 2*s ≤ b) (r : ℕ) :
    4 * gain b r * factor b ^ s ≤ (2:ℝ)^(s+1)/2^r/((b:ℝ)+1) := by
  refine (mul_le_mul_of_nonneg_left (bound_factor hb hs) (mul_nonneg
    (by norm_num) (gain_range b r).1)).trans ?_
  exact le_of_eq (by unfold gain; field_simp)

def loss (b r D L E : ℕ) (N : ℝ) (s : ℕ) : ℝ :=
  (1-gain b r)^D * N^L * (4*4^r*((1+(E:ℝ))*N))^s

variable {E : ℕ}

theorem loss_nonneg (b r D L E s : ℕ) (hn : 1 ≤ N) : 0 ≤ loss b r D L E N s := by
  have h := sub_nonneg.mpr (gain_range b r).2
  have : 0 ≤ N := zero_le_one.trans hn
  unfold loss; positivity

theorem loss_mono (b r D L E : ℕ) (hn : 1 ≤ N) : Monotone (loss b r D L E N) := by
  have hp : 1 ≤ 4*4^r*((1+(E:ℝ))*N) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
    (one_le_mul_of_one_le_of_one_le (by simp) hn)
  intro s t h
  have h' := sub_nonneg.mpr (gain_range b r).2
  have : 0 ≤ N := zero_le_one.trans hn
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp h) (by positivity)

theorem loss_step (hb : 2 ≤ b) (hs : s ≤ r) (hn : 1 ≤ N) :
    (1+(E:ℝ))*((1-gain b r)^D*N^L + 2*((factor b^s-1)*loss b r D L E N s*N)) ≤
      loss b r D L E N (s+1) := by
  let η := loss b r D L E N s
  have he : 0 ≤ η := loss_nonneg _ _ _ _ _ _ hn
  have hn' := zero_le_one.trans hn
  have hp : 1 ≤ (4:ℝ)^r := one_le_pow₀ (by norm_num)
  have h₁ : (1-gain b r)^D*N^L ≤ η := by
    simpa [loss,η] using loss_mono b r D L E hn (Nat.zero_le s)
  have h₂ : factor b ^ s - 1 ≤ (4:ℝ)^r := by
    obtain ⟨h,h'⟩ := factor_range hb
    exact (sub_le_self _ zero_le_one).trans
      ((pow_le_pow_left₀ (by linarith) h' _).trans (pow_le_pow_right₀ (by norm_num) hs))
  have h₃ : (1-gain b r)^D*N^L ≤ 2*(4^r*η*N) :=
    h₁.trans ((le_mul_of_one_le_left he hp).trans
      ((le_mul_of_one_le_right (by positivity) hn).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))))
  calc
    _ ≤ (1+(E:ℝ))*(2*(4^r*η*N) + 2*(4^r*η*N)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₃ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ he) hn') (by norm_num)))
        (by positivity)
    _ = _ := by unfold η loss; rw [pow_succ]; ring

end Ramsey.Scale
