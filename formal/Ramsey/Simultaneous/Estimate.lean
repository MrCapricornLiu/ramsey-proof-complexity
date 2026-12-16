module
public import Ramsey.Numerics

/-! # Keep the level-dependent activation probability to absorb the gluing factor -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous


/-- Uniform single-step rank loss rate at all levels up to r. -/
def gain (r : ℕ) (L : ℝ) : ℝ := ((4:ℝ)^r * L)⁻¹

/-- A (loose) upper bound for a single detection failure at level s.
N bounds the dimension of the full space of arrays. -/
def loss (r d : ℕ) (L N : ℝ) (s : ℕ) : ℝ :=
  (1 - gain r L)^d * (2 * (d:ℝ) * 3^r * N)^s

/-- Union bound over all triples of color sets, pivot and low subset. -/
def total (k r d : ℕ) (L N : ℝ) : ℝ :=
  (2:ℝ)^k * (k:ℝ) * 2^k * loss r d L N r

variable {r d s : ℕ} {L N : ℝ}

theorem gain_range (r : ℕ) (hL : 1 ≤ L) : 0 ≤ gain r L ∧ gain r L ≤ 1 := by
  have hl : 0 < L := by linarith
  exact ⟨by unfold gain; positivity, inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hL)⟩

/-- At level s+1 the retention multiplier is 3^s. The activation
hypothesis is stronger by a factor of 4 * (4/3)^s. -/
theorem shrink {x y q p e : ℝ} (hL : 1 ≤ L)
    (hq : 0 ≤ q) (he : 0 ≤ e) (hp : (3^s:ℝ) / 4^r ≤ p)
    (h1 : x ≤ L * y) (h2 : y ≤ 3^s * q + e) :
    x - p*q ≤ (1 - gain r L) * x + e := by
  have hl : 0 < L := by linarith
  have h4 : (1:ℝ) ≤ 4^r := one_le_pow₀ (by norm_num)
  have hg := gain_range r hL
  have h : gain r L * x ≤ p*q + e := calc
    _ ≤ gain r L * (L * (3^s * q + e)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hl.le)) hg.1
    _ = (3^s:ℝ) / 4^r * q + (4^r : ℝ)⁻¹ * e := by
      unfold gain
      field_simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hp hq)
      (mul_le_of_le_one_left he (inv_le_one_of_one_le₀ h4))
  linarith

theorem loss_nonneg (r d s : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ N) :
    0 ≤ loss r d L N s := by
  have h := sub_nonneg.mpr (gain_range r hL).2
  have hn' : 0 ≤ N := by linarith
  unfold loss
  positivity

theorem loss_mono (r : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (hn : 1 ≤ N) :
    Monotone (loss r d L N) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : (1:ℝ) ≤ 2 * d * 3^r * N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd') (one_le_pow₀ (by norm_num))) hn
  intro s t h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc h)
    (pow_nonneg (sub_nonneg.mpr (gain_range r hL).2) _)

theorem loss_step (hs : s ≤ r) (hd : 1 ≤ d) (hL : 1 ≤ L) (hn : 1 ≤ N) :
    (1 - gain r L)^d * N + d * ((3^s - 1) * loss r d L N s * N) ≤
      loss r d L N (s+1) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hN : 0 ≤ N := by linarith
  have hE := loss_nonneg r d s hL hn
  have h0 : (1 - gain r L)^d ≤ loss r d L N s := by
    simpa [loss] using loss_mono r hd hL hn (Nat.zero_le s)
  have h₁ : (1 - gain r L)^d * N ≤ (d:ℝ) * 3^r * loss r d L N s * N :=
    mul_le_mul_of_nonneg_right (h0.trans (le_mul_of_one_le_left hE
      (one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ (by norm_num))))) hN
  have h₂ : (3:ℝ)^s - 1 ≤ 3^r :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hs)
  calc
    _ ≤ (d:ℝ) * 3^r * loss r d L N s * N +
        d * (3^r * loss r d L N s * N) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hE) hN) (by positivity))
    _ = _ := by unfold loss; rw [pow_succ]; ring

end Ramsey.Simultaneous
