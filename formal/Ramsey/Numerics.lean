module
public import Ramsey.Bounds

@[expose] public section
noncomputable section
namespace Ramsey

variable {r d s : ℕ} {L N : ℝ}

theorem gamma_range (r : ℕ) (hL : 1 ≤ L) : 0 ≤ gamma r L ∧ gamma r L ≤ 1 := by
  have hl : 0 < L := by linarith
  exact ⟨by unfold gamma; positivity, inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hL)
      (one_le_pow₀ (by norm_num)))⟩

/-- One-step contraction with additive loss. -/
theorem contraction {x y q p e : ℝ} (hs : s ≤ r) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (he : 0 ≤ e) (hp : (4^r : ℝ)⁻¹ ≤ p)
    (h1 : x ≤ L * y) (h2 : y ≤ 3^s * q + e) :
    x - p*q ≤ (1 - gamma r L) * x + e := by
  have hl : 0 < L := by linarith
  have h3 : (1:ℝ) ≤ 3^r := one_le_pow₀ (by norm_num)
  have h4 : (1:ℝ) ≤ 4^r := one_le_pow₀ (by norm_num)
  have hg := gamma_range r hL
  have h : gamma r L * x ≤ p*q + e := calc
    _ ≤ gamma r L * (L * (3^r * (q + e))) := by
      apply mul_le_mul_of_nonneg_left _ hg.1
      apply h1.trans
      apply mul_le_mul_of_nonneg_left _ hl.le
      rw [mul_add]
      exact h2.trans (add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hq)
        (le_mul_of_one_le_left he h3))
    _ = (4^r : ℝ)⁻¹ * q + (4^r : ℝ)⁻¹ * e := by
      unfold gamma
      field_simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hp hq)
      (mul_le_of_le_one_left he (inv_le_one_of_one_le₀ h4))
  linarith

theorem level_nonneg (r d s : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ N) :
    0 ≤ levelErr r d L N s := by
  have h := sub_nonneg.mpr (gamma_range r hL).2
  have hn' : 0 ≤ N := by linarith
  unfold levelErr
  positivity

theorem level_mono (r : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (hn : 1 ≤ N) :
    Monotone (levelErr r d L N) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : (1:ℝ) ≤ 2 * d * 3^r * N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd') (one_le_pow₀ (by norm_num))) hn
  intro s t h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc h)
    (pow_nonneg (sub_nonneg.mpr (gamma_range r hL).2) _)

theorem level_step (hs : s ≤ r) (hd : 1 ≤ d) (hL : 1 ≤ L) (hn : 1 ≤ N) :
    (1 - gamma r L)^d * N + d * ((3^s - 1) * levelErr r d L N s * N) ≤
      levelErr r d L N (s+1) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hN : 0 ≤ N := by linarith
  have hE := level_nonneg r d s hL hn
  have h0 : (1 - gamma r L)^d ≤ levelErr r d L N s := by
    simpa [levelErr] using level_mono r hd hL hn (Nat.zero_le s)
  have h₁ : (1 - gamma r L)^d * N ≤ (d:ℝ) * 3^r * levelErr r d L N s * N :=
    mul_le_mul_of_nonneg_right (h0.trans (le_mul_of_one_le_left hE
      (one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ (by norm_num))))) hN
  have h₂ : (3:ℝ)^s - 1 ≤ 3^r :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hs)
  calc
    _ ≤ (d:ℝ) * 3^r * levelErr r d L N s * N +
        d * (3^r * levelErr r d L N s * N) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hE) hN) (by positivity))
    _ = _ := by unfold levelErr; rw [pow_succ]; ring

end Ramsey
