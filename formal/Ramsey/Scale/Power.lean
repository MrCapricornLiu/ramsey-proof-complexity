module
public import Ramsey.Rank

/-! # A power of the remaining rank gives a dimension-free contraction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale



theorem bernoulli (n : ℕ) {x : ℝ} (h : -1 ≤ x) : 1 + n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by linarith))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg x)]

variable {L : ℕ} {x y z : ℝ}

/-- x is the rank, y the visible rank, z the drop upon reading one row. -/
theorem power_drop (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ L*y) (hz : 0 ≤ z) (hxz : z ≤ x) (hyz : z ≤ y) :
    2*y*(x-z)^L ≤ (2*y-z)*x^L := by
  have hu : 0 ≤ z/x := div_nonneg hz hx.le
  have h : 1 + z/y ≤ (1+z/x)^L := by
    apply le_trans _ (bernoulli L (by linarith))
    refine add_le_add_right ?_ _
    rw [← mul_div_assoc,div_le_div_iff₀ hy hx]
    nlinarith [mul_le_mul_of_nonneg_left hxy hz]
  have h₂ : (y+z)*(x-z)^L ≤ y*x^L := by
    calc
      _ = y * (1+z/y) * (x-z)^L := by field_simp
      _ ≤ y * (1+z/x)^L * (x-z)^L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hy.le)
          (pow_nonneg (sub_nonneg.mpr hxz) _)
      _ ≤ y*x^L := by
        rw [mul_assoc,← mul_pow]
        apply mul_le_mul_of_nonneg_left _ hy.le
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
        have he : z/x*x = z := div_mul_cancel₀ _ hx.ne'
        nlinarith [mul_nonneg hu hz]
  apply (mul_le_mul_iff_right₀ (show 0 < y+z by linarith)).mp
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*y by linarith)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

variable {Y : Type} [Fintype Y] [Nonempty Y]

theorem moment (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ L*y)
    (f : Y → ℝ) (hf : ∀ a, 0 ≤ f a) (hx' : ∀ a, f a ≤ x) (hy' : ∀ a, f a ≤ y)
    {g : ℝ} (hg : 2*g*y ≤ 𝔼 a, f a) :
    (𝔼 a, (x-f a)^L) ≤ (1-g)*x^L := by
  apply (mul_le_mul_iff_right₀ (show 0 < 2*y by positivity)).mp
  have h := expect_le_expect (s:=univ) (fun a _ => power_drop hx hy hxy (hf a) (hx' a) (hy' a))
  rw [← mul_expect,← expect_mul,expect_sub_distrib,Fintype.expect_const] at h
  apply h.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Ramsey.Scale
