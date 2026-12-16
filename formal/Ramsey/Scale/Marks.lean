module
public import Ramsey.Transport

/-! # Overlapping half samples with one common group of probability 1/(b+1) -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale



variable {b : ℕ}

abbrev Mark (b : ℕ) := Option (Fin b) × Bool

def base (z : Mark b) : Prop := z.1 = none

def survives (A : Finset (Fin b)) (z : Mark b) : Prop :=
  ∀ a ∈ A, z.1 ≠ some a

def swapBit (u : Bool) : Equiv.Perm Bool :=
  if u then Equiv.refl Bool else Equiv.swap true false

def shuffle (a : Fin b) (u : Bool) : Equiv.Perm (Mark b) :=
  (Equiv.swap (none,!u) (some a,u)).trans
    (Equiv.prodCongr (Equiv.refl _) (swapBit u))

def bit (a : Fin b) (u : Bool) (z : Mark b) : Bool := (shuffle a u z).2

theorem bit_spec (a : Fin b) (u : Bool) (z : Mark b) :
    half (bit a u z) ↔ base z ∨ (survives {a} z ∧ z.2 = u) := by
  rcases z with ⟨_|i,c⟩
  · cases u <;> cases c <;> simp [bit,shuffle,swapBit,half,base,Equiv.swap_apply_def]
  · by_cases h : i = a
    · subst i
      cases u <;> cases c <;> simp [bit,shuffle,swapBit,half,base,survives,Equiv.swap_apply_def]
    · cases u <;> cases c <;>
        simp [bit,shuffle,swapBit,half,base,survives,Equiv.swap_apply_def,h]

theorem rate_base (b : ℕ) : rate (base (b:=b)) = 1 / ((b:ℝ)+1) := by
  rw [rate,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp [Fintype.sum_option,flag,base]
  field_simp
  norm_num

variable {ι X : Type}

def masks (a : Fin b) (u : Bool) :
    Mask ι X (Mark b) ≃ Mask ι X Bool × Mask ι X (Option (Fin b)) where
  toFun m := (fun i x => bit a u (m i x), fun i x => (shuffle a u (m i x)).1)
  invFun p i x := (shuffle a u).symm (p.2 i x,p.1 i x)
  left_inv m := by funext i x; simp [bit]
  right_inv p := by apply Prod.ext <;> funext i x <;> simp [bit]

variable [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

theorem expect_bit (a : Fin b) (u : Bool) (f : Mask ι X Bool → ℝ) :
    (𝔼 m : Mask ι X (Mark b), f (fun i x => bit a u (m i x))) = 𝔼 w, f w := by
  trans 𝔼 p : Mask ι X Bool × Mask ι X (Option (Fin b)), f p.1
  · exact Fintype.expect_equiv (masks a u) _ _ fun _ => rfl
  · rw [← univ_product_univ, expect_product]
    simp

theorem expect_halves (b : ℕ) (f : Mask ι X Bool → ℝ) :
    (𝔼 m : Mask ι X (Mark b), ∑ a : Fin b, ∑ u : Bool,
      f (fun i x => bit a u (m i x))) = (b:ℝ) * 2 * 𝔼 w, f w := by
  simp only [expect_sum_comm,expect_bit,sum_const,card_univ,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Ramsey.Scale
