module
public import Ramsey.Characteristic

@[expose] public section

/-! # Two independent batches of tests -/

noncomputable section
open scoped BigOperators Classical
open Function
namespace Ramsey

set_option synthInstance.maxSize 1024
variable {a b m B : ℕ}

abbrev Batch (m a B : ℕ) := (Fin B × Fin B) → Positions m → Vert a

def exCount (m b : ℕ) := (2:ℕ)^(3*m) * 2^(3*m) * ((2^b)^(3*m))^2

variable (e : Fin a ⊕ Fin b ≃ Fin m) (p : Batch m a B)

/-- At least one field of characteristic i sees every test fail. -/
def Miss (i : ℕ) (g : RG m) : Prop :=
  ∃ (F : Type) (_ : Field F), ringChar F = i ∧ ∀ r, ¬ Tested F e (p r) g

def footprint (x y : Vert m) : Prop := ∃ r, inspected e (p r) x y

theorem miss_local (i : ℕ) (g h : RG m) (he : ∀ x y, footprint e p x y → g x y = h x y) :
    Miss e p i g ↔ Miss e p i h := by
  have ht : ∀ (F : Type) [Field F], ∀ r, Tested F e (p r) g ↔ Tested F e (p r) h :=
    fun _ _ r => tested_locally _ _ _ _ _ fun x y h => he x y ⟨r,h⟩
  simp only [Miss, ht]

/-- A single successful rational test leaves few characteristics to check. -/
theorem miss_count (g : RG m) (h0 : ¬Miss e p 0 g) :
    ∃ s : Finset ℕ, s.card ≤ exCount m b ∧ ∀ i, Miss e p i g → i ∈ s := by
  have h : ∃ r, Tested ℚ e (p r) g := by
    by_contra! hn
    exact h0 ⟨ℚ,inferInstance,ringChar.eq_zero,hn⟩
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs,hh⟩ := regular_exceptional
    (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e (p r)) g)) (b/32)
  refine ⟨s,by simpa [Positions,exCount] using hs,?_⟩
  rintro _ ⟨F,hF,rfl,hfail⟩
  by_contra hf
  exact hfail r (fun S hS => (hh F hf S).mpr (hr S hS))

theorem miss_bound (hp : ∀ r, Injective (p r))
    (hd : ∀ r s x y, inspected e (p r) x y → inspected e (p s) x y → r = s)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) (i : ℕ) :
    (𝔼 g : RG m, flag (Miss e p i g)) ≤ Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := by
  by_cases hi : ∃ (F : Type) (_ : Field F), ringChar F = i
  · obtain ⟨F,hF,rfl⟩ := hi
    let f := fun r (g : RG m) => flag (¬Tested F e (p r) g)
    have hl : ∀ r g h, (∀ x y, inspected e (p r) x y → g x y = h x y) → f r g = f r h := by
      intro r g h hgh
      exact congrArg flag (congrArg Not (propext (tested_locally F e (p r) g h hgh)))
    have hprod : ∀ g, flag (Miss e p (ringChar F) g) ≤ ∏ r, f r g := by
      intro g
      by_cases h : Miss e p (ringChar F) g
      · obtain ⟨K,hK,he,hh⟩ := h
        have ht : ∀ r, ¬Tested F e (p r) g := fun r h' => hh r fun S hS =>
          (regular_same_char _ _ he S).mpr (h' S hS)
        simp [flag, f, ht]
        split <;> norm_num
      · rw [show flag (Miss e p (ringChar F) g) = 0 from ite_eq_right h]
        exact Finset.prod_nonneg fun r _ => flag_nonnegative _
    apply (Finset.expect_le_expect (s := Finset.univ) fun g _ => hprod g).trans
    rw [expect_prod_disjoint _ f hd hl]
    calc
      _ ≤ ∏ _ : Fin B × Fin B, Real.exp (-(2:ℝ)^(b/8)) :=
        Finset.prod_le_prod₀ (fun r _ => Finset.expect_nonneg (f := f r) fun _ _ => flag_nonnegative _)
          (fun r _ => tested_prob F e (p r) (hp r) hb hk)
      _ = _ := by simp
  · have hn : ∀ g, ¬Miss e p i g := by
      rintro _ ⟨F,hF,h,_⟩
      exact hi ⟨F,hF,h⟩
    simp only [flag, hn, ↓reduceIte, Fintype.expect_const]
    positivity

theorem double_packing (hc : (3*m)*((3*m)*(2*B)) ≤ 2^a) :
    ∃ P : Bool → Batch m a B, (∀ u r, Injective (P u r)) ∧
      ∀ u v r s x y, inspected e (P u r) x y → inspected e (P v s) x y → u = v ∧ r = s := by
  obtain ⟨q,hq,hcross⟩ := pack_prefix hc
  have hcard : Fintype.card (Bool × (Fin B × Fin B)) ≤ Fintype.card (Fin (2*B) × Fin (2*B)) := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    nlinarith
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le hcard
  refine ⟨fun u r => q (f (u,r)), fun _ _ => hq _,?_⟩
  rintro u v r s x y ⟨i,j,hij,x₁,x₂,h₁,h₂⟩ ⟨i',j',_,y₁,y₂,h₃,h₄⟩
  have hf : f (u,r) = f (v,s) := by
    apply hcross _ _ i j i' j' hij
    · simpa only [pref_embed] using congrArg (pref e) (h₁.trans h₃.symm)
    · simpa only [pref_embed] using congrArg (pref e) (h₂.trans h₄.symm)
  exact Prod.mk.inj (f.injective hf)

end Ramsey
