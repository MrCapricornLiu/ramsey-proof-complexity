module
public import Ramsey.Scale.Deletion
public import Ramsey.Scale.Marks
public import Ramsey.Retention

/-! # A common detecting group controls the cost of overlapping covers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {b : ℕ} (G : Family ι X) (S J : Finset ι) (i : ι) (U : Submodule F (X → F))
    (m : Mask ι X (Mark b))

def part (P : Mark b → Prop) := mix U (thin G {i} P m) S J

theorem group_mono {A B : Finset (Fin b)} (h : A ⊆ B) :
    part G S J i U m (survives A) ≤ part G S J i U m (survives B) := by
  apply mix_le U _ (Subset.refl _)
  exact fun _ ha => ⟨ha.1,fun j hj hji a hA => ha.2 j hj hji a (h hA)⟩

variable [Fintype X]
variable (hc : Detects U (thin G {i} base m) S i (J.erase i))
include hc

theorem cover {P Q : Mark b → Prop} {H : Family ι X}
    (hp : ∀ z, base z → P z) (hq : ∀ z, base z → Q z)
    (cov : ∀ v, ∃ l : Bool, ∀ a, a i = v → H.K S a →
       (thin G {i} (if l then P else Q) m).K S a) :
    part G S J i U m P ⊓ part G S J i U m Q ≤ mix U H S J := by
  intro f hf
  apply glue (fun l : Bool => thin G {i} (if l then P else Q) m)
    (thin G {i} base m) cov _ _ hc
  · intro l
    cases l
    · exact hf.2
    · exact hf.1
  · intro l a ha
    refine ⟨ha.1, fun j hj hji => ?_⟩
    cases l
    · exact hq _ (ha.2 j hj hji)
    · exact hp _ (ha.2 j hj hji)
  · intro l a ha
    refine ⟨G.shrink (erase_subset i S) ha.1, ?_⟩
    intro j hj h
    exact False.elim ((mem_erase.mp hj).1 (mem_singleton.mp h))

theorem disjoint_groups (a : Fin b) (A : Finset (Fin b)) (ha : a ∉ A) :
    part G S J i U m (survives {a}) ⊓ part G S J i U m (survives A) ≤ mix U G S J := by
  have inc (B : Finset (Fin b)) (z : Mark b) (hz : base z) : survives B z :=
    fun x _ => by rw [show z.1 = none from hz]; simp
  apply cover G S J i U m hc (inc _) (inc _)
  intro v
  have h : ∃ l : Bool, (if l then survives {a} else survives A) (m i v) := by
    by_cases h' : (m i v).1 = some a
    · refine ⟨false, ?_⟩
      exact fun x hx hx' => ha ((Option.some.inj (h'.symm.trans hx')).symm ▸ hx)
    · exact ⟨true, by simpa [survives]⟩
  obtain ⟨l,hl⟩ := h
  refine ⟨l, fun w hw hG => ⟨hG, ?_⟩⟩
  intro j _ hji
  rw [mem_singleton.mp hji,hw]
  exact hl

theorem halves (a : Fin b) :
    (part G S J i U m (fun z => half (bit a true z))) ⊓
      (part G S J i U m (fun z => half (bit a false z))) ≤
        part G S J i U m (survives {a}) := by
  unfold part
  apply cover G S J i U m hc (fun z hz => (bit_spec a true z).mpr (.inl hz))
    (fun z hz => (bit_spec a false z).mpr (.inl hz))
  intro v
  refine ⟨(m i v).2,fun w hw hg => ⟨hg.1, ?_⟩⟩
  intro j hj hji
  have hs := hg.2 j hj hji
  rw [mem_singleton.mp hji,hw] at hs ⊢
  cases h : (m i v).2 <;> exact (bit_spec _ _ _).mpr (.inr ⟨hs,h⟩)

end Ramsey.Scale
