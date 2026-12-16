module
public import Ramsey.Lift

@[expose] public section

/-! # Independent low-section monomials survive the clique obstruction -/
noncomputable section
open Finset Function Module
open scoped Classical
namespace Ramsey.Blocks

variable {ι β : Type} {t r : ℕ}
variable (F : Type) [Field F]

def arrayMon (s : Finset (ι × β)) : Arr ι (β → Bool) F :=
  fun a => bitMon F s (uncurry a)

def arraySpan (S : Finset (Finset (ι × β))) : Submodule F (Arr ι (β → Bool) F) :=
  Submodule.span F (Set.range fun s : S => arrayMon F s.val)

theorem array_independent (S : Finset (Finset (ι × β))) :
    LinearIndependent F (fun s : S => arrayMon F s.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ n, ∀ i : S, i.val.card = n → g i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      let a := fun i (b : β) => decide ((i,b) ∈ s.val)
      have hev (v : S) :
          arrayMon F v.val a = if v.val ⊆ s.val then (1 : F) else 0 := by
        change _ = if ∀ z ∈ v.val, z ∈ s.val then 1 else 0
        simp [arrayMon,a,bitMon,Finset.prod_ite_zero,uncurry]
      have h₀ := congrFun hg a
      rw [Finset.sum_apply, Finset.sum_eq_single s] at h₀
      · simpa [hev] using h₀
      · intro i _ hi
        rw [Pi.smul_apply, hev]
        by_cases hu : i.val ⊆ s.val
        · have hc : i.val.card < n := by
            rw [← hs]
            exact Finset.card_lt_card ⟨hu,fun hn => hi (Subtype.ext (Finset.Subset.antisymm hu hn))⟩
          rw [ih _ hc i rfl,zero_smul]
        · rw [ite_eq_right hu,smul_zero]
      · simp
  exact fun i => h _ i rfl

theorem array_dim (S : Finset (Finset (ι × β))) :
    finrank F (arraySpan F S) = S.card := by
  rw [arraySpan, finrank_span_eq_card (array_independent F S), Fintype.card_coe]

variable [DecidableEq ι] [DecidableEq β]

theorem array_low {s : Finset (ι × β)} {i : ι}
    (h : (s.filter (fun z => z.1 = i)).card ≤ t) :
    arrayMon F s ∈ low (rm F t) i := by
  intro a
  let U := s.filter (fun z => z.1 = i)
  let T := s.filter (fun z => z.1 ≠ i)
  have hinj : Set.InjOn Prod.snd (U : Set (ι × β)) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hv : bitMon F (U.image Prod.snd) ∈ rm F t :=
    Submodule.subset_span ⟨_,card_image_le.trans h,rfl⟩
  have he : (fun v => arrayMon F s (update a i v)) =
      arrayMon F T a • bitMon F (U.image Prod.snd) := by
    funext v
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    unfold arrayMon bitMon
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun z => z.1 = i), prod_image hinj]
    congr 1
    · apply Finset.prod_congr rfl
      intro z hz
      simp [uncurry,(mem_filter.mp hz).2]
    · apply Finset.prod_congr rfl
      intro z hz
      simp [uncurry,update_of_ne (mem_filter.mp hz).2]
      rfl
  rw [he]
  exact (rm F t).smul_mem _ hv

theorem array_in_box {S : Finset (Finset (ι × β))}
    (h : ∀ s ∈ S, ∀ i : ι, (s.filter (fun z => z.1 = i)).card ≤ t) :
    arraySpan F S ≤ boxSpace (rm F t) ∅ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact mem_box.mpr fun i _ => array_low F (h _ s.property i)

variable [Fintype ι] [Fintype β]

theorem ideal_disjoint {G : Family ι (β → Bool)}
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F t) G S)
    {f : Arr ι (β → Bool) F} (hb : f ∈ boxSpace (rm F t) ∅)
    (hi : f ∈ idealSpace (rm F t) G r) : f = 0 := by
  induction r with
  | zero =>
    rw [ideal_zero] at hi
    exact hi
  | succ r ih =>
    exact ih (fun S h => hg S (by omega)) (descend (fun S h => hg S h.le)
      ⟨hi, box_le_width (rm F t) (show (∅ : Finset ι).card ≤ r by simp) hb⟩)

theorem array_qr {G : Family ι (β → Bool)} {S : Finset (Finset (ι × β))}
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F t) G S)
    (h : ∀ s ∈ S, ∀ i : ι, (s.filter (fun z => z.1 = i)).card ≤ t) :
    qr (arraySpan F S) (idealSpace (rm F t) G r) = S.card := by
  have he : arraySpan F S ⊓ idealSpace (rm F t) G r = ⊥ := by
    refine bot_unique ?_
    intro f hf
    exact ideal_disjoint F hg (array_in_box F h hf.1) hf.2
  simp [qr,he,array_dim]

end Ramsey.Blocks
