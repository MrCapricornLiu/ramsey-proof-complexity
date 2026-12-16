module
public import Ramsey.Characteristic

/-! # Four integer rank certificates for one detection condition -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

def count (ι β : Type) [Fintype ι] [Fintype β] : ℕ :=
  4 * ((2^Fintype.card β)^Fintype.card ι)^2

def missed (l : ℕ) (G : Family ι (β → Bool)) (S : Finset ι) (i : ι) (J : Finset ι) : Prop :=
  ∃ (F : Type) (_ : Field F), ¬Detects (rm F l) G S i J

def missed_at (l : ℕ) (G : Family ι (β → Bool)) (S : Finset ι) (i : ι) (J : Finset ι)
    (p : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F), ringChar F = p ∧ ¬Detects (rm F l) G S i J

theorem same {F K : Type} [Field F] [Field K] (l : ℕ)
    (G : Family ι (β → Bool)) (h : ringChar F = ringChar K) :
    Detects (rm F l) G S i J ↔ Detects (rm K l) G S i J := by
  have he (T H) : mixdim G l F T H = mixdim G l K T H := by
    obtain ⟨A,hA⟩ := mixed_matrix G T H l
    unfold mixdim mix
    rw [← hA,← hA]
    exact rank_same_char h A
  simp only [detects_eq,he]

theorem exceptions {l : ℕ} {G : Family ι (β → Bool)} (h : Detects (rm ℚ l) G S i J) :
    ∃ E : Finset ℕ, E.card ≤ count ι β ∧
      ∀ (F : Type) [Field F], ringChar F ∉ E → Detects (rm F l) G S i J := by
  let s (x : Bool) := if x then S else S.erase i
  let j (x : Bool) := if x then insert i J else J
  let d := (Fintype.card (ι → β → Bool))^2
  have hex (x : Bool × Bool) : ∃ E : Finset ℕ, E.card ≤ d ∧
      ∀ (F : Type) [Field F], ringChar F ∉ E →
        mixdim G l F (s x.1) (j x.2) = mixdim G l ℚ (s x.1) (j x.2) := by
    obtain ⟨A,hA⟩ := mixed_matrix G (s x.1) (j x.2) l
    obtain ⟨E,hE,hh⟩ := rank_exceptional A
    refine ⟨E,hE,fun F _ hf => ?_⟩
    unfold mixdim mix
    rw [← hA,← hA]
    exact hh F hf
  choose E hE hh using hex
  refine ⟨univ.biUnion E,?_,?_⟩
  · calc
      _ ≤ ∑ x, (E x).card := card_biUnion_le
      _ ≤ ∑ _x : Bool × Bool, d := sum_le_sum fun x _ => hE x
      _ = _ := by simp [count,d]
  intro F _ hf
  have he (x y : Bool) := hh (x,y) F (fun he => hf (mem_biUnion.mpr ⟨(x,y),mem_univ _,he⟩))
  rw [detects_eq]
  exact (congrArg₂ (· + ·) (he true true) (he false false)).trans
    (((detects_eq G l ℚ S J i).mp h).trans
      (congrArg₂ (· + ·) (he false true) (he true false)).symm)

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {δ : ℝ}

/-- The candidate fields may depend on the fixed part of the sample.
Only the remaining draws occur in this expectation. -/
theorem union {l : ℕ} (G : Ω → Family ι (β → Bool)) (hδ : 0 ≤ δ)
    (h : ∀ (F : Type) [Field F], (𝔼 x, flag (¬Detects (rm F l) (G x) S i J)) ≤ δ)
    (E : Finset ℕ) (hc : E.card ≤ count ι β)
    (hp : ∀ x, ∀ (F : Type) [Field F], ringChar F ∉ E → Detects (rm F l) (G x) S i J) :
    (𝔼 x, flag (missed l (G x) S i J)) ≤ (count ι β:ℝ) * δ := by
  have hle : (Fintype.card ↥E:ℝ) ≤ count ι β := by rw [Fintype.card_coe]; exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hδ)
  apply flag_union_bound _ (fun p : E => fun x => missed_at l (G x) S i J p.val)
  · rintro x ⟨F,hF,he⟩
    exact ⟨⟨ringChar F,by by_contra hn; exact he (hp x F hn)⟩,F,hF,rfl,he⟩
  intro p
  by_cases ex : ∃ (F : Type) (_ : Field F), ringChar F = p.val
  · obtain ⟨F,hF,he⟩ := ex
    refine le_trans (expect_le_expect fun x _ => flag_mono ?_) (h F)
    rintro ⟨K,hK,hk,hf⟩ hd
    exact hf ((same l (G x) (he.trans hk.symm)).mp hd)
  apply expect_le univ_nonempty
  intro x _
  have he : ¬missed_at l (G x) S i J p.val := by
    rintro ⟨F,hF,hf,_⟩; exact ex ⟨F,hF,hf⟩
  simpa [flag,he] using hδ

end Ramsey.Simultaneous
