module
public import Ramsey.Paper.Clauses
public import Ramsey.Simulation

/-! # Literal products, soundness and an exact truth-table proof for any CNF

The construction follows the topological concatenation in Ramsey.Completeness.
These statements have no graph parameter.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.CNF
open Parity
variable {σ ι : Type} {B : ι → Clause σ} {n k : ℕ}

theorem literal (x : Point σ) (z : σ) (v : Bool) :
    coord z x = (if v then (1 : K) else 0) ↔ x z = v := by
  cases v <;> cases h : x z <;> simp [coord, h]

theorem holds_encode (x : Point σ) (C : Clause σ) : holds x (encode C) ↔ trueAt x C := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp he
    exact ⟨l,hl,(literal x _ _).mp (by simpa only [Finset.sum_singleton] using h)⟩
  · rintro ⟨l,hl,h⟩
    refine ⟨_,Finset.mem_image_of_mem _ hl,?_⟩
    simpa only [Finset.sum_singleton] using (literal x _ _).mpr h

theorem holds_insert (x : Point σ) (z : σ) (v : Bool) (C : Line σ) :
    holds x (insert ({z},v) C) ↔ x z = v ∨ holds x C := by
  simp only [holds, Finset.exists_mem_insert, Finset.sum_singleton, literal]

theorem valid.reindex {line : Fin n → Line σ} {line' : Fin k → Line σ}
    {i : Fin n} (h : valid B line i) (e : Fin n → Fin k) (he : StrictMono e)
    (hl : ∀ j, line' (e j) = line j) : valid B line' (e i) := by
  unfold valid
  rw [hl]
  rcases h with h₀ | ⟨j,hj,hw⟩ | ⟨j,l,hj,hl',C,D,f,h₁,h₂,h₃⟩
  · exact .inl h₀
  · exact .inr (.inl ⟨e j, he hj, by rw [hl]; exact hw⟩)
  · exact .inr (.inr ⟨e j,e l,he hj,he hl',C,D,f,(hl j).trans h₁,(hl l).trans h₂,h₃⟩)

/-- Put the subproofs side by side and resolve their roots in the final line. -/
theorem derive_resolve {C : Line σ} {z : σ}
    (h₀ : derives B n (insert ({z},false) C))
    (h₁ : derives B k (insert ({z},true) C)) : derives B (n + k + 1) C := by
  obtain ⟨L,hL,i,hi⟩ := h₀
  obtain ⟨R,hR,j,hj⟩ := h₁
  let line : Fin (n + k + 1) → Line σ :=
    Fin.snoc (α := fun _ => Line σ) (Fin.append L R) C
  have left (t : Fin n) : line (Fin.castAdd k t).castSucc = L t := by
    simp only [line, Fin.snoc_castSucc, Fin.append_left]
  have right (t : Fin k) : line (Fin.natAdd n t).castSucc = R t := by
    simp only [line, Fin.snoc_castSucc, Fin.append_right]
  have last : line (Fin.last (n + k)) = C := Fin.snoc_last _ _
  refine ⟨line, ?_, Fin.last _, last⟩
  intro t
  induction t using Fin.lastCases with
  | last =>
    exact .inr (.inr ⟨_,_,Fin.castSucc_lt_last _,Fin.castSucc_lt_last _,C,C,{z},
      (left i).trans hi,(right j).trans hj,last.trans (Finset.union_self C).symm⟩)
  | cast t =>
    induction t using Fin.addCases with
    | left s =>
      exact (hL s).reindex (fun u => (Fin.castAdd k u).castSucc) (fun _ _ h => h) left
    | right s =>
      exact (hR s).reindex (fun u => (Fin.natAdd n u).castSucc)
        (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr ((Fin.natAdd_lt_natAdd_iff n).mpr h))
        right

theorem violated_input (hB : ¬ satisfiable B) (x : Point σ) :
    ∃ I, (∃ a, I = encode (B a)) ∧ ¬ holds x I := by
  by_contra h
  exact hB ⟨x,fun i => (holds_encode x _).mp
    (by_contra fun he => h ⟨_,⟨i,rfl⟩,he⟩)⟩

theorem derive_leaf (hB : ¬ satisfiable B) (C : Line σ)
    (h : ∀ a b, ¬holds a C → ¬holds b C → a = b) : derives B 2 C := by
  obtain ⟨I,hI,hw⟩ : ∃ I, (∃ a, I = encode (B a)) ∧ ∀ a, holds a I → holds a C := by
    by_cases hx : ∃ a, ¬holds a C
    · obtain ⟨a,ha⟩ := hx
      obtain ⟨I,hI,hi⟩ := violated_input hB a
      refine ⟨I,hI,fun b hb => ?_⟩
      by_contra h'
      exact hi ((h b a h' ha) ▸ hb)
    · obtain ⟨I,hI,_⟩ := violated_input hB (fun _ => false)
      exact ⟨I,hI,fun a _ => by_contra fun ha => hx ⟨a,ha⟩⟩
  refine ⟨![I,C], ?_, 1, rfl⟩
  intro i
  fin_cases i
  · exact .inl hI
  · exact .inr (.inl ⟨0,by decide,hw⟩)

/-- Among assignments falsifying C, the values on U determine all the bits.
Branch on one of these free variables at a time. -/
theorem derive_by_splitting (hB : ¬ satisfiable B) (U : Finset σ) (C : Line σ)
    (h : ∀ a b, ¬holds a C → ¬holds b C → (∀ z ∈ U, a z = b z) → a = b) :
    ∃ n, n + 1 = 3 * 2 ^ U.card ∧ derives B n C := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨2,by simp,derive_leaf hB C (fun a b ha hb => h a b ha hb (by simp))⟩
  | insert z U hz ih =>
    have branch (v : Bool) :
        ∃ n, n + 1 = 3 * 2 ^ U.card ∧ derives B n (insert ({z},v) C) := by
      apply ih
      intro a b ha hb hagree
      rw [holds_insert, not_or] at ha hb
      apply h a b ha.2 hb.2
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hmem
      · exact (by decide : ∀ x y w : Bool, x ≠ w → y ≠ w → x = y) _ _ _ ha.1 hb.1
      · exact hagree t hmem
    obtain ⟨p,hp,h₀⟩ := branch false
    obtain ⟨q,hq,h₁⟩ := branch true
    refine ⟨_, ?_, derive_resolve h₀ h₁⟩
    rw [Finset.card_insert_of_notMem hz, pow_succ, ← Nat.mul_assoc]
    omega

theorem upper : UpperGoal := by
  intro σ ι _ B
  constructor
  · intro h
    simpa using derive_by_splitting h Finset.univ ∅
      (fun x y _ _ he => funext fun z => he z (Finset.mem_univ _))
  · rintro ⟨x,hx⟩ n ⟨π⟩
    have none (i : Fin n) : x ∉ π.line i := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        rcases π.rule i with ⟨j,hj⟩ | ⟨j,k,hj,hk,hs⟩
        · exact fun h => hj x h (hx j)
        exact fun h => (hs h).elim (ih _ hj) (ih _ hk)
    obtain ⟨i,hi⟩ := π.root
    exact none i (by rw [hi]; trivial)

/-- The truth indicator of a single literal is affine. -/
def indicator (l : σ × Bool) : Func σ :=
  fun x => if x l.1 = l.2 then 1 else 0

theorem indicator_mem (l : σ × Bool) : indicator l ∈ V σ 1 := by
  rcases l with ⟨z,_|_⟩
  · have he : indicator (z,false) = 1 - coord z := by
      funext x
      cases h : x z <;> simp [indicator, coord, h]
    rw [he]
    exact Submodule.sub_mem _ (one_V _ _) (coord_V z)
  · have he : indicator (z,true) = coord z := by
      funext x
      rfl
    rw [he]
    exact coord_V z

theorem clause_product {L : Set (Point σ)} (C : Clause σ)
    (h : ∀ x ∈ L, ¬ trueAt x C) : Approx (forms L) C.card (falsity C) := by
  induction C using Finset.induction_on with
  | empty =>
    have he : falsity (∅ : Clause σ) = 1 := by
      funext x
      simp [falsity, trueAt]
    rw [he, Finset.card_empty]
    exact .one
  | insert l C hl ih =>
    have h' (x : Point σ) : trueAt x (insert l C) ↔ x l.1 = l.2 ∨ trueAt x C := by
      simp only [trueAt, Finset.exists_mem_insert]
    have hm : indicator l ∈ forms L := by
      refine ⟨indicator_mem l, ?_⟩
      intro x hx
      have hn := (not_or.mp (mt (h' x).mpr (h x hx))).1
      simp [indicator, hn]
    have he : falsity (insert l C) = falsity C * (1 + indicator l) := by
      funext x
      have h2 : (1 : K) + 1 = 0 := by decide
      by_cases hv : x l.1 = l.2 <;> simp [falsity, h', indicator, hv, h2]
    rw [he, Finset.card_insert_of_notMem hl]
    exact (ih (fun x hx => (not_or.mp (mt (h' x).mpr (h x hx))).2)).more hm

theorem admissible {I : Space σ} {t : ℕ}
    (hw : ∀ i, (B i).card ≤ t) (hi : ∀ i, falsity (B i) ∈ I) :
    Admissible (initial B) I t := by
  rintro L ⟨i, h⟩
  exact ⟨_,hw i,_,hi i,clause_product (B i) h⟩

theorem affine : AffineGoal := by
  intro σ ι _ B t z I _ hw hs hi h1 hz hu ht n π
  exact affine_size π hs h1 (admissible hw hi) le_rfl le_rfl hz hu ht

end Ramsey.CNF
