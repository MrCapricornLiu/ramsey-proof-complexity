module
public import Ramsey.Bridge

@[expose] public section

/-! # Soundness and completeness for the original parity resolution rules

A full binary decision tree on the variables gives two lines per leaf
(an input and a weakening) and one singleton resolution per internal node.
Concatenating the two subproofs preserves the topological order of their lines.
-/

noncomputable section
open scoped Classical
namespace BinaryRamsey

variable {m n k : ℕ} {G : SimpleGraph (Vertex m)}

/-- Every assignment satisfying all inputs satisfies every line of a proof. -/
theorem Refutation.sat_line (π : Refutation G n) (a : Assignment m)
    (ha : ∀ C, IsInput G C → Sat a C) (i : Fin n) : Sat a (π.line i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases π.rule i with h | ⟨j,hj,hw⟩ | ⟨j,l,hj,hl,A,B,f,h₁,h₂,h₃⟩
    · exact ha _ h
    · exact hw _ (ih j hj)
    · have hs₁ := ih j hj
      have hs₂ := ih l hl
      rw [h₁] at hs₁
      rw [h₂] at hs₂
      rw [h₃]
      by_contra h
      have hc : a ∈ falseSet (insert (f,false) A) ∪ falseSet (insert (f,true) B) :=
        resolve_cover A B f h
      exact hc.elim (fun h => h hs₁) (fun h => h hs₂)

/-- Soundness includes semantic weakening and arbitrary parity pivots. -/
theorem Refutation.unsat (π : Refutation G n) : Unsat G := by
  rintro ⟨a,ha⟩
  obtain ⟨i,hi⟩ := π.root
  simpa [hi, Sat] using π.sat_line a ha i

/-- The rule field of a refutation, applied to a single line. -/
private def ValidAt (G : SimpleGraph (Vertex m)) (line : Fin n → Clause m)
    (i : Fin n) : Prop :=
  IsInput G (line i) ∨
    (∃ j < i, ∀ a, Sat a (line j) → Sat a (line i)) ∨
    (∃ j k, j < i ∧ k < i ∧ ∃ (A B : Clause m) (f : Finset (Variable m)),
      line j = insert (f,false) A ∧ line k = insert (f,true) B ∧ line i = A ∪ B)

/-- An intermediate derivation can have any clause at its root. -/
private def Derives (G : SimpleGraph (Vertex m)) (n : ℕ) (C : Clause m) : Prop :=
  ∃ line : Fin n → Clause m, (∀ i, ValidAt G line i) ∧ ∃ i, line i = C

private theorem ValidAt.reindex {line : Fin n → Clause m} {line' : Fin k → Clause m}
    {i : Fin n} (h : ValidAt G line i) (e : Fin n → Fin k) (he : StrictMono e)
    (hl : ∀ j, line' (e j) = line j) : ValidAt G line' (e i) := by
  unfold ValidAt
  rw [hl]
  rcases h with h₀ | ⟨j,hj,hw⟩ | ⟨j,l,hj,hl',A,B,f,h₁,h₂,h₃⟩
  · exact .inl h₀
  · exact .inr (.inl ⟨e j, he hj, by rw [hl]; exact hw⟩)
  · exact .inr (.inr ⟨e j,e l,he hj,he hl',A,B,f,(hl j).trans h₁,(hl l).trans h₂,h₃⟩)

/-- Put the subproofs side by side and resolve their roots in the final line. -/
private theorem derive_resolve {C : Clause m} {z : Variable m}
    (h₀ : Derives G n (insert ({z},false) C))
    (h₁ : Derives G k (insert ({z},true) C)) : Derives G (n + k + 1) C := by
  obtain ⟨L,hL,i,hi⟩ := h₀
  obtain ⟨R,hR,j,hj⟩ := h₁
  let line : Fin (n + k + 1) → Clause m :=
    Fin.snoc (α := fun _ => Clause m) (Fin.append L R) C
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

private theorem violated_input (hG : Unsat G) (a : Assignment m) :
    ∃ I, IsInput G I ∧ ¬Sat a I := by
  by_contra! h
  exact hG ⟨a,h⟩

/-- If at most one assignment falsifies C, any input it violates implies C. -/
private theorem derive_leaf (hG : Unsat G) (C : Clause m)
    (h : ∀ a b, ¬Sat a C → ¬Sat b C → a = b) : Derives G 2 C := by
  obtain ⟨I,hI,hw⟩ : ∃ I, IsInput G I ∧ ∀ a, Sat a I → Sat a C := by
    by_cases hx : ∃ a, ¬Sat a C
    · obtain ⟨a,ha⟩ := hx
      obtain ⟨I,hI,hi⟩ := violated_input hG a
      refine ⟨I,hI,fun b hb => ?_⟩
      by_contra h'
      exact hi ((h b a h' ha) ▸ hb)
    · obtain ⟨I,hI,_⟩ := violated_input hG (fun _ => false)
      exact ⟨I,hI,fun a _ => by_contra fun ha => hx ⟨a,ha⟩⟩
  refine ⟨![I,C], ?_, 1, rfl⟩
  intro i
  fin_cases i
  · exact .inl hI
  · exact .inr (.inl ⟨0,by decide,hw⟩)

/-- Among assignments falsifying C, the values on U determine all the bits.
Branch on one of these free variables at a time. -/
private theorem derive_by_splitting (hG : Unsat G) (U : Finset (Variable m)) (C : Clause m)
    (h : ∀ a b, ¬Sat a C → ¬Sat b C → (∀ z ∈ U, a z = b z) → a = b) :
    ∃ n, n + 1 = 3 * 2 ^ U.card ∧ Derives G n C := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨2,by simp,derive_leaf hG C (fun a b ha hb => h a b ha hb (by simp))⟩
  | insert z U hz ih =>
    have branch (v : Bool) :
        ∃ n, n + 1 = 3 * 2 ^ U.card ∧ Derives G n (insert ({z},v) C) := by
      apply ih
      intro a b ha hb hagree
      rw [sat_insert, holds_single, not_or] at ha hb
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

/-- The full decision tree has two lines per leaf and one per internal node. -/
theorem Unsat.exists_refutation_size (hG : Unsat G) :
    ∃ n, n + 1 = 3 * 2 ^ (3 * m * m + 1) ∧ Nonempty (Refutation G n) := by
  obtain ⟨n,hn,line,hrule,hroot⟩ :=
    derive_by_splitting hG Finset.univ ∅ (fun a b _ _ h => funext fun z => h z (Finset.mem_univ z))
  refine ⟨n, ?_, ⟨⟨line,hrule,hroot⟩⟩⟩
  simpa [Variable, Position] using hn

theorem Unsat.exists_refutation_le (hG : Unsat G) :
    ∃ n, n ≤ 3 * 2 ^ (3 * m * m + 1) ∧ Nonempty (Refutation G n) := by
  obtain ⟨n,hn,hπ⟩ := hG.exists_refutation_size
  exact ⟨n, Nat.le_of_succ_le hn.le, hπ⟩

theorem unsat_iff_exists_refutation (G : SimpleGraph (Vertex m)) :
    Unsat G ↔ ∃ n, Nonempty (Refutation G n) := by
  constructor
  · intro hG
    obtain ⟨n,_,hπ⟩ := hG.exists_refutation_le
    exact ⟨n,hπ⟩
  · rintro ⟨_,⟨π⟩⟩
    exact π.unsat

end BinaryRamsey
