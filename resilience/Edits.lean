module
public import Mathlib

@[expose] public section

/-! # Covering bounded edge edits by permutations of simple graphs

The symmetric difference counts unordered edges. A code lists ordered vertex
pairs. Each distinct unordered pair of different vertices is flipped once,
and diagonal entries serve as padding.
-/

noncomputable section
open scoped symmDiff
namespace Ramsey

variable {V : Type} {L : ℕ}

/-- At most L unordered edges differ between G and H. -/
def Edit [Fintype V] (L : ℕ) (G H : SimpleGraph V) : Prop :=
  (G.edgeSet ∆ H.edgeSet).ncard ≤ L

/-- The graph of non-diagonal unordered pairs represented in the code. -/
def editGraph (p : Fin L → V × V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range fun i => Function.uncurry Sym2.mk (p i))

/-- Symmetric difference with a fixed graph is an involution. -/
def editPerm (p : Fin L → V × V) : Equiv.Perm (SimpleGraph V) :=
  (symmDiff_left_involutive (editGraph p)).toPerm _

theorem editPerm_apply (p : Fin L → V × V) (G : SimpleGraph V) :
    editPerm p G = G ∆ editGraph p := rfl

@[simp] theorem editPerm_twice (p : Fin L → V × V) (G : SimpleGraph V) :
    editPerm p (editPerm p G) = G :=
  symmDiff_symmDiff_cancel_right _ _

private theorem edgeSet_symmDiff (G H : SimpleGraph V) :
    (G ∆ H).edgeSet = G.edgeSet ∆ H.edgeSet := by
  rw [symmDiff_def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff,
    SimpleGraph.edgeSet_sdiff]
  rfl

variable [Fintype V]

/-- No code changes more edges than its length. -/
theorem edit_of_editPerm (p : Fin L → V × V) (G : SimpleGraph V) :
    Edit L G (editPerm p G) := by
  classical
  change (G.edgeSet ∆ (G ∆ editGraph p).edgeSet).ncard ≤ L
  rw [← edgeSet_symmDiff, symmDiff_symmDiff_cancel_left, editGraph,
    SimpleGraph.edgeSet_fromEdgeSet]
  apply (Set.ncard_le_ncard Set.sdiff_subset).trans
  rw [← Set.fintypeCard_eq_ncard]
  exact (Fintype.card_range_le _).trans (Fintype.card_fin L).le

variable [Nonempty V]

/-- Assign a separate slot to each edge and fill unused slots with a loop.
The conversion from a set of unordered pairs to a simple graph drops loops. -/
private theorem enumerate_edges {D : SimpleGraph V} (h : D.edgeSet.ncard ≤ L) :
    ∃ p : Fin L → V × V, editGraph p = D := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e⟩ : Nonempty (D.edgeSet ↪ Fin L) := by
    apply Function.Embedding.nonempty_of_card_le
    rwa [Set.fintypeCard_eq_ncard, Fintype.card_fin]
  let f := Function.extend e (fun t : D.edgeSet => t.val) (fun _ => Sym2.diag v)
  choose p hp using fun i => Sym2.mk_surjective (f i)
  refine ⟨p, SimpleGraph.edgeSet_injective ?_⟩
  rw [editGraph, funext hp, SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    by_cases he : ∃ t, e t = i
    · obtain ⟨t,rfl⟩ := he
      rw [show f (e t) = t.val from e.injective.extend_apply _ _ t]
      exact t.property
    · have hf : f i = Sym2.diag v := Function.extend_apply' _ _ _ he
      exact (hi (hf.symm ▸ Sym2.diag_isDiag v)).elim
  · intro hx
    exact ⟨⟨e ⟨x,hx⟩, e.injective.extend_apply _ _ _⟩, D.not_isDiag_of_mem_edgeSet hx⟩

/-- The same family of permutations covers the whole edit ball at every G. -/
theorem edit_cover {G H : SimpleGraph V} (h : Edit L G H) :
    ∃ p : Fin L → V × V, editPerm p G = H := by
  obtain ⟨p,hp⟩ := enumerate_edges (D := G ∆ H) (L := L) (by
    rw [edgeSet_symmDiff]
    exact h)
  refine ⟨p, ?_⟩
  change G ∆ editGraph p = H
  rw [hp, symmDiff_symmDiff_cancel_left]

theorem edit_iff_exists_editPerm (G H : SimpleGraph V) :
    Edit L G H ↔ ∃ p : Fin L → V × V, editPerm p G = H := by
  refine ⟨edit_cover, ?_⟩
  rintro ⟨p,rfl⟩
  exact edit_of_editPerm p G

end Ramsey
