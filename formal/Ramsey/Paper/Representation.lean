module
public import Ramsey.Paper.Statement

/-! # The graph model, including both directions of the input encoding -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace BinaryRamsey.Paper

set_option synthInstance.maxSize 1024
open Ramsey Ramsey.Simultaneous Filter Topology
variable {m : ℕ}

/-- Every labeled simple graph has a representative bit matrix. -/
theorem representative (G : SimpleGraph (Vertex m)) : ∃ g : RG m, simple g = G := by
  let e := Fintype.equivFin (Vertex m)
  refine ⟨fun u v => decide (e u < e v ∧ G.Adj u v), ?_⟩
  ext u v
  rw [simple_adj]
  rcases lt_trichotomy (e u) (e v) with h | h | h
  · simp [edge,h,not_lt.mpr h.le]
  · obtain rfl := e.injective h
    simp [edge]
  · simp [edge,h,not_lt.mpr h.le,G.adj_comm]

private theorem clique_free_tuple {V : Type} (G : SimpleGraph V) (k : ℕ) :
    G.CliqueFree k ↔ ¬∃ x : Fin k ↪ V, ∀ i j, i ≠ j → G.Adj (x i) (x j) := by
  rw [← not_iff_not, not_not, SimpleGraph.not_cliqueFree_iff_top_isContained,
    SimpleGraph.isContained_iff_exists_le_comap]
  exact exists_congr fun x => ⟨fun h _ _ hij => h hij, fun h i j hij => h i j hij⟩

/-- Bridge the tuple event to the usual clique and independent set predicates. -/
theorem no_homogeneous_iff {V : Type} (g : BitsGraph V) (k : ℕ) :
    (simple g).CliqueFree k ∧ (simple g).IndepSetFree k ↔ ¬RamseyBad (Fin k) g := by
  rw [← SimpleGraph.cliqueFree_compl, clique_free_tuple, clique_free_tuple]
  constructor
  · rintro ⟨hc, hi⟩ ⟨x, y, hx, he⟩
    cases y
    · refine hi ⟨⟨x, hx⟩, fun i j hij => (SimpleGraph.compl_adj _ _ _).mpr ⟨hx.ne hij, ?_⟩⟩
      exact fun ha => Bool.false_ne_true ((he i j hij).symm.trans ((simple_adj _ _ _).mp ha))
    · exact hc ⟨⟨x, hx⟩, fun i j hij => (simple_adj _ _ _).mpr (he i j hij)⟩
  · intro h
    constructor
    · rintro ⟨x, hx⟩
      exact h ⟨x, true, x.injective, fun i j hij => (simple_adj _ _ _).mp (hx i j hij)⟩
    · rintro ⟨x, hx⟩
      refine h ⟨x, false, x.injective, fun i j hij => Bool.eq_false_iff.mpr ?_⟩
      exact fun he => ((SimpleGraph.compl_adj _ _ _).mp (hx i j hij)).2
        ((simple_adj _ _ _).mpr he)

theorem unsat_iff_homogeneous_free {m : ℕ} (G : SimpleGraph (Vertex m)) :
    Unsat G ↔ G.CliqueFree (3*m) ∧ G.IndepSetFree (3*m) := by
  obtain ⟨g,rfl⟩ := representative G
  rw [no_homogeneous_iff]
  refine ⟨?_,unsat_of_not_bad (Equiv.refl _) g⟩
  rintro hu ⟨x,y,hx,hy⟩
  let a : Assignment m := fun t => t.elim y (fun p => x p.1 p.2)
  apply hu
  refine ⟨a,?_⟩
  rintro _ ⟨i,j,hij,u,v,rfl⟩
  by_contra hn
  obtain ⟨rfl,rfl,he⟩ := (sat_clause _ _ _ _ _ _).mp hn
  exact he.elim (hx.ne hij.ne) (fun h => h (hy i j hij.ne))

end BinaryRamsey.Paper
