module
public import Ramsey.FirstMoment

@[expose] public section

/-! # Uniform simple graphs from uniform bit matrices

Each unordered pair reads the XOR of its two ordered entries. The resulting
graph is uniform on all labeled simple graphs on the same vertex set.
-/

noncomputable section
open scoped BigOperators
namespace Ramsey

variable {V : Type}

/-- The simple graph whose edge indicators are the XOR edge bits. -/
def simple (g : BitsGraph V) : SimpleGraph V where
  Adj u v := edge g u v = true
  symm := ⟨fun u v h => by simpa only [edge, Bool.xor_comm (g v u)] using h⟩
  loopless := ⟨fun u => by simp [edge]⟩

theorem simple_adj (g : BitsGraph V) (u v : V) :
    (simple g).Adj u v ↔ edge g u v = true := Iff.rfl

section

variable [LinearOrder V]

private theorem ext_upper {G H : SimpleGraph V}
    (h : ∀ u v : V, u < v → (G.Adj u v ↔ H.Adj u v)) : G = H := by
  ext u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact h u v huv
  · simp
  · rw [G.adj_comm, H.adj_comm]
    exact h v u hvu

/-- Put the edge assignment in the strict upper triangle and zero elsewhere. -/
private def decode (w : UpperPairs V → Bool) : SimpleGraph V :=
  simple (fun u v => if h : u < v then w ⟨(u, v), h⟩ else false)

private theorem decode_adj (w : UpperPairs V → Bool) {u v : V} (h : u < v) :
    (decode w).Adj u v ↔ w ⟨(u, v), h⟩ = true := by
  simp [decode, simple_adj, edge, h, not_lt.mpr h.le]

private theorem decode_bijective : Function.Bijective (decode (V := V)) := by
  classical
  constructor
  · intro w w' hw
    funext p
    obtain ⟨⟨u, v⟩, huv⟩ := p
    rw [Bool.eq_iff_iff, ← decode_adj w huv, ← decode_adj w' huv, hw]
  · intro G
    refine ⟨fun p => decide (G.Adj p.val.1 p.val.2), ext_upper ?_⟩
    intro u v huv
    rw [decode_adj _ huv]
    simp

private theorem decode_upperEdges (g : BitsGraph V) : decode (upperEdges g) = simple g := by
  apply ext_upper
  intro u v huv
  rw [decode_adj _ huv]
  exact Iff.rfl

end

/-- Averaging any observable on XOR graphs agrees with averaging it uniformly
over all labeled simple graphs. The order used for indexing pairs is local. -/
theorem expect_simple [Fintype V] [DecidableEq V] (f : SimpleGraph V → ℝ) :
    (𝔼 g : BitsGraph V, f (simple g)) = 𝔼 G : SimpleGraph V, f G := by
  let _ := (Fintype.equivFin V).linearOrder
  calc
    _ = 𝔼 g : BitsGraph V, f (decode (upperEdges g)) := by simp_rw [decode_upperEdges]
    _ = 𝔼 w, f (decode w) := expect_upperEdges (fun w => f (decode w))
    _ = _ := Fintype.expect_bijective _ decode_bijective _ f (fun _ => rfl)

end Ramsey
