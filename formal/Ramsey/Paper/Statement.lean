module
public import Ramsey.Scale.Challenge

/-! # Exact targets for the two costs on the same random Ramsey graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace BinaryRamsey.Paper

set_option synthInstance.maxSize 1024
open Ramsey Ramsey.Simultaneous Filter Topology


/-- Both endpoints are explicit. The minimum must be attained. -/
def interval (lo hi : ℝ) (costs : Set ℕ) : Prop :=
  ∃ t, IsLeast costs t ∧ lo ≤ (t:ℝ) ∧ (t:ℝ) ≤ hi

def lengthBound (m : ℕ) (costs : Set ℕ) : Prop :=
  interval (Real.exp ((m:ℝ)^2 / 2^45)) (↑(3*2^(3*m*m+1)-1:ℕ)) costs

/-- The node costs use the two-rule model and its stronger two-premise
semantic model. The selector bit is among the variables in every model. -/
def event {m : ℕ} (G : SimpleGraph (Vertex m)) : Prop :=
  Unsat G ∧
  lengthBound m {n | Nonempty (Refutation G n)} ∧
  (∃ g : RG m, simple g = G) ∧
  ∀ g : RG m, simple g = G →
    lengthBound m {n | Nonempty (Parity.Refutation (Parity.leaf (Positions m) g) n)} ∧
    ∀ (F : Type) [Field F],
      interval (threshold (m/8)) (↑(3*m*m+1:ℕ))
        {d | PC (ramseyInputs (Positions m) F g) d 1}

/-- Fix the split before sampling G. The prefix family in Common may
depend on the numbering, but it is the same for all fields. -/
def FiniteGoal : Prop :=
  ∀ m : ℕ, 2^23 ≤ m → ∀ e : Fin (m-m/8) ⊕ Fin (m/8) ≃ Fin m,
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      event (reindex u G) ∧ Common e (reindex u G))) ≤ 2*(1/2:ℝ)^m

def success (m : ℕ) : ℝ :=
  𝔼 G : SimpleGraph (Vertex m), flag (∀ u : Equiv.Perm (Vertex m), event (reindex u G))

def LimitGoal : Prop := Tendsto success atTop (𝓝 1)

end BinaryRamsey.Paper
