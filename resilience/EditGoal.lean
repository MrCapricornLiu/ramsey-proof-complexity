module
public import Ramsey.Paper.Statement
public import Edits

/-! # Resilience under changing unordered vertex pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Ramsey
namespace BinaryRamsey.Paper

/-- The edited graph need not remain Ramsey. All costs concern refutations
that exist. Every relabeled graph has a representative matrix. -/
def afterEdits {m : ℕ} (ε : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  let δ := ε^2 / 256
  ∀ H : SimpleGraph (Vertex m), Edit ⌊((2:ℝ)^m)^(2-ε)⌋₊ G H →
    ∀ u : Equiv.Perm (Vertex m),
    (∀ n, Refutation (reindex u H) n →
      Real.exp ((δ/4096)^2/64 * (m:ℝ)^2) ≤ 2*(n:ℝ)) ∧
    (∃ g : RG m, simple g = reindex u H) ∧
    ∀ g : RG m, simple g = reindex u H →
      (∀ (F : Type) [Field F] (D : ℕ), PC (ramseyInputs (Positions m) F g) D 1 →
        δ/512 * (m:ℝ)^2 ≤ D) ∧
      (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n →
        Real.exp ((δ/4096)^2/64 * (m:ℝ)^2) ≤ 2*(n:ℝ))

def ResilienceGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ m : ℕ, 2^81 / ε^2 ≤ (m:ℝ) →
    (𝔼 G : SimpleGraph (Vertex m), flag (¬afterEdits ε G)) ≤ (1/2:ℝ)^m

end BinaryRamsey.Paper
