module
public import Ramsey.Model

@[expose] public section
open Filter Topology
namespace BinaryRamsey

/-- Original average-case question, with a single absolute constant. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (success c) atTop (𝓝 1)

/-- Fully quantified finite version. The division and exponent base are real. -/
def FiniteGoal : Prop :=
  ∀ m : ℕ, 2^19 ≤ m → 1 - 2 * (1/2:ℝ)^m ≤ success (1 / 2^37) m

end BinaryRamsey
