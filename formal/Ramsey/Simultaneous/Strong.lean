module
public import Ramsey.Simultaneous.Challenge

/-! # Improved tail with the same quantifier order -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024


def StrongRegularGoal : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β],
    512 ≤ Fintype.card β → Fintype.card ι ≤ Fintype.card β ^ 2 →
    (𝔼 a : Sample ι (β → Bool) Unit, flag (¬ Pass (sampled (alwaysOn ι) a))) ≤
        Real.exp (-((2:ℝ)^(Fintype.card β / 2)))

def StrongDegreeGoal : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β],
    512 ≤ Fintype.card β → Fintype.card ι ≤ Fintype.card β ^ 2 →
    (𝔼 a : Sample ι (β → Bool) Unit, flag (∃ (F : Type) (_ : Field F),
      ∃ D < threshold (Fintype.card β), PC (inputs (sampled (alwaysOn ι) a) F) D 1)) ≤
        Real.exp (-((2:ℝ)^(Fintype.card β / 2)))

def StrongPrefixGoal : Prop :=
  ∀ (m a b B : ℕ) (e : Fin a ⊕ Fin b ≃ Fin m),
    512 ≤ b → 3*m ≤ b^2 → (3*m)*((3*m)*B) ≤ 2^a →
    ∀ (T : Type) [Fintype T] (U : T → Equiv.Perm (SimpleGraph (Vert m))),
      (𝔼 G, flag (∃ u, ¬ Common e (U u G))) ≤
        Fintype.card T * Real.exp (-(2:ℝ)^(b/2)) ^ (B*B)

end Ramsey.Simultaneous
