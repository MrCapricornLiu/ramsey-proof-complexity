module
public import Ramsey.Amplification
public import Ramsey.Robust

/-! # One test for all characteristics, with the choice of field inside the bad event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024

/-- One fixed part system, before any choice of field. -/
def Pass {ι β : Type} [DecidableEq ι] [Fintype β] (G : Family ι (β → Bool)) : Prop :=
  ∀ (F : Type) [Field F], ∀ S : Finset ι, S.card ≤ Fintype.card β / 8 →
    Regular (rm F (Fintype.card β / 32)) G S

def RegularGoal : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β],
    512 ≤ Fintype.card β → Fintype.card ι ≤ Fintype.card β ^ 2 →
    (𝔼 a : Sample ι (β → Bool) Unit, flag (¬ Pass (sampled (alwaysOn ι) a))) ≤
        Real.exp (-((2:ℝ)^(Fintype.card β / 8)))

def DegreeGoal : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β],
    512 ≤ Fintype.card β → Fintype.card ι ≤ Fintype.card β ^ 2 →
    (𝔼 a : Sample ι (β → Bool) Unit, flag (∃ (F : Type) (_ : Field F),
      ∃ D < threshold (Fintype.card β), PC (inputs (sampled (alwaysOn ι) a) F) D 1)) ≤
        Real.exp (-((2:ℝ)^(Fintype.card β / 8)))

/-- The same prefix family for every field and every representation of an undirected graph. -/
def Common {m a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (G : SimpleGraph (Vert m)) : Prop :=
  ∃ p : Positions m → Vert a, Injective p ∧
    ∀ g : RG m, simple g = G → ∀ (F : Type) [Field F], Tested F e p g

def PrefixGoal : Prop :=
  ∀ (m a b B : ℕ) (e : Fin a ⊕ Fin b ≃ Fin m),
    512 ≤ b → 3*m ≤ b^2 → (3*m)*((3*m)*B) ≤ 2^a →
    ∀ (T : Type) [Fintype T] (U : T → Equiv.Perm (SimpleGraph (Vert m))),
      (𝔼 G, flag (∃ u, ¬ Common e (U u G))) ≤
        Fintype.card T * Real.exp (-(2:ℝ)^(b/8)) ^ (B*B)

end Ramsey.Simultaneous
