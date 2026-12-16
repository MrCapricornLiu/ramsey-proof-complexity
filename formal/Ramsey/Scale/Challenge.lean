module
public import Ramsey.Simultaneous.Challenge

/-! # Near-matching exponents for one specified multipartite test -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
open Ramsey.Simultaneous


/-- Distance times the smallest link density, up to a factor of two. -/
def scale (b : ℕ) : ℕ := 2^(b - b/32 - b/8)

def exponent (b : ℕ) : ℝ := (scale b:ℝ) / (16*(b+1:ℝ))

def UpperGoal : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β],
    512 ≤ Fintype.card β → Fintype.card ι ≤ Fintype.card β ^ 2 →
    (𝔼 a : Sample ι (β → Bool) Unit, flag (¬ Pass (sampled (alwaysOn ι) a))) ≤
        Real.exp (-exponent (Fintype.card β))

def DegreeGoal : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β],
    512 ≤ Fintype.card β → Fintype.card ι ≤ Fintype.card β ^ 2 →
    (𝔼 a : Sample ι (β → Bool) Unit, flag (∃ (F : Type) (_ : Field F),
      ∃ D < threshold (Fintype.card β), PC (inputs (sampled (alwaysOn ι) a) F) D 1)) ≤
        Real.exp (-exponent (Fintype.card β))

def PrefixGoal : Prop :=
  ∀ (m a b B : ℕ) (e : Fin a ⊕ Fin b ≃ Fin m),
    512 ≤ b → 3*m ≤ b^2 → (3*m)*((3*m)*B) ≤ 2^a →
    ∀ (T : Type) [Fintype T] (U : T → Equiv.Perm (SimpleGraph (Vert m))),
      (𝔼 G, flag (∃ u, ¬ Common e (U u G))) ≤
        Fintype.card T * Real.exp (-exponent b) ^ (B*B)

/-- One realization fails even if the field could be chosen to make it pass. -/
def Fails {k b : ℕ} (G : Family (Fin k) (Vert b)) : Prop :=
  ∀ (F : Type) [Field F], ¬ ∀ S : Finset (Fin k), S.card ≤ b / 8 →
    Regular (rm F (b / 32)) G S

def LowerGoal : Prop :=
  ∀ b k : ℕ, 512 ≤ b → b / 8 ≤ k →
    Real.exp (-(5:ℝ)*scale b) ≤
      (𝔼 a : Sample (Fin k) (Vert b) Unit, flag (Fails (sampled (alwaysOn (Fin k)) a)))

/-- Flip one oriented bit per entry, no change for none. Every set of at most
n cross-edge flips can be encoded, in any order, with padding. -/
abbrev Place (b k : ℕ) := (Fin k × Vert b) × (Fin k × Vert b)

def changed {b k n : ℕ} (ed : Fin n → Option (Place b k))
    (a : Sample (Fin k) (Vert b) Unit) : Sample (Fin k) (Vert b) Unit :=
  fun i x => ((), fun j y => xor ((a i x).2 j y)
    (decide (Odd ((univ.filter (fun t => ed t = some ((i,x),(j,y)))).card))))

def RadiusGoal : Prop :=
  ∀ b k n : ℕ, 512 ≤ b → k ≤ b^2 → 256*b*(b+1)*n ≤ scale b →
    (𝔼 a : Sample (Fin k) (Vert b) Unit,
      flag (∃ ed : Fin n → Option (Place b k),
        ¬ Pass (sampled (alwaysOn (Fin k)) (changed ed a)))) ≤
          Real.exp (-(exponent b / 2))

end Ramsey.Scale
