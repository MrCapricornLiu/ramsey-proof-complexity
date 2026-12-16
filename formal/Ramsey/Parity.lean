module
public import Ramsey.Definitions

@[expose] public section
noncomputable section
namespace Ramsey.Parity

abbrev K := ZMod 2
abbrev Point (σ : Type) := σ → Bool
abbrev Func (σ : Type) := Point σ → K
abbrev Space (σ : Type) := Submodule K (Func σ)
abbrev V (σ : Type) (d : ℕ) : Space σ := rm K d

variable {σ : Type}

/-- The coordinate function on the Boolean cube. -/
def coord (z : σ) : Func σ := fun a => if a z then 1 else 0

/-- Closure at the next degree, starting from single-bit multiplication. -/
def Stable (I : Space σ) (D : ℕ) : Prop :=
  ∀ (k : ℕ), k < D → ∀ f ∈ V σ k, f ∈ I → ∀ z : σ, f * coord z ∈ I

/-- Boolean affine subspaces, including the empty set. -/
def triple (a b c : Point σ) : Point σ := fun z => xor (xor (a z) (b z)) (c z)

def Flat (L : Set (Point σ)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, triple a b c ∈ L

/-- The affine equations vanishing throughout the falsifying set. -/
def forms (L : Set (Point σ)) : Space σ :=
  V σ 1 ⊓ vanish K (ι := σ) (X := Bool) (fun a => a ∈ L)

/-- Product of k complementary factors from A. -/
inductive Approx (A : Space σ) : ℕ → Func σ → Prop
  | one : Approx A 0 1
  | more {k : ℕ} {P g : Func σ} (h : Approx A k P) (hg : g ∈ A) :
      Approx A (k+1) (P * (1+g))

/-- A semantic affine proof DAG with n nodes in topological order.
Larger falsity sets represent stronger lines. -/
structure Refutation (Initial : Set (Point σ) → Prop) (n : ℕ) where
  line : Fin n → Set (Point σ)
  flat : ∀ i, Flat (line i)
  rule : ∀ i, Initial (line i) ∨
    ∃ j k, j < i ∧ k < i ∧ line i ⊆ line j ∪ line k
  root : ∃ i, line i = Set.univ

/-- Each allowed initial line is implied by the vanishing of a short product
already in the obstruction space. -/
def Admissible (Initial : Set (Point σ) → Prop) (I : Space σ) (w : ℕ) : Prop :=
  ∀ L, Initial L → ∃ a ≤ w, ∃ Q ∈ I, Approx (forms L) a Q

end Ramsey.Parity
