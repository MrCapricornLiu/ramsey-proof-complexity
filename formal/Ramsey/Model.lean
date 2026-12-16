module
public import Mathlib

@[expose] public section

/-! # Binary Ramsey formulas and unrestricted parity resolution

This file is self-contained apart from Mathlib. No implementation of the
lower bound occurs in its imports. A clause is a finite disjunction of
equations, a proof is indexed in topological order, and a proof node costs
one irrespective of the number of terms in its clause.
-/

noncomputable section
open scoped BigOperators Classical
namespace BinaryRamsey

abbrev Vertex (m : ℕ) := Fin m → Bool
abbrev Position (m : ℕ) := Fin (3 * m)
abbrev Variable (m : ℕ) := Option (Position m × Fin m)
abbrev Assignment (m : ℕ) := Variable m → Bool
abbrev Equation (m : ℕ) := Finset (Variable m) × Bool
abbrev Clause (m : ℕ) := Finset (Equation m)

variable {m : ℕ}

def bit (x : Bool) : ZMod 2 := if x then 1 else 0

def Holds (a : Assignment m) (e : Equation m) : Prop :=
  (∑ z ∈ e.1, bit (a z)) = bit e.2

def Sat (a : Assignment m) (C : Clause m) : Prop := ∃ e ∈ C, Holds a e

/-- Disallow position i taking the given label. -/
def mismatch (i : Position m) (x : Vertex m) : Clause m :=
  Finset.univ.image fun b => ({some (i,b)}, !(x b))

/-- none denotes the selector. An edge contributes y=1, a nonedge y=0.
A collision is forbidden with either selector value. -/
def clause (G : SimpleGraph (Vertex m)) (i j : Position m) (x y : Vertex m) :
    Clause m :=
  let C := mismatch i x ∪ mismatch j y
  if x = y then C else insert ({none}, decide (G.Adj x y)) C

def IsInput (G : SimpleGraph (Vertex m)) (C : Clause m) : Prop :=
  ∃ i j : Position m, i < j ∧ ∃ x y : Vertex m, C = clause G i j x y

def Unsat (G : SimpleGraph (Vertex m)) : Prop :=
  ¬ ∃ a : Assignment m, ∀ C, IsInput G C → Sat a C

/-- An unrestricted proof, including semantic weakening. The two premises of
resolution may be reused at any later nodes. No depth or width bound. -/
structure Refutation (G : SimpleGraph (Vertex m)) (n : ℕ) where
  line : Fin n → Clause m
  rule : ∀ i, IsInput G (line i) ∨
    (∃ j < i, ∀ a, Sat a (line j) → Sat a (line i)) ∨
    (∃ j k, j < i ∧ k < i ∧ ∃ (A B : Clause m) (f : Finset (Variable m)),
      line j = insert (f,false) A ∧ line k = insert (f,true) B ∧ line i = A ∪ B)
  root : ∃ i, line i = ∅

def Hard (c : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  Unsat G ∧ ∀ n, Refutation G n → (2:ℝ) ^ (c * (m:ℝ)^2) ≤ (n:ℝ)

def success (c : ℝ) (m : ℕ) : ℝ :=
  𝔼 G : SimpleGraph (Vertex m), if Hard c G then (1:ℝ) else 0

end BinaryRamsey
