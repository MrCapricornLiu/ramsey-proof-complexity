module
public import Ramsey.Parity

/-! # Statements for arbitrary CNFs in the article

A clause is a finite set of signed literals. A literal (z,v) is true when
the assignment sends z to v. The parity rules permit arbitrary linear
pivots, and the semantic version permits weakened input lines.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.CNF
open Parity (Point K Space Func)

variable {σ ι : Type}
abbrev Clause (σ : Type) := Finset (σ × Bool)
abbrev Line (σ : Type) := Finset (Finset σ × Bool)

def trueAt (x : Point σ) (C : Clause σ) : Prop :=
  ∃ l ∈ C, x l.1 = l.2

def satisfiable (B : ι → Clause σ) : Prop :=
  ∃ x, ∀ i, trueAt x (B i)

def falsity (C : Clause σ) : Func σ :=
  fun x => if trueAt x C then 0 else 1

def initial (B : ι → Clause σ) (L : Set (Point σ)) : Prop :=
  ∃ i, ∀ x ∈ L, ¬ trueAt x (B i)

def encode (C : Clause σ) : Line σ :=
  C.image (fun l => ({l.1}, l.2))

def holds (x : Point σ) (A : Line σ) : Prop :=
  ∃ e ∈ A, (∑ z ∈ e.1, Parity.coord z x) = (if e.2 then (1 : K) else 0)

def valid (B : ι → Clause σ) {n : ℕ} (line : Fin n → Line σ) (i : Fin n) : Prop :=
  (∃ a, line i = encode (B a)) ∨
  (∃ j < i, ∀ x, holds x (line j) → holds x (line i)) ∨
  (∃ j k, j < i ∧ k < i ∧ ∃ (C D : Line σ) (f : Finset σ),
    line j = insert (f,false) C ∧ line k = insert (f,true) D ∧ line i = C ∪ D)

def derives (B : ι → Clause σ) (n : ℕ) (C : Line σ) : Prop :=
  ∃ line : Fin n → Line σ, (∀ i, valid B line i) ∧ ∃ i, line i = C

/-- Exact node count in two-rule resolution, and soundness for semantic proofs. -/
def UpperGoal : Prop :=
  ∀ (σ ι : Type) [Fintype σ] (B : ι → Clause σ),
    (¬ satisfiable B → ∃ n, n + 1 = 3 * 2 ^ Fintype.card σ ∧ derives B n ∅) ∧
    (satisfiable B → ∀ n, ¬ Nonempty (Parity.Refutation (initial B) n))

/-- All initial-line conditions use clauses, including for a weakened input. -/
def AffineGoal : Prop :=
  ∀ (σ ι : Type) [Fintype σ] (B : ι → Clause σ) (t : ℕ) (z : ℝ) (I : Space σ),
    0 < t → (∀ i, (B i).card ≤ t) → Parity.Stable I (3*t+2) →
    (∀ i, falsity (B i) ∈ I) → 1 ∉ I →
    0 < z → z ≤ 1/4 → 8*z*(Fintype.card σ : ℝ) ≤ t →
    ∀ n, Parity.Refutation (initial B) n → Real.exp (z*t/2) ≤ 2*(n:ℝ)

end Ramsey.CNF
