module
public import Mathlib

@[expose] public section

/-! # Block functions, clique constraints, and the degree filtration
All spaces are subspaces of functions on *full* assignments. Coordinates
outside a color set are free parameters. -/

noncomputable section
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]

abbrev Arr (ι X F : Type) := (ι → X) → F

/-- Functions whose every i-section is a codeword of U. -/
def low (U : Submodule F (X → F)) (i : ι) : Submodule F (Arr ι X F) where
  carrier := {f | ∀ a : ι → X, (fun v => f (update a i v)) ∈ U}
  add_mem' := fun hf hg a => U.add_mem (hf a) (hg a)
  zero_mem' := fun _ => U.zero_mem
  smul_mem' := fun c _ hf a => U.smul_mem c (hf a)

/-- The sum of the low spaces over J. -/
def lows (U : Submodule F (X → F)) (J : Finset ι) : Submodule F (Arr ι X F) :=
  ⨆ i ∈ J, low U i

/-- A full array satisfying the low condition outside S. -/
def boxSpace (U : Submodule F (X → F)) (S : Finset ι) : Submodule F (Arr ι X F) :=
  ⨅ i ∉ S, low U i

/-- Functions vanishing on a predicate. -/
def vanish (F : Type) [Field F] (P : (ι → X) → Prop) : Submodule F (Arr ι X F) where
  carrier := {f | ∀ a, P a → f a = 0}
  add_mem' := fun hf hg a ha => by simp [hf a ha, hg a ha]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hf a ha => by simp [hf a ha]

/-- Coordinate filtration. -/
def widthSpace (U : Submodule F (X → F)) (q : ℕ) : Submodule F (Arr ι X F) :=
  ⨆ S : Finset ι, ⨆ (_ : S.card ≤ q), boxSpace U S

/-- Every clique on T restricts to a clique on S ⊆ T.
Membership in K S may only depend on S. -/
structure Family (ι X : Type) where
  K : Finset ι → (ι → X) → Prop
  empty : ∀ a, K ∅ a
  shrink : ∀ {S T : Finset ι} {a}, S ⊆ T → K T a → K S a
  locality : ∀ {S : Finset ι} {a b}, (∀ i ∈ S, a i = b i) → K S a → K S b

def idealSpace (U : Submodule F (X → F)) (G : Family ι X) (q : ℕ) :
    Submodule F (Arr ι X F) :=
  ⨆ S : Finset ι, ⨆ (_ : S.card ≤ q), vanish F (G.K S) ⊓ boxSpace U S

/-- Injection with possibly only some of the remaining colors counted low. -/
def Detects (U : Submodule F (X → F)) (G : Family ι X) (S : Finset ι)
    (i : ι) (J : Finset ι) : Prop :=
  low U i ⊓ (vanish F (G.K S) ⊔ lows U J) ≤
    vanish F (G.K (S.erase i)) ⊔ lows U J

def Regular (U : Submodule F (X → F)) (G : Family ι X) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ J ⊆ S.erase i, Detects U G S i J

/-- Squarefree monomial on the Boolean cube. -/
def bitMon {β : Type} (F : Type) [Field F] (s : Finset β) (x : β → Bool) : F :=
  ∏ j ∈ s, if x j then (1 : F) else 0

def rm {β : Type} (F : Type) [Field F] (t : ℕ) : Submodule F ((β → Bool) → F) :=
  Submodule.span F {u | ∃ s : Finset β, s.card ≤ t ∧ u = bitMon F s}

end Ramsey
