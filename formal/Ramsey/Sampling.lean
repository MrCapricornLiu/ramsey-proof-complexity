module
public import Ramsey.Definitions

@[expose] public section
noncomputable section
namespace Ramsey
open scoped Classical BigOperators

variable {ι X Y Z : Type}

/-- The indicator of a failure event, with real-valued means. -/
def flag (p : Prop) : ℝ := if p then 1 else 0

/-- A row holds a vertex mark and one fair bit for each possible neighbor.
The two bits of a pair give an edge when they differ. -/
abbrev Mask (ι X Z : Type) := ι → X → Z
abbrev Row (ι X Y : Type) := Y × Mask ι X Bool
abbrev Sample (ι X Y : Type) := ι → X → Row ι X Y

def sampled (P : ι → Y → Prop) (a : Sample ι X Y) : Family ι X where
  K S x := (∀ i ∈ S, P i (a i (x i)).1) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (a i (x i)).2 j (x j) ≠ (a j (x j)).2 i (x i)
  empty _ := by simp
  shrink h hx := ⟨fun _ hi => hx.1 _ (h hi), fun _ hi _ hj => hx.2 _ (h hi) _ (h hj)⟩
  locality h hx := by
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rw [← h i hi]; exact hx.1 i hi
    · rw [← h i hi, ← h j hj]; exact hx.2 i hi j hj hij

/-- Intersect the active sets of colors in T with one more mark test. -/
def thin (G : Family ι X) (T : Finset ι) (D : Z → Prop) (w : Mask ι X Z) : Family ι X where
  K S x := G.K S x ∧ ∀ i ∈ S, i ∈ T → D (w i (x i))
  empty x := ⟨G.empty _, by simp⟩
  shrink h hx := ⟨G.shrink h hx.1, fun _ hi => hx.2 _ (h hi)⟩
  locality h hx := by
    refine ⟨G.locality h hx.1, fun i hi hiT => ?_⟩
    rw [← h i hi]
    exact hx.2 i hi hiT

def mark [DecidableEq ι] (P : ι → Y → Prop) (T : Finset ι) (D : Z → Prop)
    (i : ι) (yz : Y × Z) : Prop :=
  P i yz.1 ∧ (i ∈ T → D yz.2)

def half (b : Bool) : Prop := b = true

def core (z : Bool × Bool) : Prop := z = (true, true)

def rate [Fintype Y] (D : Y → Prop) : ℝ := 𝔼 y, flag (D y)

end Ramsey
