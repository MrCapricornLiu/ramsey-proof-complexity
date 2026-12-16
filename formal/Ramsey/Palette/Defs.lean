module
public import Ramsey.Evaluate

@[expose] public section
/-! # Injective colour assignments over a separating partition -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [Field F]

/-- Each fibre is a uniqueness set for the code. -/
def Rich (σ : X → C) (U : Submodule F (X → F)) : Prop :=
  ∀ c : C, ∀ f ∈ U, (∀ x, σ x = c → f x = 0) → f = 0

/-- Only colours from R can be used and no colour can occur twice. -/
def board (σ : X → C) (R : Finset C) : Family ι X where
  K S x := (∀ j ∈ S, σ (x j) ∈ R) ∧ Set.InjOn (σ ∘ x) ↑S
  empty _ := ⟨by simp, by simp⟩
  shrink h hx := by
    exact ⟨fun j hj => hx.1 j (h hj), hx.2.mono h⟩
  locality h hx := by
    refine ⟨fun j hj => by rw [← h j hj]; exact hx.1 j hj, ?_⟩
    intro i hi j hj he
    exact hx.2 hi hj (by simpa only [comp_apply, h i hi, h j hj] using he)

end Ramsey.Palette
