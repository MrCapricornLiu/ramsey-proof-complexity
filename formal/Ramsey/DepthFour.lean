module
public import Ramsey.Common
public import Ramsey.Simulation

@[expose] public section

/-! # Binary semantic sums of products of bounded-degree factors

The product of degree-w Boolean functions is the indicator that all
their complements vanish, equivalently that their linear span vanishes.
One list of s top products may be shared across every line.  Thus the
measure also counts distinct products rather than occurrences.
-/
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type}

/-- Indicator that every member of A vanishes. -/
def zeroTest (A : Space σ) : Func σ :=
  fun x => if ∀ g ∈ A, g x = 0 then 1 else 0

/-- Lines represent equations h = 0. A semantic inference requires
that every point where the new equation fails falsifies a premise. -/
structure DepthFour (Initial : Set (Point σ) → Prop) (w s n : ℕ) where
  atom : Fin s → Space σ
  bound : ∀ i, atom i ≤ V σ w
  line : Fin n → Func σ
  shape : ∀ i, line i ∈ Submodule.span K (Set.range fun j => zeroTest (atom j))
  rule : ∀ i, Initial {x | line i x ≠ 0} ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line k x ≠ 0
  root : ∃ i, line i = 1

/-- Every top product of bounded-degree factors has a representation
by a zero test with no increase in the number of terms. -/
theorem product_test {ι : Type} (S : Finset ι) (p : ι → Func σ) {w : ℕ}
    (hp : ∀ i ∈ S, p i ∈ V σ w) :
    ∃ A ≤ V σ w, zeroTest A = ∏ i ∈ S, p i := by
  let A := Submodule.span K ((fun i => 1 - p i) '' (S : Set ι))
  refine ⟨A, Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact Submodule.sub_mem _ (one_V σ w) (hp i hi)
  funext x
  rw [zeroTest, Finset.prod_apply]
  by_cases h : ∀ i ∈ S, p i x = 1
  · have he : ∀ g ∈ A, g x = 0 := by
      intro g hg
      refine Submodule.span_induction (p := fun f _ => f x = 0) ?_ rfl ?_ ?_ hg
      · rintro _ ⟨i,hi,rfl⟩
        simp [h i hi]
      · intro a b _ _ ha hb
        simp [ha,hb]
      · intro c a _ ha
        simp [ha]
    rw [ite_eq_left he, Finset.prod_eq_one h]
  · push Not at h
    obtain ⟨i,hi,hne⟩ := h
    have hh : ¬∀ g ∈ A, g x = 0 := by
      intro he
      have hx := he (1-p i) (Submodule.subset_span ⟨i,hi,rfl⟩)
      exact hne (sub_eq_zero.mp hx).symm
    rw [ite_eq_right hh, Finset.prod_eq_zero hi]
    exact (show ∀ y : K, y ≠ 1 → y = 0 by decide) _ hne

end Ramsey.Parity
