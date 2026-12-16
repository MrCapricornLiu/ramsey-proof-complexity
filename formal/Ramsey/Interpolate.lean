module
public import Ramsey.Definitions

@[expose] public section

noncomputable section
namespace Ramsey

/-- If restriction to `T` is injective on a linear code, a subset of `T` of size at
most the dimension suffices to recover every coordinate by linear interpolation. -/
theorem interpolation {F X : Type} [Field F] [Fintype X] [DecidableEq X]
    {U : Submodule F (X → F)} {T : Finset X}
    (h : ∀ f ∈ U, (∀ x ∈ T, f x = 0) → f = 0) :
    ∃ A : Finset X, A ⊆ T ∧ A.card ≤ Module.finrank F U ∧
      ∃ c : X → X → F, ∀ f ∈ U, ∀ x, f x = ∑ y ∈ A, c x y * f y := by
  classical
  let ev : X → U →ₗ[F] F := fun x => (LinearMap.proj x).comp U.subtype
  -- Evaluations on T separate the vectors of U, hence span the dual.
  have hT : Submodule.span F (ev '' (T : Set X)) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    by_contra! hzero
    exact hf (Subtype.ext (h f f.property fun x hx => hzero (ev x) ⟨x, hx, rfl⟩))
  obtain ⟨s, hs, -, hspan, hlin⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F ev) (Set.empty_subset (T : Set X))
  refine ⟨s.toFinset, Set.toFinset_subset.mpr hs, ?_, ?_⟩
  · rw [Set.toFinset_card, ← Subspace.dual_finrank_eq]
    exact LinearIndependent.fintype_card_le_finrank hlin
  · have repr (x : X) : ∃ c : X → F, ∑ y ∈ s.toFinset, c y • ev y = ev x := by
      apply (Submodule.mem_span_image_finset_iff_exists_fun' F).mp
      rw [Set.coe_toFinset]
      apply Submodule.span_le.mpr hspan
      rw [hT]
      exact Submodule.mem_top
    choose c hc using repr
    refine ⟨c, fun f hf x => ?_⟩
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using!
      (LinearMap.congr_fun (hc x) ⟨f, hf⟩).symm

end Ramsey
