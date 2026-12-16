module
public import Ramsey.Definitions

@[expose] public section

/-! # A common Boolean matrix for the mixed space

A function vanishing on the allowed assignments is a sum of point masses
on the forbidden ones. For each low coordinate, place a squarefree monomial
on a single fiber and set it to zero elsewhere. These two families of
Boolean columns generate the mixed space over every field.
-/

noncomputable section
open Function
namespace Ramsey

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
variable {F : Type} [Field F]

/-- Extend by zero from a fiber of coordinate i. Resetting that coordinate
to the all-false string gives a canonical label for the fiber. -/
private def onFiber (i : ι) (a : ι → β → Bool) :
    ((β → Bool) → F) →ₗ[F] Arr ι (β → Bool) F where
  toFun u b := if update b i (fun _ => false) = a then u (b i) else 0
  map_add' u v := by funext b; by_cases h : update b i (fun _ => false) = a <;> simp [h]
  map_smul' c u := by funext b; by_cases h : update b i (fun _ => false) = a <;> simp [h]

private lemma onFiber_apply (i : ι) (a b : ι → β → Bool) (u : (β → Bool) → F) :
    onFiber i a u b = if update b i (fun _ => false) = a then u (b i) else 0 := rfl

private lemma onFiber_low (i : ι) (a : ι → β → Bool)
    {U : Submodule F ((β → Bool) → F)} {u : (β → Bool) → F} (hu : u ∈ U) :
    onFiber i a u ∈ low U i := by
  intro b
  by_cases h : update b i (fun _ => false) = a
  · simpa [onFiber_apply, h] using hu
  · simp [onFiber_apply, h]
    exact U.zero_mem

variable [DecidableEq β]

private lemma low_le_of_fibers (i : ι) {U : Submodule F ((β → Bool) → F)}
    {W : Submodule F (Arr ι (β → Bool) F)}
    (h : ∀ a, U ≤ W.comap (onFiber i a)) :
    low U i ≤ W := by
  intro f hf
  have he : ∑ a : ι → β → Bool, onFiber i a (fun v => f (update a i v)) = f := by
    funext b
    simp [Finset.sum_apply, onFiber_apply]
  rw [← he]
  exact W.sum_mem fun a _ => h a (hf a)

private def asField {X : Type} (F : Type) [Field F] (b : X → Bool) (x : X) : F :=
  if b x then 1 else 0

private def fiberMon (i : ι) (a : ι → β → Bool) (s : Finset β) :
    Arr ι (β → Bool) Bool :=
  fun b => decide (update b i (fun _ => false) = a ∧ ∀ j ∈ s, b i j = true)

private lemma asField_fiberMon (i : ι) (a : ι → β → Bool) (s : Finset β) :
    asField F (fiberMon i a s) = onFiber i a (bitMon F s) := by
  funext b
  by_cases h : update b i (fun _ => false) = a <;>
    simp [asField, fiberMon, onFiber_apply, h, bitMon, Finset.prod_ite_zero]

private lemma asField_point {X : Type} [DecidableEq X] (a : X) :
    asField F (fun b => decide (b = a)) = Pi.single a 1 := by
  funext b
  simp [asField, Pi.single_apply]

private def generators (P : (ι → β → Bool) → Prop) (J : Finset ι) (t : ℕ) :
    Set (Arr ι (β → Bool) Bool) :=
  {b | (∃ a, ¬P a ∧ b = fun x => decide (x = a)) ∨
       (∃ i ∈ J, ∃ a, ∃ s : Finset β, s.card ≤ t ∧ b = fiberMon i a s)}

private lemma span_generators (P : (ι → β → Bool) → Prop) (J : Finset ι) (t : ℕ) :
    Submodule.span F (asField F '' generators P J t) = vanish F P ⊔ lows (rm F t) J := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    rcases hb with ⟨a, ha, rfl⟩ | ⟨i, hi, a, s, hs, rfl⟩
    · apply Submodule.mem_sup_left
      intro x hx
      have hne : x ≠ a := by rintro rfl; exact ha hx
      simp [asField, hne]
    · rw [asField_fiberMon]
      apply Submodule.mem_sup_right
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (onFiber_low i a (Submodule.subset_span ⟨s, hs, rfl⟩)))
  · refine sup_le ?_ (iSup₂_le fun i hi => low_le_of_fibers i fun a => ?_)
    · intro f hf
      rw [← Finset.univ_sum_single f]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : P a
      · simp [hf a ha]
      have he : Pi.single a (f a) = f a • Pi.single a 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [he, ← asField_point]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, Or.inl ⟨a, ha, rfl⟩, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      exact Submodule.subset_span
        ⟨_, Or.inr ⟨i, hi, a, s, hs, rfl⟩, asField_fiberMon i a s⟩

/-- Use a common column index type by zeroing out every non-generator. -/
theorem mixed_matrix (G : Family ι (β → Bool)) (S J : Finset ι) (t : ℕ) :
    ∃ A : Matrix (ι → β → Bool) (Arr ι (β → Bool) Bool) Bool, ∀ (F : Type) [Field F],
      (A.map (fun b => if b then (1 : F) else 0)).rank =
        Module.finrank F ↥(vanish F (G.K S) ⊔ lows (rm F t) J) := by
  classical
  let D := generators (G.K S) J t
  let A : Matrix (ι → β → Bool) (Arr ι (β → Bool) Bool) Bool :=
    Matrix.of fun a b => if b ∈ D then b a else false
  refine ⟨A, ?_⟩
  intro F _
  let B := A.map (fun b => if b then (1 : F) else 0)
  have col (b) (hb : b ∈ D) : B.col b = asField F b := by
    funext a
    simp [B, A, hb, asField]
  have h : Submodule.span F (Set.range B.col) = Submodule.span F (asField F '' D) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, rfl⟩
      by_cases hb : b ∈ D
      · exact Submodule.subset_span ⟨b, hb, (col b hb).symm⟩
      · have hz : B.col b = 0 := by funext a; simp [B, A, hb]
        rw [hz]
        exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨b, col b hb⟩
  rw [Matrix.rank_eq_finrank_span_cols, h, span_generators]

end Ramsey
