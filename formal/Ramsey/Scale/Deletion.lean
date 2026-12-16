module
public import Ramsey.Glue

/-! # Total rank lost by omitting one group at a time -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale



variable {F V α : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [DecidableEq α]

/-- For two restrictions that agree on a detecting core, either
kernel covers the other restriction's additional rank. -/
theorem union_cost (R : Submodule F V) {M U W Z : Submodule F V}
    (hu : M ≤ U) (hw : W ≤ Z) (hg : U ⊓ W ≤ M) (hz : U ≤ Z) :
    qr R M + qr R Z ≤ qr R U + qr R W := by
  have h₁ : qr (R ⊓ U) M ≤ qr (R ⊓ U) W := by
    unfold qr
    apply sub_le_sub_left
    apply Nat.cast_le.mpr
    exact Submodule.finrank_mono (le_inf inf_le_left
      ((inf_le_inf_right W (inf_le_right : R ⊓ U ≤ U)).trans hg))
  have h₂ := h₁.trans (qr_mono W (inf_le_inf_left R hz))
  rw [qr_inf_eq_sub (inf_le_right.trans hu),qr_inf_eq_sub (inf_le_right.trans hw)] at h₂
  linarith

theorem omit_total (R M : Submodule F V) (D : Finset α → Submodule F V)
    (sub : ∀ A, M ≤ D A) (mono : Monotone D)
    (h : ∀ a A, a ∉ A → D {a} ⊓ D A ≤ M) (T : Finset α) :
    (T.card:ℝ) * qr R M + qr R (D T) ≤ qr R M + ∑ a ∈ T, qr R (D {a}) := by
  induction T using Finset.induction_on with
  | empty => simpa using qr_antitone R (sub ∅)
  | @insert a A ha ih =>
    have hd := union_cost R (sub {a}) (mono (subset_insert a A)) (h a A ha)
      (mono (singleton_subset_iff.mpr (mem_insert_self a A)))
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,sum_insert ha]
    linarith

end Ramsey.Scale
