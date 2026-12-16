module
public import Ramsey.Definitions

@[expose] public section

/-! # Relative rank of subspaces

We measure the dimension of the image of `R` in the quotient by `M`.
Real values allow these ranks to be averaged directly.
-/

noncomputable section
namespace Ramsey

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Relative rank of `R` modulo `M`. -/
def qr (R M : Submodule F V) : ℝ :=
  (Module.finrank F R : ℝ) - (Module.finrank F ↥(R ⊓ M) : ℝ)

theorem qr_le_finrank (R M : Submodule F V) : qr R M ≤ Module.finrank F R :=
  sub_le_self _ (Nat.cast_nonneg _)

theorem qr_eq_zero_of_le {R M : Submodule F V} (h : R ≤ M) : qr R M = 0 := by
  rw [qr, inf_eq_left.mpr h, sub_self]

/-- Rank left after imposing an intermediate constraint. -/
theorem qr_inf_eq_sub {R M N : Submodule F V} (h : R ⊓ N ≤ M) :
    qr (R ⊓ M) N = qr R N - qr R M := by
  unfold qr
  rw [inf_right_comm R M N, inf_eq_left.mpr h, sub_sub_sub_cancel_left]

variable [FiniteDimensional F V]

theorem qr_nonneg (R M : Submodule F V) : 0 ≤ qr R M :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left))

theorem one_le_qr_of_not_le {R M : Submodule F V} (h : ¬ R ≤ M) : 1 ≤ qr R M := by
  rw [qr, le_sub_iff_add_le, add_comm]
  exact_mod_cast Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr h))

theorem qr_antitone (R : Submodule F V) {M N : Submodule F V} (h : M ≤ N) :
    qr R N ≤ qr R M :=
  sub_le_sub_left (Nat.cast_le.mpr (Submodule.finrank_mono (inf_le_inf_left R h))) _

/-- Rank-nullity applied to the restriction of `L` to `R`. -/
theorem qr_ker (R : Submodule F V) {W : Type} [AddCommGroup W] [Module F W]
    (L : V →ₗ[F] W) : qr R (LinearMap.ker L) = Module.finrank F (R.map L) := by
  have h := (L.comp R.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← R.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  rw [qr, ← h, Nat.cast_add, add_sub_cancel_right]

theorem qr_eq_finrank_map_mkQ (R M : Submodule F V) :
    qr R M = Module.finrank F (R.map M.mkQ) := by
  simpa only [Submodule.ker_mkQ] using qr_ker R M.mkQ

theorem qr_comap (R M : Submodule F V) (L : V →ₗ[F] V) :
    qr R (M.comap L) = qr (R.map L) M := by
  rw [qr_eq_finrank_map_mkQ (R.map L) M, ← Submodule.map_comp L M.mkQ R]
  simpa only [LinearMap.ker_comp, Submodule.ker_mkQ] using qr_ker R (M.mkQ.comp L)

theorem qr_mono {R S : Submodule F V} (M : Submodule F V) (h : R ≤ S) :
    qr R M ≤ qr S M := by
  rw [qr_eq_finrank_map_mkQ, qr_eq_finrank_map_mkQ]
  exact Nat.cast_le.mpr (Submodule.finrank_mono (Submodule.map_mono h))

theorem qr_inf_le (R M N : Submodule F V) : qr R (M ⊓ N) ≤ qr R M + qr R N := by
  have h : qr R (M ⊓ N) = qr R M + qr (R ⊓ M) N := by
    unfold qr
    rw [← inf_assoc, sub_add_sub_cancel]
  rw [h]
  exact add_le_add_right (qr_mono N inf_le_left) _

/-- A collection of restrictions detecting every vector of `R` modulo `N`
has total image dimension at least the relative rank modulo `N`. -/
theorem qr_le_sum {α : Type*} {R N : Submodule F V} (s : Finset α)
    (M : α → Submodule F V) (h : R ⊓ (⨅ i ∈ s, M i) ≤ N) :
    qr R N ≤ ∑ i ∈ s, qr R (M i) := by
  classical
  calc
    qr R N ≤ qr R (⨅ i ∈ s, M i) :=
      sub_le_sub_left (Nat.cast_le.mpr (Submodule.finrank_mono (le_inf inf_le_left h))) _
    _ ≤ ∑ i ∈ s, qr R (M i) := by
      clear h
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, qr_eq_zero_of_le]
        exact le_iInf₂ (by simp)
      | insert i s hi ih =>
        rw [Finset.iInf_insert, Finset.sum_insert hi]
        exact (qr_inf_le _ _ _).trans (add_le_add_right ih _)

end Ramsey
