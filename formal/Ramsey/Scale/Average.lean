module
public import Ramsey.Scale.Glue

/-! # Fractional covering for rank modulo the mixed constraints -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {b : ℕ} (G : Family ι X) (S J : Finset ι) (i : ι) (U : Submodule F (X → F))
    (m : Mask ι X (Mark b))

variable [Fintype ι] [Fintype X]

def factor (b : ℕ) : ℝ := ((b:ℝ)*2) / (b-1:ℝ)

theorem cut_cost (R : Submodule F (Arr ι X F)) {N : ℝ}
    (hN : (Module.finrank F (Arr ι X F) : ℝ) ≤ N) (hb : 2 ≤ b) :
    ((b:ℝ)-1) * qr R (mix U G S J) ≤
      (∑ a : Fin b, ∑ u : Bool,
        qr R (mix U (thin G {i} half (fun j x => bit a u (m j x))) S J)) +
      flag (¬ Detects U (thin G {i} base m) S i (J.erase i)) * (((b:ℝ)-1)*N) := by
  by_cases hc : Detects U (thin G {i} base m) S i (J.erase i)
  · have hs : ∀ A, mix U G S J ≤ part G S J i U m (survives A) :=
      fun _ => mix_le U (fun _ ha => ha.1) (Subset.refl _)
    have h := omit_total R _ _ hs (fun _ _ hz => group_mono G S J i U m hz)
      (disjoint_groups G S J i U m hc) univ
    rw [card_univ,Fintype.card_fin] at h
    rw [show flag (¬ Detects U (thin G {i} base m) S i (J.erase i)) = 0 from
      ite_eq_right (not_not.mpr hc),zero_mul,add_zero]
    apply le_trans _ (sum_le_sum (s:=univ) (f:=fun a : Fin b =>
      qr R (part G S J i U m (survives {a}))) ?_)
    · linarith only [h,qr_nonneg R (part G S J i U m (survives univ))]
    · intro a _
      rw [Fintype.sum_bool]
      exact (qr_antitone R (halves G S J i U m hc a)).trans (qr_inf_le _ _ _)
  · rw [show flag (¬ Detects U (thin G {i} base m) S i (J.erase i)) = 1 from
      ite_eq_left hc,one_mul]
    have h : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    exact (mul_le_mul_of_nonneg_left (qr_cap R _ hN) (sub_nonneg.mpr h)).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => qr_nonneg _ _))

variable [DecidableEq X]

theorem averaged (R : Submodule F (Arr ι X F)) {N : ℝ}
    (hN : (Module.finrank F (Arr ι X F) : ℝ) ≤ N) (hb : 2 ≤ b) :
    qr R (mix U G S J) ≤
      factor b * (𝔼 w : Mask ι X Bool, qr R (mix U (thin G {i} half w) S J)) +
      (𝔼 m : Mask ι X (Mark b), flag (¬ Detects U (thin G {i} base m) S i (J.erase i))) * N := by
  have h := le_expect univ_nonempty (fun m _ => cut_cost G S J i U m R hN hb)
  rw [expect_add_distrib, ← expect_mul, expect_halves b
    (fun w => qr R (mix U (thin G {i} half w) S J))] at h
  have hp : 0 < (b:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < b by omega))
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add,← mul_assoc _ (factor b), factor, mul_div_cancel₀ _ hp.ne']
  exact h.trans (le_of_eq (by ring))

end Ramsey.Scale
