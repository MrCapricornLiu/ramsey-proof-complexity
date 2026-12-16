module
public import Ramsey.Simultaneous.Strong
public import Ramsey.Simultaneous.Induction
public import Ramsey.Simultaneous.Numbers

/-! # A field chosen after the graph and the proof after the field -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024


theorem controls (ι β F : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    [Field F] (hb : 512 ≤ Fintype.card β) :
    Controls ι (rm (β := β) F (Fintype.card β / 32))
      (2*2^(Fintype.card β - Fintype.card β / 32 - 1))
      (2^bits (Fintype.card β)) ((2^Fintype.card β)^Fintype.card ι) := by
  rw [← pow_succ',show Fintype.card β - Fintype.card β / 32 - 1 + 1 =
    Fintype.card β - Fintype.card β / 32 by omega]
  exact { rm_controls ι β F with
    lpos := one_le_pow₀ (by norm_num)
    dim := by exact_mod_cast dimension β F }

theorem strong_regular : StrongRegularGoal := by
  intro ι β _ _ _ _ hb hk
  have h := all (fun F _ => controls ι β F hb) (Fintype.card β / 8)
  refine le_trans ?_ (numeric hb hk)
  simpa only [Pass,count,revised,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem strong_degree : StrongDegreeGoal := by
  intro ι β _ _ _ _ hb hk
  apply le_trans _ (strong_regular ι β hb hk)
  refine expect_le_expect fun a _ => flag_mono ?_
  rintro ⟨F,_,D,hd,hpc⟩ hr
  exact no_pc_of_regular (r := Fintype.card β / 8) (t := Fintype.card β / 32)
    (by omega) hd (hr F) hpc

theorem weaken (b : ℕ) : Real.exp (-(2:ℝ)^(b/2)) ≤ Real.exp (-(2:ℝ)^(b/8)) :=
  Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem regular_solution : RegularGoal := by
  intro ι β _ _ _ _ hb hk
  exact (strong_regular ι β hb hk).trans (weaken _)

theorem degree_solution : DegreeGoal := by
  intro ι β _ _ _ _ hb hk
  exact (strong_degree ι β hb hk).trans (weaken _)

end Ramsey.Simultaneous
