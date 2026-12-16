module
public import Ramsey.Paper.Bounds

/-! # Comparator reference for the finite and limiting costs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace BinaryRamsey.Paper

set_option synthInstance.maxSize 1024
open Ramsey Ramsey.Simultaneous Filter Topology

/-
This control deliberately shares the structural results with the solution.
It does not import the module declaring the two theorems being compared.
-/
theorem finite : FiniteGoal := by
  intro m hm e
  have h := add_le_add
    (common_error hm e)
    (ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert]))
  rw [← expect_simple,←Finset.expect_add_distrib] at h
  rw [two_mul,← expect_simple]
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro g _
  by_cases hx : RamseyBad (Fin (3*m)) g
  · simp only [flag,hx,↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad _ _) = 0 from ite_eq_right hx,add_zero]
  refine flag_mono fun h => ?_
  by_contra! hn
  exact h fun u => ⟨of_common hm (unsat_of_not_bad u g hx) (hn u),hn u⟩

theorem asymptotic : LimitGoal := by
  have ht : Tendsto (fun m : ℕ => (1:ℝ) - 2*(1/2:ℝ)^m) atTop (𝓝 1) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (h.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2^23:ℕ)] with m hm
    let e : Fin (m-m/8) ⊕ Fin (m/8) ≃ Fin m := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      omega)
    apply le_trans (sub_le_sub_left (finite m hm e) 1)
    rw [sub_le_iff_le_add]
    unfold success
    rw [← Finset.expect_add_distrib]
    rw [← Fintype.expect_const (ι:=SimpleGraph (Vertex m)) (1:ℝ)]
    apply Finset.expect_le_expect
    intro G _
    by_cases h : ∀ u, event (reindex u G)
    · rw [show flag (∀ u, event (reindex u G)) = 1 from ite_eq_left h]
      exact le_add_of_nonneg_right (flag_nonnegative _)
    have hh : ¬∀ u, event (reindex u G) ∧ Common e (reindex u G) :=
      fun ht => h (fun u => (ht u).1)
    simp [flag,h,hh]
  apply Eventually.of_forall
  intro m
  exact Finset.expect_le Finset.univ_nonempty fun G _ => by unfold flag; split <;> norm_num

end BinaryRamsey.Paper
