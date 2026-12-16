module
public import Ramsey.Paper.Bounds

/-! # The finite and limiting statements for the article -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace BinaryRamsey.Paper

set_option synthInstance.maxSize 1024
open Ramsey Ramsey.Simultaneous Filter Topology


theorem finite : FiniteGoal := by
  intro m hm e
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := common_error hm e
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  by_cases hn : RamseyBad (Fin (3*m)) g
  · simp only [flag,hn,↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad _ _) = 0 from ite_eq_right hn,zero_add]
  apply flag_mono
  intro h
  by_contra ht
  apply h
  intro u
  have hc : Common e (reindex u (simple g)) := by_contra fun hh => ht ⟨u,hh⟩
  exact ⟨of_common hm (unsat_of_not_bad u g hn) hc,hc⟩


theorem asymptotic : LimitGoal := by
  let good := fun (m : ℕ) (G : SimpleGraph (Vertex m)) =>
    ∀ u : Equiv.Perm (Vertex m), event (reindex u G)
  let bad := fun m => 𝔼 G, flag (¬good m G)
  have h₀ : Tendsto bad atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    have hlim : Tendsto (fun m : ℕ => 2*(1/2:ℝ)^m) atTop (𝓝 0) := by
      simpa using hpow.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      Finset.expect_nonneg (fun _ _ => flag_nonnegative _)) ?_ hlim
    filter_upwards [eventually_ge_atTop (2^23:ℕ)] with m hm
    let e : Fin (m-m/8) ⊕ Fin (m/8) ≃ Fin m := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      omega)
    refine le_trans ?_ (finite m hm e)
    apply Finset.expect_le_expect
    intro G _
    apply flag_mono
    exact fun h h' => h (fun u => (h' u).1)
  have hs : success = fun m => 1 - bad m := by
    funext m
    calc
      success m = 𝔼 G, (1 - flag (¬good m G)) := by
        apply Finset.expect_congr rfl
        intro G _
        change flag (good m G) = _
        by_cases h : good m G <;> simp [flag,h]
      _ = _ := by rw [Finset.expect_sub_distrib,Fintype.expect_const]
  unfold LimitGoal
  rw [hs]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub h₀

end BinaryRamsey.Paper
