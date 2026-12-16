module
public import Ramsey.Bridge

@[expose] public section
noncomputable section
open Ramsey Filter Topology
open scoped BigOperators Classical
namespace BinaryRamsey

theorem success_ge (m : ℕ) : 1 - Parity.risk m ≤ success (1 / 2^37) m := by
  unfold success
  rw [← expect_simple]
  have h : 1 - Parity.risk m = 𝔼 g : RG m, (1 - flag (¬Parity.Good g)) := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [h]
  apply Finset.expect_le_expect
  intro g _
  by_cases hg : Parity.Good g
  · rw [ite_eq_left (hard_of_good g hg)]
    simp [flag, hg]
  · simp [flag, hg]
    split <;> norm_num

theorem finite_bound : FiniteGoal := by
  intro m hm
  exact (sub_le_sub_left (Parity.risk_bound hm) _).trans (success_ge m)

theorem success_limit : Tendsto (success (1 / 2^37)) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun m => 1 - Parity.risk m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub Parity.risk_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds
    success_ge ?_
  intro m
  apply Finset.expect_le Finset.univ_nonempty
  intro G _
  split <;> norm_num

/-- The average-case problem in its original two-rule presentation. -/
theorem ramsey_dag : Goal := ⟨1 / 2^37, by positivity, success_limit⟩

end BinaryRamsey
