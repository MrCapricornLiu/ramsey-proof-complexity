module
public import Ramsey.Parity

@[expose] public section

/-! # Weighted dimension of low-degree Boolean functions

A squarefree monomial on a set `s` has weight `q ^ s.card`. When `0 ≤ q ≤ 1`,
every generator of degree at most `t` has weight at least `q ^ t`.
-/

noncomputable section
namespace Ramsey.Parity
open Finset

private theorem weighted_dimension (σ : Type) [Fintype σ] [DecidableEq σ]
    (t : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q ^ t * (Module.finrank K (V σ t) : ℝ) ≤ (1 + q) ^ Fintype.card σ := by
  classical
  let A := (univ : Finset σ).powerset.filter (fun s => s.card ≤ t)
  have hd : Module.finrank K (V σ t) ≤ A.card := by
    have h : V σ t = Submodule.span K ↑(A.image (bitMon K)) := by
      unfold V rm
      congr 1
      ext g
      simp [A, eq_comm]
    rw [h]
    exact (finrank_span_finset_le_card (R := K) _).trans card_image_le
  calc
    _ ≤ q ^ t * A.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (pow_nonneg hq _)
    _ = ∑ _s ∈ A, q ^ t := by simp [mul_comm]
    _ ≤ ∑ s ∈ A, q ^ s.card := by
      apply sum_le_sum
      intro s hs
      exact pow_le_pow_of_le_one hq hq' (mem_filter.mp hs).2
    _ ≤ ∑ s ∈ (univ : Finset σ).powerset, q ^ s.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hq _)
    _ = (1 + q) ^ Fintype.card σ := by
      simpa using (prod_one_add (f := fun _ : σ => q) univ).symm

/-- Exponential tail bound for the dimension of the degree-`t` space weighted by `z ^ t`. -/
theorem layer_tail (σ : Type) [Fintype σ] [DecidableEq σ] {t : ℕ} {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1 / 4) (ht : 8 * z * (Fintype.card σ : ℝ) ≤ t) :
    z ^ t * (Module.finrank K (V σ t) : ℝ) ≤ Real.exp (-(t : ℝ) / 4) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2))]
  have hsum : 1 + 2 * z ≤ Real.exp (2 * z) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ = (1 / 2 : ℝ) ^ t * ((2 * z) ^ t * (Module.finrank K (V σ t) : ℝ)) := by
      rw [← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * (2 * z) = z by ring]
    _ ≤ (1 / 2 : ℝ) ^ t * (1 + 2 * z) ^ Fintype.card σ := by
      exact mul_le_mul_of_nonneg_left (weighted_dimension σ t (by positivity) (by linarith))
        (by positivity)
    _ ≤ Real.exp (-(1 / 2)) ^ t * Real.exp (2 * z) ^ Fintype.card σ := by
      gcongr
    _ ≤ Real.exp (-(t : ℝ) / 4) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith

end Ramsey.Parity
