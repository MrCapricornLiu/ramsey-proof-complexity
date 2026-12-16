module
public import Ramsey.CodeBounds

/-! # Dimension of the Boolean code by the weight 31 -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous



def bits (b : ℕ) := b / 21 + 5 * (b / 32) + 1

theorem weight (b : ℕ) :
    32 ^ b ≤ 2 ^ bits b * 31 ^ (b - b / 32) := by
  have h : 32 ^ b ≤ 2 ^ (b / 21 + 1) * 31 ^ b := by
    apply (Nat.pow_le_pow_iff_left (n := 21) (by decide)).mp
    calc
      (32 ^ b) ^ 21 = (32 ^ 21) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b]
      _ ≤ (2 * 31 ^ 21) ^ b := Nat.pow_le_pow_left (by norm_num) b
      _ = 2 ^ b * (31 ^ b) ^ 21 := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b]
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul 2]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine h.trans ?_
  calc
    _ = 2 ^ (b / 21 + 1) * (31 ^ (b / 32) * 31 ^ (b - b / 32)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : b / 32 ≤ b)]
    _ ≤ 2 ^ (b / 21 + 1) * ((2 ^ 5) ^ (b / 32) * 31 ^ (b - b / 32)) := by
      gcongr; norm_num
    _ = _ := by rw [← mul_assoc, ← pow_mul, ← pow_add, show b / 21 + 1 + 5 * (b / 32) = bits b by
                  unfold bits; omega]

variable {β : Type} [DecidableEq β]

theorem volume (u : Finset β) :
    (u.powerset.filter (fun s => s.card ≤ u.card / 32)).card ≤ 2 ^ bits u.card := by
  let A := u.powerset.filter (fun s => s.card ≤ u.card / 32)
  apply Nat.le_of_mul_le_mul_right (c := 31 ^ (u.card - u.card / 32)) _ (by positivity)
  calc
    A.card * 31 ^ (u.card - u.card / 32) = ∑ _s ∈ A, 31 ^ (u.card - u.card / 32) := by
      simp
    _ ≤ ∑ s ∈ A, 31 ^ (u \ s).card := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hsub, hcard⟩ := mem_filter.mp hs
      rw [card_sdiff_of_subset (mem_powerset.mp hsub)]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hcard _)
    _ ≤ ∑ s ∈ u.powerset, 31 ^ (u \ s).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = 32 ^ u.card := by
      simpa using (Finset.prod_add (fun _ => (1 : ℕ)) (fun _ => 31) u).symm
    _ ≤ 2 ^ bits u.card * 31 ^ (u.card - u.card / 32) :=
      weight _

theorem dimension (β F : Type) [Fintype β] [Field F] :
    Module.finrank F (rm (β := β) F (Fintype.card β / 32)) ≤ 2 ^ bits (Fintype.card β) := by
  let A := (univ : Finset β).powerset.filter (fun s => s.card ≤ Fintype.card β / 32)
  have h : rm (β := β) F (Fintype.card β / 32) = Submodule.span F ↑(A.image (bitMon F)) := by
    unfold rm
    congr 1
    ext g
    simp [A, eq_comm]
  rw [h]
  refine (finrank_span_finset_le_card (R := F) _).trans (card_image_le.trans ?_)
  simpa [A] using volume (univ : Finset β)

end Ramsey.Simultaneous
