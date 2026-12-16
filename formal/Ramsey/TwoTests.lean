module
public import Ramsey.Disjoint
public import Ramsey.Union

@[expose] public section

/-! # Two tests using disjoint sets of graph entries

The first test selects the indices to check in the second test. Outside one
exceptional event, at most `C` indices survive the first test. Their identities
may depend on all entries read by that test.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace Ramsey

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A function reading `D` from its first input and its complement from the
second has the same expectation on one graph and two independent graphs. -/
private theorem expect_separate (D : V → V → Prop) (f : BitsGraph V → BitsGraph V → ℝ)
    (hf : ∀ g h k, (∀ x y, D x y → g x y = h x y) →
      (∀ x y, ¬D x y → g x y = k x y) → f g g = f h k) :
    (𝔼 g, f g g) = 𝔼 g, 𝔼 h, f g h := by
  classical
  let exchange (p : BitsGraph V × BitsGraph V) : BitsGraph V × BitsGraph V :=
    (fun x y => if D x y then p.2 x y else p.1 x y,
     fun x y => if D x y then p.1 x y else p.2 x y)
  have hinv : Function.Involutive exchange := by
    intro p
    ext x y <;> by_cases hxy : D x y <;> simp [exchange, hxy]
  calc
    _ = 𝔼 p : BitsGraph V × BitsGraph V, f p.2 p.2 := by
      rw [← univ_product_univ, expect_product]
      exact (Fintype.expect_const (ι := BitsGraph V) (𝔼 g, f g g)).symm
    _ = _ := by
      rw [← expect_product', univ_product_univ]
      apply Fintype.expect_bijective exchange hinv.bijective
      intro p
      apply hf <;> intro x y hxy <;> simp [exchange, hxy]

/-- Bound the chance of a common failing index. The exceptional event at
index zero pays once, and each surviving index costs at most `δ` more. -/
theorem two_tests (D : V → V → Prop) (P Q : ℕ → BitsGraph V → Prop)
    {C : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ i g h, (∀ x y, D x y → g x y = h x y) → (P i g ↔ P i h))
    (hq : ∀ i g h, (∀ x y, ¬D x y → g x y = h x y) → (Q i g ↔ Q i h))
    (hp0 : (𝔼 g, flag (P 0 g)) ≤ δ)
    (hqi : ∀ i, (𝔼 g, flag (Q i g)) ≤ δ)
    (hc : ∀ g, ¬P 0 g → ∃ s : Finset ℕ, s.card ≤ C ∧ ∀ i, P i g → i ∈ s) :
    (𝔼 g, flag (∃ i, P i g ∧ Q i g)) ≤ (1 + (C : ℝ)) * δ := by
  calc
    _ = 𝔼 g, 𝔼 h, flag (∃ i, P i g ∧ Q i h) := by
      apply expect_separate D (fun g h => flag (∃ i, P i g ∧ Q i h))
      intro g h k hgh hgk
      exact congrArg flag (propext (exists_congr fun i =>
        and_congr (hp i g h hgh) (hq i g k hgk)))
    _ ≤ 𝔼 g, (flag (P 0 g) + C * δ) := by
      refine expect_le_expect fun g _ => ?_
      by_cases hg : P 0 g
      · rw [show flag (P 0 g) = 1 by simp [flag, hg]]
        refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg C) hδ))
        apply expect_le univ_nonempty
        intro h _
        unfold flag
        split <;> norm_num
      · obtain ⟨s, hs, hcover⟩ := hc g hg
        rw [show flag (P 0 g) = 0 by simp [flag, hg], zero_add]
        refine (flag_union_bound _ (fun i : s => Q i) ?_ (fun i => hqi i)).trans ?_
        · rintro h ⟨i, hi, hqi'⟩
          exact ⟨⟨i, hcover i hi⟩, hqi'⟩
        · rw [Fintype.card_coe]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hδ
    _ ≤ _ := by
      rw [expect_add_distrib, Fintype.expect_const, add_mul, one_mul]
      exact add_le_add_left hp0 _

end Ramsey
