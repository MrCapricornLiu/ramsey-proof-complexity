module
public import Ramsey.GraphModel

@[expose] public section

/-! # Independence of functions of disjoint matrix entries -/

noncomputable section
open Finset
open scoped BigOperators
namespace Ramsey

variable {V R : Type} [Fintype V] [DecidableEq V]

/-- Exchange the entries in `D` between two independent copies of the matrix.
Only the first factor reads these entries. -/
private theorem expect_split (D : V → V → Prop) (f h : BitsGraph V → ℝ)
    (hf : ∀ g g', (∀ x y, D x y → g x y = g' x y) → f g = f g')
    (hh : ∀ g g', (∀ x y, ¬ D x y → g x y = g' x y) → h g = h g') :
    (𝔼 g, f g * h g) = (𝔼 g, f g) * (𝔼 g, h g) := by
  classical
  let exchange (p : BitsGraph V × BitsGraph V) : BitsGraph V × BitsGraph V :=
    (fun x y => if D x y then p.2 x y else p.1 x y,
     fun x y => if D x y then p.1 x y else p.2 x y)
  have hinv : Function.Involutive exchange := by
    intro p
    ext x y <;> by_cases hxy : D x y <;> simp [exchange, hxy]
  rw [Fintype.expect_mul_expect, ← expect_product', univ_product_univ]
  calc
    _ = 𝔼 p : BitsGraph V × BitsGraph V, f p.2 * h p.2 := by
      rw [← univ_product_univ, expect_product]
      exact (Fintype.expect_const (ι := BitsGraph V) (𝔼 g, f g * h g)).symm
    _ = _ := by
      apply Fintype.expect_bijective exchange hinv.bijective
      intro p
      apply congrArg₂ (· * ·)
      · apply hf
        intro x y hxy
        simp [exchange, hxy]
      · apply hh
        intro x y hxy
        simp [exchange, hxy]

/-- Under the uniform law on bit matrices, the expectation of a product
factors if the functions read pairwise disjoint sets of ordered entries. -/
theorem expect_prod_disjoint [Fintype R] (D : R → V → V → Prop)
    (f : R → BitsGraph V → ℝ)
    (hd : ∀ r s x y, D r x y → D s x y → r = s)
    (hloc : ∀ r g h, (∀ x y, D r x y → g x y = h x y) → f r g = f r h) :
    (𝔼 g : BitsGraph V, ∏ r : R, f r g) = ∏ r : R, 𝔼 g : BitsGraph V, f r g := by
  classical
  suffices ∀ T : Finset R, (𝔼 g, ∏ r ∈ T, f r g) = ∏ r ∈ T, 𝔼 g, f r g from this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert r T hr ih =>
    simp_rw [prod_insert hr]
    rw [← ih]
    apply expect_split (D r) (f r) (fun g => ∏ s ∈ T, f s g) (hloc r)
    intro g h hagree
    refine prod_congr rfl fun s hs => hloc s g h ?_
    intro x y hxy
    exact hagree x y (fun h' => hr ((hd s r x y hxy h') ▸ hs))

end Ramsey
