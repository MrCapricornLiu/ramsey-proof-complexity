module
public import Ramsey.RamseyFormula

@[expose] public section

/-! # Boolean semantics of the binary Ramsey formula
A Boolean assignment specifies one vertex per position and a common edge bit.
The selector imposes this bit only on distinct vertices. Repeated vertices
are forbidden for either value of the bit.
-/

noncomputable section
open MvPolynomial
namespace Ramsey

variable {σ ι α F : Type} [Field F]

/-- Evaluate a polynomial at a Boolean assignment, using zero and one in the field. -/
def booleanEval (p : MvPolynomial σ F) (a : σ → Bool) : F :=
  MvPolynomial.eval (fun z => if a z then (1 : F) else 0) p

theorem booleanEval_mul (p q : MvPolynomial σ F) (a : σ → Bool) :
    booleanEval (p * q) a = booleanEval p a * booleanEval q a :=
  map_mul (MvPolynomial.eval _) p q

variable [Fintype α]

theorem booleanEval_labelTest (i : ι) (x : α → Bool) (a : Var ι α → Bool) :
    booleanEval (labelTest (F := F) i x) a =
      if (fun b => a (some (i, b))) = x then 1 else 0 := by
  rw [booleanEval, labelTest, map_prod]
  calc
    _ = ∏ b, if a (some (i, b)) = x b then (1 : F) else 0 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      cases x b <;> cases ha : a (some (i, b)) <;> simp [ha]
    _ = _ := by simp [Fintype.prod_ite_zero, funext_iff]

theorem booleanEval_selector (g : BitsGraph (α → Bool)) (x y : α → Bool)
    (a : Var ι α → Bool) :
    booleanEval (selector (F := F) g x y) a =
      if x = y ∨ edge g x y ≠ a none then 1 else 0 := by
  by_cases hxy : x = y
  · simp [booleanEval, selector, hxy]
  · cases hg : edge g x y <;> cases ha : a none <;>
      simp [booleanEval, selector, hxy, hg, ha]

/-- A clause is falsified exactly when both labels match and either the two
vertices coincide or their edge has the wrong color. -/
theorem booleanEval_ramseyInput (g : BitsGraph (α → Bool)) (i j : ι)
    (x y : α → Bool) (a : Var ι α → Bool) :
    booleanEval (ramseyInput (F := F) g i j x y) a =
      if (fun b => a (some (i, b))) = x ∧ (fun b => a (some (j, b))) = y ∧
          (x = y ∨ edge g x y ≠ a none) then 1 else 0 := by
  rw [ramseyInput, booleanEval_mul, booleanEval_mul, booleanEval_labelTest,
    booleanEval_labelTest, booleanEval_selector]
  by_cases hx : (fun b => a (some (i, b))) = x <;>
    by_cases hy : (fun b => a (some (j, b))) = y <;> simp [hx, hy]

/-- The input equations say precisely that the tuple in this assignment
is injective and all its edges have the color stored at `none`. -/
theorem ramsey_satisfies_iff (F : Type) [Field F] (g : BitsGraph (α → Bool))
    (a : Var ι α → Bool) :
    (∀ p ∈ ramseyInputs ι F g, booleanEval p a = 0) ↔
      MonoTuple g (fun i b => a (some (i, b))) (a none) := by
  let v := fun i b => a (some (i, b))
  constructor
  · intro h
    have hpair (i j : ι) (hij : i ≠ j) :
        v i ≠ v j ∧ edge g (v i) (v j) = a none := by
      have hp := h _ ⟨i, j, hij, v i, v j, rfl⟩
      simpa [booleanEval_ramseyInput, v, not_or] using hp
    constructor
    · intro i j he
      by_contra hij
      exact (hpair i j hij).1 he
    · exact fun i j hij => (hpair i j hij).2
  · rintro ⟨hinj, hcolor⟩ _ ⟨i, j, hij, x, y, rfl⟩
    rw [booleanEval_ramseyInput, ite_eq_right]
    rintro ⟨rfl, rfl, heq | hne⟩
    · exact hij (hinj heq)
    · exact hne (hcolor i j hij)

/-- Boolean satisfiability over any field is equivalent to the existence
of a monochromatic tuple of distinct vertices. -/
theorem ramsey_sat_iff (ι F : Type) [Field F] (g : BitsGraph (α → Bool)) :
    (∃ a : Var ι α → Bool, ∀ p ∈ ramseyInputs ι F g, booleanEval p a = 0) ↔
      RamseyBad ι g := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, _, (ramsey_satisfies_iff F g a).mp ha⟩
  · rintro ⟨v, y, h⟩
    let a : Var ι α → Bool := fun z => z.elim y (Function.uncurry v)
    exact ⟨a, (ramsey_satisfies_iff F g a).mpr h⟩

end Ramsey
