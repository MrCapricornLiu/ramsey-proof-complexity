module
public import Ramsey.GraphModel
public import Ramsey.Grading
public import Ramsey.Semantics

@[expose] public section

/-! # Initial lines of the Ramsey refutation
A leaf may weaken an input clause. On the entire falsifying set of that
leaf, each literal test in the input's falsity polynomial equals one.
Subtracting one from each test gives a form vanishing there.
-/

noncomputable section
namespace Ramsey.Parity

section Products

variable {σ τ : Type} {A : Space σ} {L : Set (Point σ)} {f g : Func σ} {a b : ℕ}

private theorem approx_mul (hf : Approx A a f) (hg : Approx A b g) :
    Approx A (a + b) (f * g) := by
  induction hg with
  | one => simpa using hf
  | more _ h ih =>
    rw [← Nat.add_assoc, ← mul_assoc]
    exact ih.more h

private theorem approx_prod (s : Finset τ) (u : τ → Func σ)
    (hu : ∀ i, Approx A 1 (u i)) : Approx A s.card (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Approx.one (A := A))
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, mul_comm]
    exact approx_mul ih (hu i)

private theorem approx_factor (hf : f ∈ V σ 1) (h : ∀ u ∈ L, f u = 1) :
    Approx (forms L) 1 f := by
  have he : f - 1 ∈ forms L := by
    refine ⟨Submodule.sub_mem _ hf (one_V _ _), ?_⟩
    intro u hu
    simp [h u hu]
  simpa using (Approx.one (A := forms L)).more he

private def literal (z : σ) (b : Bool) : Func σ :=
  if b then coord z else 1 - coord z

private theorem literal_apply (z : σ) (b : Bool) (u : Point σ) :
    literal z b u = if u z = b then 1 else 0 := by
  cases b <;> cases hu : u z <;> simp [literal, coord, hu]

private theorem literal_V (z : σ) (b : Bool) : literal z b ∈ V σ 1 := by
  cases b
  · exact Submodule.sub_mem _ (one_V _ _) (coord_V z)
  · exact coord_V z

end Products

variable {ι α : Type} [Fintype α]

/-- A possible initial line has a falsifying set contained in that of a
single Ramsey clause. -/
def leaf (ι : Type) (g : BitsGraph (α → Bool)) (L : Set (Point (Var ι α))) : Prop :=
  ∃ i j : ι, i ≠ j ∧ ∃ x y : α → Bool, ∀ a ∈ L,
    booleanEval (ramseyInput (F := K) g i j x y) a = 1

private theorem approx_labelTest {L : Set (Point (Var ι α))} (i : ι) (x : α → Bool)
    (h : ∀ a ∈ L, (fun b => a (some (i, b))) = x) :
    Approx (forms L) (Fintype.card α) (booleanEval (labelTest i x)) := by
  have he : booleanEval (labelTest (F := K) i x) =
      ∏ b, literal (some (i, b)) (x b) := by
    funext a
    simp [booleanEval_labelTest, Finset.prod_apply, literal_apply, Fintype.prod_ite_zero,
      funext_iff]
  rw [he, ← Finset.card_univ]
  refine approx_prod _ _ fun b => approx_factor (literal_V _ _) ?_
  intro a ha
  rw [literal_apply, ite_eq_left (congrFun (h a ha) b)]

private theorem selector_V (ι : Type) (g : BitsGraph (α → Bool)) (x y : α → Bool) :
    booleanEval (selector (ι := ι) (F := K) g x y) ∈ V (Var ι α) 1 := by
  have he : booleanEval (selector (ι := ι) (F := K) g x y) =
      if x = y then 1 else literal none (!(edge g x y)) := by
    funext a
    by_cases hxy : x = y
    · simp [booleanEval, selector, hxy]
    · cases hg : edge g x y <;> simp [booleanEval, selector, hxy, hg, literal, coord]
  rw [he]
  split
  · exact one_V _ _
  · exact literal_V _ _

/-- Every weak initial line has a product certificate of at most two
label lengths plus one selector factor. For equal labels the selector
is constant one, corresponding to the zero form. -/
theorem leaf_admissible {g : BitsGraph (α → Bool)} {I : Space (Var ι α)}
    (h : ∀ p ∈ ramseyInputs ι K g, booleanEval p ∈ I) :
    Admissible (leaf ι g) I (2 * Fintype.card α + 1) := by
  rintro L ⟨i, j, hij, x, y, hL⟩
  refine ⟨_, le_rfl, _, h _ ⟨i, j, hij, x, y, rfl⟩, ?_⟩
  have hcond (a : Point (Var ι α)) (ha : a ∈ L) :
      (fun b => a (some (i, b))) = x ∧ (fun b => a (some (j, b))) = y ∧
      (x = y ∨ edge g x y ≠ a none) := by
    have hp := hL a ha
    rw [booleanEval_ramseyInput] at hp
    split at hp
    · assumption
    · exact (zero_ne_one hp).elim
  have he : booleanEval (ramseyInput (F := K) g i j x y) =
      booleanEval (labelTest i x) * booleanEval (labelTest j y) *
        booleanEval (selector g x y) := by
    funext a
    simp only [ramseyInput, booleanEval_mul, Pi.mul_apply]
  rw [he, two_mul]
  refine approx_mul (approx_mul (approx_labelTest i x fun a ha => (hcond a ha).1)
    (approx_labelTest j y fun a ha => (hcond a ha).2.1)) (approx_factor (selector_V ι g x y) ?_)
  intro a ha
  rw [booleanEval_selector, ite_eq_left (hcond a ha).2.2]

/-- Exposing a whole input as a single factor costs at most the
two label lengths and the selector. -/
theorem input_degree (g : BitsGraph (α → Bool)) (i j : ι) (x y : α → Bool) :
    booleanEval (ramseyInput (F := K) g i j x y) ∈ V (Var ι α) (2 * Fintype.card α + 1) := by
  have ht (k : ι) (u : α → Bool) :
      booleanEval (labelTest (F := K) k u) ∈ V (Var ι α) (Fintype.card α) :=
    (approx_labelTest (L:=∅) k u (by simp)).deg inf_le_left
  have he : booleanEval (ramseyInput (F := K) g i j x y) =
      booleanEval (labelTest i x) * booleanEval (labelTest j y) *
        booleanEval (selector g x y) := by
    funext a
    simp only [ramseyInput, booleanEval_mul, Pi.mul_apply]
  rw [he, two_mul]
  exact mul_V (mul_V (ht i x) (ht j y)) (selector_V ι g x y)

end Ramsey.Parity
