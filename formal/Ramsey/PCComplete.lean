module
public import Ramsey.Bridge

@[expose] public section

/-! # A degree upper bound for binary Ramsey polynomial calculus

Each assignment violates an input. Multiplying that input by the missing
literals gives the indicator of the assignment. These indicators sum to
one as formal polynomials, so no Boolean axioms are needed.
-/

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey

variable {σ ι α F : Type} [Field F]

/-- The multilinear polynomial testing agreement with `a` on `S`. -/
def cubeTest (a : σ → Bool) (S : Finset σ) : MvPolynomial σ F :=
  ∏ z ∈ S, if a z then X z else 1 - X z

theorem cubeTest_degree (a : σ → Bool) (S : Finset σ) :
    (cubeTest (F := F) a S).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ S, 1 := by
      refine sum_le_sum fun z _ => ?_
      split
      · simp
      · exact (totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp

section Cover

variable [Fintype σ] {A : Set (MvPolynomial σ F)}

/-- Add any missing literals, one variable at a time. Each multiplication
starts with a test on a proper subset of the variables. -/
private theorem PC.extend_test (a : σ → Bool) (S T : Finset σ) (h : cubeTest a S ∈ A) :
    PC A (Fintype.card σ) (cubeTest a (T ∪ S)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact PC.input h ((cubeTest_degree _ _).trans (card_le_univ S))
  | insert z T _ ih =>
    rw [insert_union]
    by_cases hz : z ∈ T ∪ S
    · rwa [insert_eq_of_mem hz]
    have hm := PC.times z ih (by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, add_comm]
      exact (cubeTest_degree _ _).trans_lt (card_lt_univ_of_notMem hz))
    rw [cubeTest, prod_insert hz]
    cases a z
    · simpa [cubeTest, sub_eq_add_neg, add_mul] using PC.linear 1 (-1) ih hm
    · exact hm

/-- If the literal products among the inputs cover the Boolean cube,
polynomial calculus derives one in degree at most the variable count. -/
theorem PC.complete_of_cover (h : ∀ a : σ → Bool, ∃ S, cubeTest a S ∈ A) :
    PC A (Fintype.card σ) 1 := by
  have partition : (∑ a : σ → Bool, cubeTest (F := F) a univ) = 1 := by
    let f (z : σ) (b : Bool) : MvPolynomial σ F := if b then X z else 1 - X z
    change (∑ a : σ → Bool, ∏ z, f z (a z)) = 1
    rw [← Fintype.prod_sum f]
    simp [f]
  rw [← partition]
  refine sum_induction_nonempty _ _ ?_ univ_nonempty ?_
  · intro p q hp hq
    simpa using PC.linear 1 1 hp hq
  · intro a _
    obtain ⟨S,hS⟩ := h a
    simpa only [union_eq_left.mpr (subset_univ S)] using PC.extend_test a S univ hS

end Cover

/-- A violated pair test uses two disjoint blocks and, for distinct
vertices, the selector. It is already a test of agreement on these bits. -/
theorem ramseyInput_cubeTest [Fintype α] (g : BitsGraph (α → Bool))
    (a : Var ι α → Bool) {i j : ι} (hij : i ≠ j) {x y : α → Bool}
    (hx : (fun b => a (some (i,b))) = x) (hy : (fun b => a (some (j,b))) = y)
    (hbad : x = y ∨ edge g x y ≠ a none) :
    ∃ S, cubeTest (F := F) a S = ramseyInput g i j x y := by
  let bits (k : ι) : Finset (Var ι α) := univ.image fun b => some (k,b)
  have block (k : ι) (v : α → Bool) (hv : (fun b => a (some (k,b))) = v) :
      cubeTest (F := F) a (bits k) = labelTest k v := by
    unfold bits
    rw [← hv, cubeTest, prod_image]
    · rfl
    · intro b _ c _ he
      simpa using he
  have hd : Disjoint (bits i) (bits j) := by
    rw [disjoint_left]
    intro z hi hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    obtain ⟨c,_,he⟩ := mem_image.mp hj
    exact hij (congrArg Prod.fst (Option.some.inj he)).symm
  let U := bits i ∪ bits j
  have pair : cubeTest (F := F) a U = labelTest i x * labelTest j y := by
    rw [← block i x hx, ← block j y hy]
    exact prod_union hd
  by_cases he : x = y
  · exact ⟨U, by rw [ramseyInput, ← pair, selector, ite_eq_left he, mul_one]⟩
  have hc := hbad.resolve_left he
  have hsel : selector (ι := ι) (F := F) g x y = if a none then X none else 1 - X none := by
    cases hg : edge g x y <;> cases ha : a none <;> simp [selector, he, hg, ha] at hc ⊢
  have hn : none ∉ U := by simp [U, bits]
  refine ⟨insert none U, ?_⟩
  rw [ramseyInput, ← pair, hsel, cubeTest, prod_insert hn, mul_comm]
  rfl

end Ramsey

open Ramsey
namespace BinaryRamsey

/-- Every unsatisfiable binary Ramsey instance has a polynomial-calculus
refutation over every field of degree at most `3 * m * m + 1`. -/
theorem Unsat.pc_complete {m : ℕ} (F : Type) [Field F] (g : RG m) (h : Unsat (simple g)) :
    PC (ramseyInputs (Positions m) F g) (3 * m * m + 1) 1 := by
  rw [show 3 * m * m + 1 = Fintype.card (Variable m) by simp [Variable, Position]]
  apply PC.complete_of_cover
  intro a
  have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat a C := by
    by_contra! hs
    exact h ⟨a,hs⟩
  obtain ⟨_,⟨i,j,hij,x,y,rfl⟩,hc⟩ := hv
  obtain ⟨hx,hy,hbad⟩ := (sat_clause g a i j x y).mp hc
  obtain ⟨S,hS⟩ := ramseyInput_cubeTest (F := F) g a hij.ne hx hy hbad
  exact ⟨S,i,j,hij.ne,x,y,hS⟩

end BinaryRamsey
