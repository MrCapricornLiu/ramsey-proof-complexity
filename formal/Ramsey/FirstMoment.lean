module
public import Ramsey.GraphModel
public import Ramsey.Union
public import Ramsey.Embedding

@[expose] public section

/-! # First moment for monochromatic tuples

The XOR edge model gives the uniform law on all assignments to unordered
pairs. We show this by flipping just the strictly upper triangular entries
of the bit matrix according to an arbitrary mask.
-/

noncomputable section
open Function Finset
open scoped BigOperators
namespace Ramsey

/-- The strictly upper triangular entries index unordered pairs. -/
abbrev UpperPairs (ι : Type) [LT ι] := {p : ι × ι // p.1 < p.2}

section

variable {ι : Type} [LinearOrder ι]

def upperEdges (g : BitsGraph ι) (p : UpperPairs ι) : Bool := edge g p.val.1 p.val.2

private def flipUpper (w : UpperPairs ι → Bool) (g : BitsGraph ι) : BitsGraph ι :=
  fun i j => if h : i < j then xor (g i j) (w ⟨(i, j), h⟩) else g i j

variable [Fintype ι]

/-- In the XOR model all edge bits on unordered pairs are independent and fair. -/
theorem expect_upperEdges (f : (UpperPairs ι → Bool) → ℝ) :
    (𝔼 g : BitsGraph ι, f (upperEdges g)) = 𝔼 w, f w := by
  have hmask (w : UpperPairs ι → Bool) :
      (𝔼 g, f (upperEdges (flipUpper w g))) = 𝔼 g, f (upperEdges g) := by
    have h : Involutive (flipUpper w) := by
      intro g
      funext i j
      by_cases hij : i < j <;> simp [flipUpper, hij]
    exact Fintype.expect_bijective _ h.bijective _ _ (fun _ => rfl)
  have hpoint (g : BitsGraph ι) :
      (𝔼 w, f (upperEdges (flipUpper w g))) = 𝔼 w, f w := by
    let shift (w : UpperPairs ι → Bool) := fun p => xor (upperEdges g p) (w p)
    have h : Involutive shift := by
      intro w
      funext p
      simp [shift]
    apply Fintype.expect_bijective shift h.bijective
    intro w
    apply congrArg f
    funext p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    simp only [shift, upperEdges, edge, flipUpper, dite_eq_left hij,
      dite_eq_right (not_lt.mpr hij.le)]
    exact Bool.xor_right_comm _ _ _
  calc
    _ = 𝔼 w, 𝔼 g, f (upperEdges (flipUpper w g)) := by
      simp_rw [hmask]
      exact (Fintype.expect_const _).symm
    _ = 𝔼 g, 𝔼 w, f (upperEdges (flipUpper w g)) := expect_comm _ _ _
    _ = _ := by simp_rw [hpoint]; exact Fintype.expect_const _

/-- Exact probability of any prescribed edge pattern. -/
theorem upperEdges_mass (w : UpperPairs ι → Bool) :
    (𝔼 g : BitsGraph ι, flag (upperEdges g = w)) =
      ((2 : ℝ)⁻¹) ^ (Fintype.card ι).choose 2 := by
  refine (expect_upperEdges (fun t => flag (t = w))).trans ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype, Fintype.card_product_filter_lt]
  rw [Fintype.sum_eq_single w (fun t ht => by simp [flag, ht])]
  simp [flag, one_div, inv_pow]

end

/-- A fixed injective tuple has a given color on every pair with probability
`2⁻¹` to the power of the number of unordered pairs. -/
theorem monoTuple_mass {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin k → V) (hx : Injective x) (y : Bool) :
    (𝔼 g : BitsGraph V, flag (MonoTuple g x y)) = ((2 : ℝ)⁻¹) ^ k.choose 2 := by
  have mono (g : BitsGraph V) : MonoTuple g x y ↔
      upperEdges (fun i j => g (x i) (x j)) = fun _ => y := by
    constructor
    · intro h
      funext p
      exact h.2 _ _ p.property.ne
    · intro h
      refine ⟨hx, fun i j hij => ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact congrFun h ⟨(i, j), hlt⟩
      · rw [edge, Bool.xor_comm]
        exact congrFun h ⟨(j, i), hgt⟩
  simp_rw [mono]
  refine (expect_restrictGraph x hx (fun b => flag (upperEdges b = fun _ => y))).trans ?_
  simpa only [Fintype.card_fin] using upperEdges_mass (ι := Fin k) (fun _ => y)

/-- First-moment bound for a monochromatic tuple, counting ordered tuples
and both choices of color. -/
theorem ramsey_first (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    (𝔼 g : BitsGraph V, flag (RamseyBad (Fin k) g)) ≤
      2 * (Fintype.card V : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k.choose 2 := by
  calc
    _ ≤ (Fintype.card (Bool × (Fin k → V)) : ℝ) * ((2 : ℝ)⁻¹) ^ k.choose 2 := by
      apply flag_union_bound _ (fun p g => MonoTuple g p.2 p.1)
      · rintro g ⟨x, y, h⟩
        exact ⟨(y, x), h⟩
      · rintro ⟨y, x⟩
        by_cases hx : Injective x
        · exact (monoTuple_mass x hx y).le
        · have hzero (g : BitsGraph V) : flag (MonoTuple g x y) = 0 := by
            simp [flag, MonoTuple, hx]
          simp_rw [hzero]
          rw [expect_const_zero]
          positivity
    _ = _ := by simp

private theorem ramsey_exponent {m : ℕ} (hm : 2 ≤ m) :
    1 + m * (3 * m) + m ≤ (3 * m).choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide), Nat.mul_sub_left_distrib,
    Nat.mul_one]
  have h : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  apply Nat.le_sub_of_add_le
  nlinarith

private theorem ramsey_decay {m : ℕ} (hm : 2 ≤ m) :
    2 * ((2 : ℝ) ^ m) ^ (3 * m) * (2⁻¹) ^ (3 * m).choose 2 ≤ (1 / 2 : ℝ) ^ m := by
  rw [← pow_mul, inv_pow, ← div_eq_mul_inv, div_pow, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (ramsey_exponent hm)
  rwa [pow_add, pow_add, pow_one] at h

/-- At `2 ^ m` vertices, a monochromatic `3 * m`-tuple has probability
at most `2 ^ (-m)` of existing, for every `m ≥ 2`. -/
theorem ramsey_first_cube (V : Type) [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (hV : Fintype.card V = 2 ^ m) :
    (𝔼 g : BitsGraph V, flag (RamseyBad (Fin (3 * m)) g)) ≤ (1 / 2 : ℝ) ^ m := by
  refine (ramsey_first V (3 * m)).trans ?_
  rw [hV, Nat.cast_pow, Nat.cast_ofNat]
  exact ramsey_decay hm

end Ramsey
