module
public import Ramsey.Sampling

@[expose] public section
noncomputable section
namespace Ramsey
open scoped BigOperators

/-- The three two-element subsets of the four marks containing the core mark. -/
def cut (l : Fin 3) (z : Bool × Bool) : Bool :=
  ![z.1, z.2, z.1 == z.2] l

theorem core_cut (l : Fin 3) {z : Bool × Bool} (h : core z) : half (cut l z) := by
  rw [show z = (true, true) from h]
  fin_cases l <;> rfl

theorem some_cut (z : Bool × Bool) : ∃ l : Fin 3, half (cut l z) := by
  rcases z with ⟨(_ | _), (_ | _)⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

/-- Keep a second bit so that each cut extends to a permutation of the four marks. -/
private def cutPair (l : Fin 3) (z : Bool × Bool) : Bool × Bool :=
  (cut l z, if l = 1 then z.1 else z.2)

private theorem cutPair_involutive (l : Fin 3) : Function.Involutive (cutPair l) := by
  rintro ⟨(_ | _), (_ | _)⟩ <;> fin_cases l <;> rfl

variable {ι X : Type}

private def cutMasks (l : Fin 3) :
    Mask ι X (Bool × Bool) ≃ Mask ι X Bool × Mask ι X Bool where
  toFun m := (fun i x => cut l (m i x), fun i x => (cutPair l (m i x)).2)
  invFun p i x := cutPair l (p.1 i x, p.2 i x)
  left_inv m := funext fun i => funext fun x => cutPair_involutive l (m i x)
  right_inv p := by
    apply Prod.ext
    · funext i x
      exact congrArg Prod.fst (cutPair_involutive l (p.1 i x, p.2 i x))
    · funext i x
      exact congrArg Prod.snd (cutPair_involutive l (p.1 i x, p.2 i x))

variable [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- Each cut of a uniform two-bit mask is a uniform one-bit mask. -/
theorem expect_cut (l : Fin 3) (f : Mask ι X Bool → ℝ) :
    (𝔼 m : Mask ι X (Bool × Bool), f (fun i x => cut l (m i x))) = 𝔼 w, f w := by
  trans 𝔼 p : Mask ι X Bool × Mask ι X Bool, f p.1
  · exact Fintype.expect_equiv (cutMasks l) _ _ fun _ => rfl
  · rw [← Finset.univ_product_univ, Finset.expect_product]
    simp

/-- Linearity of expectation suffices even though all three cuts use the same mask. -/
theorem expect_sum_cut (f : Mask ι X Bool → ℝ) :
    (𝔼 m : Mask ι X (Bool × Bool), ∑ l : Fin 3, f (fun i x => cut l (m i x))) =
      3 * 𝔼 w, f w := by
  rw [Finset.expect_sum_comm]
  simp [expect_cut, nsmul_eq_mul]

end Ramsey
