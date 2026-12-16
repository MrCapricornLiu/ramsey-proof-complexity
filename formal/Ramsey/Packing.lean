module
public import Ramsey.Definitions

@[expose] public section
noncomputable section
namespace Ramsey

/-- Compare the rises of two lines over the same positive interval. -/
private theorem slope_eq {i j a b c d : ℕ} (hij : i < j)
    (hi : a + i * b = c + i * d) (hj : a + j * b = c + j * d) : b = d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hij)
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

/-- Encode the points of B² integer lines as bit prefixes. Distinct lines
have at most one prefix in common, even across different index positions. -/
theorem pack_prefix {k B a : ℕ} (hc : k * (k * B) ≤ 2 ^ a) :
    ∃ p : (Fin B × Fin B) → Fin k → Fin a → Bool,
      (∀ r, Function.Injective (p r)) ∧
      ∀ r s : Fin B × Fin B, ∀ i j u v : Fin k,
        i ≠ j → p r i = p s u → p r j = p s v → r = s := by
  have hcard : Fintype.card (Fin k × Fin (k * B)) ≤ Fintype.card (Fin a → Bool) := by
    simpa [Fintype.card_fun] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let point (r : Fin B × Fin B) (i : Fin k) : Fin k × Fin (k * B) :=
    (i, ⟨r.1.val + i.val * r.2.val, by
      calc
        _ < B + i.val * B :=
          add_lt_add_of_lt_of_le r.1.isLt (Nat.mul_le_mul_left _ r.2.isLt.le)
        _ = (i.val + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ k * B := Nat.mul_le_mul_right _ i.isLt⟩)
  refine ⟨fun r i => e (point r i), ?_, ?_⟩
  · intro r i j h
    exact congrArg Prod.fst (e.injective h)
  · intro r s i j u v hij h₁ h₂
    have hi := e.injective h₁
    have hj := e.injective h₂
    have hiu : i = u := congrArg Prod.fst hi
    have hjv : j = v := congrArg Prod.fst hj
    subst u v
    have hi' : r.1.val + i.val * r.2.val = s.1.val + i.val * s.2.val :=
      congrArg (fun z => z.2.val) hi
    have hj' : r.1.val + j.val * r.2.val = s.1.val + j.val * s.2.val :=
      congrArg (fun z => z.2.val) hj
    have hs : r.2.val = s.2.val := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact slope_eq h hi' hj'
      · exact slope_eq h hj' hi'
    rw [hs] at hi'
    exact Prod.ext (Fin.ext (Nat.add_right_cancel hi')) (Fin.ext hs)

end Ramsey
