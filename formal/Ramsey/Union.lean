module
public import Ramsey.Bounds

@[expose] public section

/-! # Finite union bounds for detection failures -/

noncomputable section
open Finset
open scoped BigOperators
namespace Ramsey

section

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

/-- An event covered by a finite family of events has probability at most
the sum of their probabilities. No independence is needed. -/
theorem flag_union_le_sum (E : Ω → Prop) (P : α → Ω → Prop)
    (cover : ∀ ω, E ω → ∃ i, P i ω) :
    (𝔼 ω, flag (E ω)) ≤ ∑ i, 𝔼 ω, flag (P i ω) := by
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro ω _
  have hn (i : α) (_ : i ∈ univ) : 0 ≤ flag (P i ω) := by
    unfold flag
    split <;> norm_num
  by_cases h : E ω
  · obtain ⟨i, hi⟩ := cover ω h
    simpa only [flag, ite_eq_left h, ite_eq_left hi] using single_le_sum hn (mem_univ i)
  · simpa only [flag, ite_eq_right h] using sum_nonneg hn

/-- A common probability bound for each of the covering events. -/
theorem flag_union_bound {δ : ℝ} (E : Ω → Prop) (P : α → Ω → Prop)
    (cover : ∀ ω, E ω → ∃ i, P i ω) (bound : ∀ i, (𝔼 ω, flag (P i ω)) ≤ δ) :
    (𝔼 ω, flag (E ω)) ≤ Fintype.card α * δ := by
  calc
    _ ≤ ∑ i, 𝔼 ω, flag (P i ω) := flag_union_le_sum E P cover
    _ ≤ ∑ _i : α, δ := sum_le_sum (fun i _ => bound i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end

variable {ι X F Ω : Type} [DecidableEq ι] [Fintype ι] [Field F] [Fintype Ω] [Nonempty Ω]
variable {r : ℕ} {δ : ℝ}

/-- Sum over all triples of a color set, a pivot, and a low subset.
Triples outside the required range contribute the empty event. -/
theorem regular_union (U : Submodule F (X → F)) (G : Ω → Family ι X)
    (hδ : 0 ≤ δ)
    (h : ∀ S : Finset ι, S.card ≤ r → ∀ i ∈ S, ∀ J ⊆ S.erase i,
      (𝔼 ω, flag (¬ Detects U (G ω) S i J)) ≤ δ) :
    (𝔼 ω, flag (¬ ∀ S : Finset ι, S.card ≤ r → Regular U (G ω) S)) ≤
      (2 : ℝ) ^ Fintype.card ι * (Fintype.card ι : ℝ) * 2 ^ Fintype.card ι * δ := by
  let P : ((Finset ι × ι) × Finset ι) → Ω → Prop :=
    fun ((S, i), J) ω =>
      (S.card ≤ r ∧ i ∈ S ∧ J ⊆ S.erase i) ∧ ¬ Detects U (G ω) S i J
  calc
    _ ≤ Fintype.card ((Finset ι × ι) × Finset ι) * δ := by
      apply flag_union_bound _ P
      · intro ω hbad
        by_contra hnone
        apply hbad
        intro S hS i hi J hJ
        by_contra hfail
        exact hnone ⟨((S, i), J), ⟨hS, hi, hJ⟩, hfail⟩
      · rintro ⟨⟨S, i⟩, J⟩
        by_cases valid : S.card ≤ r ∧ i ∈ S ∧ J ⊆ S.erase i
        · simpa only [P, valid, true_and] using h S valid.1 i valid.2.1 J valid.2.2
        · apply expect_le univ_nonempty
          intro ω _
          simpa [P, valid, flag] using hδ
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_finset,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end Ramsey
