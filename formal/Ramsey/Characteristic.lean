module
public import Ramsey.SpanMixed
public import Ramsey.RankPrimes
public import Ramsey.Amplification

@[expose] public section

/-! # Transfer across characteristics

Detection is a statement about four dimensions of mixed subspaces, all
computed by zero-one matrices. One regular sample over the rationals
therefore certifies all but a controlled number of characteristics.
-/

noncomputable section
open scoped BigOperators Classical
open Module
namespace Ramsey

set_option synthInstance.maxSize 1024

variable {ι β F K : Type} [DecidableEq ι] [Field F] [Field K] [Fintype ι] [Fintype β]
    [DecidableEq β]

private theorem rank_step {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (R M N : Submodule F V) (h : N ≤ M) :
    R ⊓ M ≤ N ↔
      finrank F ↥(R ⊔ M) + finrank F N = finrank F ↥(R ⊔ N) + finrank F M := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq R M
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq R N
  constructor
  · intro hl
    have eq : R ⊓ M = R ⊓ N := le_antisymm (le_inf inf_le_left hl) (inf_le_inf_left _ h)
    rw [eq] at h1
    omega
  · intro he
    have eq : R ⊓ N = R ⊓ M := Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ h)
      (by omega)
    rw [← eq]
    exact inf_le_right

def mixdim (G : Family ι (β → Bool)) (t : ℕ) (F : Type) [Field F] (S J : Finset ι) :=
  finrank F (mix (rm F t) G S J)

omit [DecidableEq β] in
theorem detects_eq (G : Family ι (β → Bool)) (t : ℕ) (F : Type) [Field F]
    (S J : Finset ι) (i : ι) :
    Detects (rm F t) G S i J ↔
      mixdim G t F S (insert i J) + mixdim G t F (S.erase i) J =
        mixdim G t F (S.erase i) (insert i J) + mixdim G t F S J := by
  have h : mix (rm F t) G (S.erase i) J ≤ mix (rm F t) G S J :=
    mix_le _ (fun _ => G.shrink (Finset.erase_subset _ _)) le_rfl
  have he : ∀ T, mix (rm F t) G T (insert i J) = low (rm F t) i ⊔ mix (rm F t) G T J := by
    intro T
    rw [mix, lows_insert, sup_left_comm, mix]
  unfold mixdim
  rw [he, he]
  exact rank_step _ _ _ h

omit [DecidableEq β] in
theorem regular_transfer {G : Family ι (β → Bool)} {t : ℕ}
    (he : ∀ S J, mixdim G t F S J = mixdim G t K S J)
    (S : Finset ι) : Regular (rm F t) G S ↔ Regular (rm K t) G S := by
  simp only [Regular, detects_eq, he]

theorem regular_same_char (G : Family ι (β → Bool)) (t : ℕ)
    (h : ringChar F = ringChar K) (S : Finset ι) :
    Regular (rm F t) G S ↔ Regular (rm K t) G S := by
  apply regular_transfer
  intro S J
  obtain ⟨A,hA⟩ := mixed_matrix G S J t
  unfold mixdim mix
  rw [← hA, ← hA]
  exact rank_same_char h A

theorem regular_exceptional (G : Family ι (β → Bool)) (t : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ 2^Fintype.card ι * 2^Fintype.card ι *
        ((2^Fintype.card β)^Fintype.card ι)^2 ∧
      ∀ (F : Type) [Field F], ringChar F ∉ s →
        ∀ S, Regular (rm F t) G S ↔ Regular (rm ℚ t) G S := by
  let d := (Fintype.card (ι → β → Bool))^2
  have hex : ∀ T : Finset ι × Finset ι,
      ∃ s : Finset ℕ, s.card ≤ d ∧
        ∀ (F : Type) [Field F], ringChar F ∉ s →
          mixdim G t F T.1 T.2 = mixdim G t ℚ T.1 T.2 := by
    intro T
    obtain ⟨A,hA⟩ := mixed_matrix G T.1 T.2 t
    obtain ⟨s,hs,h⟩ := rank_exceptional A
    refine ⟨s,hs,?_⟩
    intro F _ hF
    unfold mixdim mix
    rw [← hA, ← hA]
    exact h F hF
  choose s hs hh using hex
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · calc
      _ ≤ ∑ T, (s T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T : Finset ι × Finset ι, d := Finset.sum_le_sum fun T _ => hs T
      _ = _ := by simp [d]
  · intro F _ hF
    apply regular_transfer
    intro S J
    exact hh (S,J) F (fun h => hF (Finset.mem_biUnion.mpr ⟨(S,J),Finset.mem_univ _,h⟩))

end Ramsey
