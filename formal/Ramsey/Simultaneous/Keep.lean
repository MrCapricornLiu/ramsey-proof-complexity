module
public import Ramsey.Simultaneous.Transfer

/-! # A common restriction loss for all fields -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

def Bound (β : Type) [Fintype β] [DecidableEq β] (l : ℕ) (S : Finset ι) (c ε : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop),
    (∀ i ∈ S, c ≤ rate (P i)) →
    ∀ i ∈ S, ∀ J ⊆ S.erase i,
      (𝔼 a : Sample ι (β → Bool) Y, flag (missed l (sampled P a) S i J)) ≤ ε

def Keeps (G : Family ι (β → Bool)) (l : ℕ) (S J T : Finset ι) (e : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (R : Submodule F (Arr ι (β → Bool) F)),
    qr R (mix (rm F l) G S J) ≤
      3^T.card * (𝔼 w : Mask ι (β → Bool) Bool,
        qr R (mix (rm F l) (thin G T half w) S J)) + e

/-- The one error depends on the graph, not on the choice of field or subspace.
It can be used after seeing a list of exceptional characteristics. -/
theorem retention {l : ℕ} {T : Finset ι} (hJ : J ⊆ S) (hT : T ⊆ S)
    {N c ε : ℝ} (hN : ∀ (F : Type) [Field F],
      (Module.finrank F (Arr ι (β → Bool) F) : ℝ) ≤ N) (hc : 0 ≤ c)
    (he : 0 ≤ ε) (h : Bound β l S (c / 4) ε) :
    ∃ err : Family ι (β → Bool) → ℝ,
      (∀ G, 0 ≤ err G) ∧
      (∀ G, Keeps G l S J T (err G)) ∧
      (∀ (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop),
        (∀ i ∈ S, c / 4 ≤ rate (P i)) → (∀ i ∈ T, c ≤ rate (P i)) →
        (𝔼 a : Sample ι (β → Bool) Y, err (sampled P a)) ≤ (3^T.card - 1) * ε * N) := by
  have hn : 0 ≤ N := (Nat.cast_nonneg _).trans (hN ℚ)
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · intro G F _ R
      simp only [Finset.card_empty, pow_zero, one_mul, add_zero]
      refine Finset.le_expect Finset.univ_nonempty fun w _ => qr_antitone R ?_
      exact mix_le (rm F l) (fun a ha => ⟨ha, by simp⟩) (Finset.Subset.refl _)
    · intro Y _ _ P _ _
      simp
  | @insert i T hi ih =>
    have ht : T ⊆ S := fun j hj => hT (Finset.mem_insert_of_mem hj)
    have hiS := hT (Finset.mem_insert_self _ _)
    obtain ⟨e, epos, er, eb⟩ := ih ht
    let bad := fun H : Family ι (β → Bool) => flag (missed l H S i (J.erase i))
    let badAvg := fun G : Family ι (β → Bool) =>
      𝔼 m : Mask ι (β → Bool) (Bool × Bool), bad (thin G {i} core m)
    let prev := fun G : Family ι (β → Bool) => 𝔼 w : Mask ι (β → Bool) Bool, e (thin G {i} half w)
    refine ⟨fun G => 3 * prev G + badAvg G * N, ?_, ?_, ?_⟩
    · intro G
      exact add_nonneg (mul_nonneg (by norm_num)
        (Finset.expect_nonneg (fun _ _ => epos _)))
        (mul_nonneg (Finset.expect_nonneg (fun _ _ => flag_nonnegative _)) hn)
    · intro G F _ R
      have h₀ := rank_one (hN F) G S J i (rm F l) R
      have hle : (𝔼 m : Mask ι (β → Bool) (Bool × Bool),
          flag (¬ Detects (rm F l) (thin G {i} core m) S i (J.erase i))) ≤ badAvg G :=
        expect_le_expect fun m _ => flag_mono fun hf => ⟨F,inferInstance,hf⟩
      have h₁ := h₀.trans (add_le_add_right (mul_le_mul_of_nonneg_right hle hn) _)
      have h₂ := Finset.expect_le_expect
        (s := Finset.univ) (fun w _ => er (thin G {i} half w) F R)
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        merge_thin G T i hi (fun H => qr R (mix (rm F l) H S J))] at h₂
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      unfold prev
      linarith
    · intro Y _ _ P hp hp'
      have hc' : c ≤ rate (P i) := hp' i (Finset.mem_insert_self _ _)
      have hcore : (𝔼 a : Sample ι (β → Bool) Y, badAvg (sampled P a)) ≤ ε := by
        unfold badAvg
        rw [sample_thin P {i} core bad]
        apply h _ _ _ i hiS (J.erase i) (Finset.erase_subset_erase i hJ)
        intro j hj
        rw [rate_mark, rate_core]
        by_cases heq : j = i
        · subst j
          simp
          linarith
        · simpa [heq] using hp j hj
      have hprev : (𝔼 a : Sample ι (β → Bool) Y, prev (sampled P a)) ≤
          (3^T.card - 1) * ε * N := by
        unfold prev
        rw [sample_thin P {i} half e]
        apply eb
        · intro j hj
          rw [rate_mark, rate_half]
          by_cases heq : j = i
          · subst j
            simp
            linarith
          · simpa [heq] using hp j hj
        · intro j hj
          have hne : j ≠ i := fun e => hi (e ▸ hj)
          rw [rate_mark]
          simpa [hne] using hp' j (Finset.mem_insert_of_mem hj)
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_mul,
        Finset.card_insert_of_notMem hi, pow_succ]
      linarith [mul_le_mul_of_nonneg_right hcore hn, mul_nonneg he hn]

end Ramsey.Simultaneous
