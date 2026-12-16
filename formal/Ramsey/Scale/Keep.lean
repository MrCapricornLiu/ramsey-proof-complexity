module
public import Ramsey.Scale.Average
public import Ramsey.Simultaneous.Transfer

/-! # A common restriction loss for all fields -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale
open Ramsey.Simultaneous

set_option synthInstance.maxSize 1024
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

variable {b : ℕ}

theorem factor_range (hb : 2 ≤ b) : 2 ≤ factor b ∧ factor b ≤ 4 := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ)-1 := by linarith
  unfold factor
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

def Bound (b : ℕ) (β : Type) [Fintype β] [DecidableEq β] (l : ℕ) (S : Finset ι) (c ε : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop),
    ∀ i ∈ S, c / (b+1:ℝ) ≤ rate (P i) → (∀ j ∈ S.erase i, c ≤ rate (P j)) →
    ∀ J ⊆ S.erase i,
      (𝔼 a : Sample ι (β → Bool) Y, flag (missed l (sampled P a) S i J)) ≤ ε

def Keeps (b : ℕ) (G : Family ι (β → Bool)) (l : ℕ) (S J T : Finset ι) (e : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (R : Submodule F (Arr ι (β → Bool) F)),
    qr R (mix (rm F l) G S J) ≤
      (factor b)^T.card * (𝔼 w : Mask ι (β → Bool) Bool,
        qr R (mix (rm F l) (thin G T half w) S J)) + e

/-- The one error depends on the graph, not on the choice of field or subspace.
It can be used after seeing a list of exceptional characteristics. -/
theorem retention (hb : 2 ≤ b) {l : ℕ} {T : Finset ι} (hJ : J ⊆ S) (hT : T ⊆ S)
    {N c ε : ℝ} (hN : ∀ (F : Type) [Field F],
      (Module.finrank F (Arr ι (β → Bool) F) : ℝ) ≤ N) (hc : 0 ≤ c)
    (he : 0 ≤ ε) (h : Bound b β l S (c / 2) ε) :
    ∃ err : Family ι (β → Bool) → ℝ,
      (∀ G, 0 ≤ err G) ∧
      (∀ G, Keeps b G l S J T (err G)) ∧
      (∀ (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop),
        (∀ i ∈ S, c / 2 ≤ rate (P i)) → (∀ i ∈ T, c ≤ rate (P i)) →
        (𝔼 a : Sample ι (β → Bool) Y, err (sampled P a)) ≤ ((factor b)^T.card - 1) * ε * N) := by
  have hn : 0 ≤ N := (Nat.cast_nonneg _).trans (hN ℚ)
  have hf := (factor_range hb).1
  have hf' : 0 ≤ factor b := by linarith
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
      𝔼 m : Mask ι (β → Bool) (Mark b), bad (thin G {i} base m)
    let prev := fun G : Family ι (β → Bool) => 𝔼 w : Mask ι (β → Bool) Bool, e (thin G {i} half w)
    refine ⟨fun G => factor b * prev G + badAvg G * N, ?_, ?_, ?_⟩
    · intro G
      exact add_nonneg (mul_nonneg hf'
        (Finset.expect_nonneg (fun _ _ => epos _)))
        (mul_nonneg (Finset.expect_nonneg (fun _ _ => flag_nonnegative _)) hn)
    · intro G F _ R
      have h₀ := averaged G S J i (rm F l) R (hN F) hb
      have hle : (𝔼 m : Mask ι (β → Bool) (Mark b),
          flag (¬ Detects (rm F l) (thin G {i} base m) S i (J.erase i))) ≤ badAvg G :=
        expect_le_expect fun m _ => flag_mono fun hf => ⟨F,inferInstance,hf⟩
      have h₁ := h₀.trans (add_le_add_right (mul_le_mul_of_nonneg_right hle hn) _)
      have h₂ := Finset.expect_le_expect
        (s := Finset.univ) (fun w _ => er (thin G {i} half w) F R)
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        merge_thin G T i hi (fun H => qr R (mix (rm F l) H S J))] at h₂
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      unfold prev
      linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hf']
    · intro Y _ _ P hp hp'
      have hc' : c ≤ rate (P i) := hp' i (Finset.mem_insert_self _ _)
      have hcore : (𝔼 a : Sample ι (β → Bool) Y, badAvg (sampled P a)) ≤ ε := by
        unfold badAvg
        rw [sample_thin P {i} base bad]
        apply h _ _ i hiS _ _ (J.erase i) (Finset.erase_subset_erase i hJ)
        · rw [rate_mark,ite_eq_left (mem_singleton_self i), rate_base,mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · intro j hj
          obtain ⟨hne,hj'⟩ := mem_erase.mp hj
          rw [rate_mark]
          simpa [hne] using hp j hj'
      have hprev : (𝔼 a : Sample ι (β → Bool) Y, prev (sampled P a)) ≤
          ((factor b)^T.card - 1) * ε * N := by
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
      linarith only [mul_le_mul_of_nonneg_right hcore hn, mul_le_mul_of_nonneg_left hprev hf',
        mul_le_mul_of_nonneg_right hf (mul_nonneg he hn),mul_nonneg he hn]

end Ramsey.Scale
