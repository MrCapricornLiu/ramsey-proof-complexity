module
public import Ramsey.Glue
public import Ramsey.Transport
public import Ramsey.Partition

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J T : Finset ι} {f : Arr ι X F}
variable {G : Family ι X}

variable [Fintype ι] [Fintype X] [DecidableEq X]


theorem flag_nonnegative (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

omit [DecidableEq ι] [DecidableEq X] in
theorem qr_cap (R M : Submodule F (Arr ι X F)) {N : ℝ}
    (hN : (Module.finrank F (Arr ι X F) : ℝ) ≤ N) : qr R M ≤ N :=
  (qr_le_finrank _ _).trans ((Nat.cast_le.mpr R.finrank_le).trans hN)

omit [DecidableEq X] in
/-- Losing detection at the common quarter incurs at most one ambient dimension. -/
theorem rank_cut {N : ℝ} (hN : (Module.finrank F (Arr ι X F) : ℝ) ≤ N)
    (G : Family ι X) (S J : Finset ι) (i : ι) (U : Submodule F (X → F))
    (R : Submodule F (Arr ι X F)) (m : Mask ι X (Bool × Bool)) :
    qr R (mix U G S J) ≤
      (∑ l : Fin 3, qr R (mix U (thin G {i} half (fun j x => cut l (m j x))) S J)) +
      flag (¬ Detects U (thin G {i} core m) S i (J.erase i)) * N := by
  classical
  let H := fun l : Fin 3 => thin G {i} half (fun j x => cut l (m j x))
  let C := thin G {i} core m
  by_cases hc : Detects U C S i (J.erase i)
  · have hr : R ⊓ (⨅ l ∈ (Finset.univ : Finset (Fin 3)), mix U (H l) S J) ≤ mix U G S J := by
      intro f hf
      apply glue H C _ _ _ hc
      · exact fun l => (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hf.2 l)
          (Finset.mem_univ _)
      · intro v
        obtain ⟨l, hl⟩ := some_cut (m i v)
        refine ⟨l, fun a e ha => ⟨ha, ?_⟩⟩
        intro j _ h
        have he := Finset.mem_singleton.mp h
        subst j
        rw [e]
        exact hl
      · exact fun l a ha => ⟨ha.1, fun j hj h => core_cut l (ha.2 j hj h)⟩
      · intro l a ha
        refine ⟨G.shrink (Finset.erase_subset i S) ha.1, ?_⟩
        intro j hj h
        exact False.elim ((Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp h))
    exact (qr_le_sum _ _ hr).trans (le_add_of_nonneg_right (mul_nonneg
      (flag_nonnegative _) ((Nat.cast_nonneg _).trans hN)))
  · have h : flag (¬ Detects U (thin G {i} core m) S i (J.erase i)) = 1 := by
      exact ite_eq_left hc
    rw [h, one_mul]
    exact (qr_cap _ _ hN).trans (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun _ _ => qr_nonneg _ _)))

theorem rank_one {N : ℝ} (hN : (Module.finrank F (Arr ι X F) : ℝ) ≤ N)
    (G : Family ι X) (S J : Finset ι) (i : ι) (U : Submodule F (X → F))
    (R : Submodule F (Arr ι X F)) :
    qr R (mix U G S J) ≤
      3 * (𝔼 w : Mask ι X Bool, qr R (mix U (thin G {i} half w) S J)) +
      (𝔼 m : Mask ι X (Bool × Bool),
        flag (¬ Detects U (thin G {i} core m) S i (J.erase i))) * N := by
  have h := Finset.le_expect Finset.univ_nonempty
    (fun m _ => rank_cut hN G S J i U R m)
  rw [Finset.expect_add_distrib, ← Finset.expect_mul,
    expect_sum_cut (fun w => qr R (mix U (thin G {i} half w) S J))] at h
  exact h


/-- Pointwise uniformity over products of vertex marks. -/
def LocalBound (U : Submodule F (X → F)) (S : Finset ι) (c ε : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop),
    (∀ i ∈ S, c ≤ rate (P i)) →
    ∀ i ∈ S, ∀ J ⊆ S.erase i,
      (𝔼 a : Sample ι X Y, flag (¬ Detects U (sampled P a) S i J)) ≤ ε

/-- The expected restriction loss is controlled by an error depending on the
graph but *not* on the subspace, which may be chosen adaptively. -/
theorem retention (hJ : J ⊆ S) (hT : T ⊆ S)
    {N c ε : ℝ} (hN : (Module.finrank F (Arr ι X F) : ℝ) ≤ N) (hc : 0 ≤ c)
    (he : 0 ≤ ε) (h : LocalBound U S (c / 4) ε) :
    ∃ err : Family ι X → ℝ,
      (∀ G, 0 ≤ err G) ∧
      (∀ (G : Family ι X) (R : Submodule F (Arr ι X F)), qr R (mix U G S J) ≤
        3^T.card * (𝔼 w : Mask ι X Bool, qr R (mix U (thin G T half w) S J)) + err G) ∧
      (∀ (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop),
        (∀ i ∈ S, c / 4 ≤ rate (P i)) → (∀ i ∈ T, c ≤ rate (P i)) →
        (𝔼 a : Sample ι X Y, err (sampled P a)) ≤ (3^T.card - 1) * ε * N) := by
  classical
  have hn : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · intro G R
      simp only [Finset.card_empty, pow_zero, one_mul, add_zero]
      refine Finset.le_expect Finset.univ_nonempty fun w _ => qr_antitone R ?_
      exact mix_le U (fun a ha => ⟨ha, by simp⟩) (Finset.Subset.refl _)
    · intro Y _ _ P _ _
      simp
  | @insert i T hi ih =>
    have ht : T ⊆ S := fun j hj => hT (Finset.mem_insert_of_mem hj)
    have hiS := hT (Finset.mem_insert_self _ _)
    obtain ⟨e, epos, er, eb⟩ := ih ht
    let bad := fun H : Family ι X => flag (¬ Detects U H S i (J.erase i))
    let badAvg := fun G : Family ι X =>
      𝔼 m : Mask ι X (Bool × Bool), bad (thin G {i} core m)
    let prev := fun G : Family ι X => 𝔼 w : Mask ι X Bool, e (thin G {i} half w)
    refine ⟨fun G => 3 * prev G + badAvg G * N, ?_, ?_, ?_⟩
    · intro G
      exact add_nonneg (mul_nonneg (by norm_num)
        (Finset.expect_nonneg (fun _ _ => epos _)))
        (mul_nonneg (Finset.expect_nonneg (fun _ _ => flag_nonnegative _)) hn)
    · intro G R
      have h₁ := rank_one hN G S J i U R
      have h₂ := Finset.expect_le_expect
        (s := Finset.univ) (fun w _ => er (thin G {i} half w) R)
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        merge_thin G T i hi (fun H => qr R (mix U H S J))] at h₂
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      unfold badAvg bad prev
      linarith
    · intro Y _ _ P hp hp'
      have hc' : c ≤ rate (P i) := hp' i (Finset.mem_insert_self _ _)
      have hcore : (𝔼 a : Sample ι X Y, badAvg (sampled P a)) ≤ ε := by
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
      have hprev : (𝔼 a : Sample ι X Y, prev (sampled P a)) ≤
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

end Ramsey
