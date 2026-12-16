module
public import Ramsey.Definitions

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Parity

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]

/-- Supports of total degree at most `j`. -/
def smallSupports (ι β : Type) [Fintype ι] [Fintype β] (j : ℕ) :
    Finset (Finset (ι × β)) :=
  (Finset.univ : Finset (ι × β)).powerset.filter (fun s => s.card ≤ j)

/-- Small supports using at most a thirty-second of each block. -/
def goodSupports (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq ι] (j : ℕ) :
    Finset (Finset (ι × β)) :=
  (smallSupports ι β j).filter (fun s => ∀ i : ι,
    (s.filter (fun z => z.1 = i)).card ≤ Fintype.card β / 32)

section Counting

variable {α : Type} [Fintype α] [DecidableEq α] {j C : ℕ}

/-- All sets of size at most `j` containing the prescribed set `t`. -/
private def extensions (j : ℕ) (t : Finset α) : Finset (Finset α) :=
  (Finset.univ : Finset α).powerset.filter (fun s => s.card ≤ j ∧ t ⊆ s)

private theorem mem_extensions {s t : Finset α} :
    s ∈ extensions j t ↔ s.card ≤ j ∧ t ⊆ s := by
  simp [extensions]

/-- Among the extensions of `t`, every point occurs at least as often as a
fixed point `x` outside `t`. For a second outside point, swap the two. -/
private theorem compare_extensions {x : α} {t : Finset α} (hx : x ∉ t) (y : α) :
    (extensions j (insert x t)).card ≤
      ((extensions j t).filter (fun s => y ∈ s)).card := by
  by_cases hy : y ∈ t
  · apply Finset.card_le_card
    intro s hs
    obtain ⟨hc, ht⟩ := mem_extensions.mp hs
    have hts := (Finset.insert_subset_iff.mp ht).2
    exact Finset.mem_filter.mpr ⟨mem_extensions.mpr ⟨hc, hts⟩, hts hy⟩
  refine Finset.card_le_card_of_injOn (Finset.map (Equiv.swap x y).toEmbedding)
    ?_ (Finset.map_injective _).injOn
  intro s hs
  obtain ⟨hc, ht⟩ := mem_extensions.mp hs
  obtain ⟨hxs, hts⟩ := Finset.insert_subset_iff.mp ht
  refine Finset.mem_filter.mpr ⟨mem_extensions.mpr ⟨by simpa using hc, ?_⟩, ?_⟩
  · intro z hz
    have nx : z ≠ x := fun e => hx (e ▸ hz)
    have ny : z ≠ y := fun e => hy (e ▸ hz)
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne nx ny]
    exact hts hz
  · rwa [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

/-- Count incidences of points and extensions of `t` from the two sides. -/
private theorem extensions_step (hj : C * j ≤ Fintype.card α)
    {x : α} {t : Finset α} (hx : x ∉ t) :
    C * (extensions j (insert x t)).card ≤ (extensions j t).card := by
  by_cases hj0 : j = 0
  · have he : extensions j (insert x t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hc, ht⟩ := mem_extensions.mp hs
      have hspos := Finset.card_pos.mpr ⟨x, (Finset.insert_subset_iff.mp ht).1⟩
      omega
    simp [he]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hj0)
  calc
    _ = C * j * (extensions j (insert x t)).card := by ac_rfl
    _ ≤ (Finset.univ : Finset α).card * (extensions j (insert x t)).card := by
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hj
    _ ≤ _ := by
      apply Finset.card_mul_le_card_mul (fun y s => y ∈ s)
      · exact fun y _ => compare_extensions hx y
      · intro s hs
        rw [Finset.bipartiteBelow, Finset.filter_univ_mem]
        exact (mem_extensions.mp hs).1

private theorem extensions_bound (hj : C * j ≤ Fintype.card α) (t : Finset α) :
    C ^ t.card * (extensions j t).card ≤ (extensions j (∅ : Finset α)).card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (extensions_step hj hx)).trans ih

/-- Union bound over a family of size-`d` witnesses, with integer division
retaining the full strength of the estimate for a single witness. -/
private theorem extensions_union_bound (hj : C * j ≤ Fintype.card α) (hC : 0 < C)
    {W : Finset (Finset α)} {d : ℕ} (hd : ∀ t ∈ W, t.card = d)
    (hW : 2 * W.card ≤ C ^ d) :
    2 * (W.biUnion (extensions j)).card ≤ (extensions j (∅ : Finset α)).card := by
  let n := (extensions j (∅ : Finset α)).card
  have he (t : Finset α) (ht : t ∈ W) : (extensions j t).card ≤ n / C ^ d := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos hC), Nat.mul_comm, ← hd t ht]
    exact extensions_bound hj t
  calc
    _ ≤ 2 * (W.card * (n / C ^ d)) :=
      Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul W _ _ he)
    _ = 2 * W.card * (n / C ^ d) := (Nat.mul_assoc _ _ _).symm
    _ ≤ C ^ d * (n / C ^ d) := Nat.mul_le_mul_right _ hW
    _ ≤ n := Nat.mul_div_le _ _

end Counting

private theorem witness_count_bound {k b : ℕ} (hk : k ≤ 2 ^ b) :
    2 * (k * 2 ^ b) ≤ (2 ^ 64) ^ (b / 32 + 1) := by
  calc
    _ ≤ 2 * (2 ^ b * 2 ^ b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = 2 ^ (b + b + 1) := by rw [pow_succ, pow_add, Nat.mul_comm 2]
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- At the stated density, at least half of the small supports satisfy
the local degree bound in every block. -/
theorem good_at_least_half_pow (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq ι]
    [DecidableEq β] {j : ℕ} (hk : Fintype.card ι ≤ 2 ^ Fintype.card β)
    (hj : 2 ^ 64 * j ≤ Fintype.card ι * Fintype.card β) :
    (smallSupports ι β j).card ≤ 2 * (goodSupports ι β j).card := by
  let d := Fintype.card β / 32 + 1
  let row (i : ι) := ({i} : Finset ι) ×ˢ (Finset.univ : Finset β)
  let W := Finset.univ.biUnion (fun i => (row i).powersetCard d)
  have hd (t : Finset (ι × β)) (ht : t ∈ W) : t.card = d := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_powersetCard.mp hi).2
  have hw : W.card ≤ Fintype.card ι * 2 ^ Fintype.card β := by
    rw [← Finset.card_univ (α := ι)]
    apply Finset.card_biUnion_le_card_mul
    intro i _
    rw [Finset.card_powersetCard]
    simpa [row] using Nat.choose_le_two_pow (Fintype.card β) d
  have hW : 2 * W.card ≤ (2 ^ 64) ^ d :=
    (Nat.mul_le_mul_left _ hw).trans (witness_count_bound hk)
  have hcover : smallSupports ι β j \ goodSupports ι β j ⊆ W.biUnion (extensions j) := by
    intro s hs
    obtain ⟨hs, hbad⟩ := Finset.mem_sdiff.mp hs
    have hnot : ¬ ∀ i : ι, (s.filter (fun z => z.1 = i)).card ≤ Fintype.card β / 32 :=
      fun h => hbad (Finset.mem_filter.mpr ⟨hs, h⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_ge hi)
    refine Finset.mem_biUnion.mpr ⟨t, ?_, mem_extensions.mpr
      ⟨(Finset.mem_filter.mp hs).2, ht.trans (Finset.filter_subset _ _)⟩⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
    intro z hz
    exact Finset.mem_product.mpr
      ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp (ht hz)).2, Finset.mem_univ _⟩
  rw [← Fintype.card_prod] at hj
  have hu := extensions_union_bound hj (by decide) hd hW
  have hall : extensions j (∅ : Finset (ι × β)) = smallSupports ι β j := by
    ext s
    simp [mem_extensions, smallSupports]
  rw [hall] at hu
  have hbad := (Nat.mul_le_mul_left 2 (Finset.card_le_card hcover)).trans hu
  have hsub : goodSupports ι β j ⊆ smallSupports ι β j := Finset.filter_subset _ _
  have htotal := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- The quadratic range suffices for the random graph application. -/
theorem good_at_least_half (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq ι]
    [DecidableEq β] {j : ℕ} (hb : 512 ≤ Fintype.card β)
    (hk : Fintype.card ι ≤ Fintype.card β ^ 2)
    (hj : 2 ^ 64 * j ≤ Fintype.card ι * Fintype.card β) :
    (smallSupports ι β j).card ≤ 2 * (goodSupports ι β j).card := by
  have hsq (b : ℕ) (h : 4 ≤ b) : b ^ 2 ≤ 2 ^ b := by
    induction b, h using Nat.le_induction with
    | base => decide
    | succ b h ih =>
      rw [pow_succ (2 : ℕ) b]
      nlinarith [Nat.mul_le_mul_left b h]
  exact good_at_least_half_pow ι β (hk.trans (hsq _ (by omega))) hj

end Ramsey.Parity
