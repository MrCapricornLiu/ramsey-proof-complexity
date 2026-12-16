module
public import Ramsey.Definitions

@[expose] public section

/-! # Distance and dimension bounds on the Boolean cube

A nonzero finite difference has degree one lower and support at most twice
as large. For the dimension bound we count the spanning monomials, weighting
each variable absent from a monomial by 16.
-/

noncomputable section
open Function Finset
open scoped Classical

namespace Ramsey

variable {β F : Type} [Field F]

/-- Difference across each edge parallel to coordinate `i`, repeated at both endpoints. -/
private def bitDiff (i : β) : ((β → Bool) → F) →ₗ[F] ((β → Bool) → F) where
  toFun f x := f (update x i true) - f (update x i false)
  map_add' f g := by funext x; simp [add_sub_add_comm]
  map_smul' c f := by funext x; simp [mul_sub]

private theorem bitDiff_monomial (i : β) (s : Finset β) :
    bitDiff i (bitMon F s) = if i ∈ s then bitMon F (s.erase i) else 0 := by
  funext x
  have stable (u : Finset β) (hi : i ∉ u) (b : Bool) :
      bitMon F u (update x i b) = bitMon F u x := by
    refine prod_congr rfl ?_
    intro j hj
    rw [update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  change bitMon F s (update x i true) - bitMon F s (update x i false) = _
  by_cases hi : i ∈ s
  · have factor (b : Bool) :
        bitMon F s (update x i b) = (if b then (1 : F) else 0) * bitMon F (s.erase i) x := by
      rw [← stable _ (notMem_erase i s) b]
      unfold bitMon
      rw [← mul_prod_erase _ _ hi, update_self]
    simp [factor, hi]
  · simp [stable s hi, hi]

/-- Using the strict degree inequality also handles degree zero. -/
private theorem bitDiff_mem {t : ℕ} {f : (β → Bool) → F} (hf : f ∈ rm F t)
    (i : β) (U : Submodule F ((β → Bool) → F))
    (hU : ∀ s : Finset β, s.card < t → bitMon F s ∈ U) :
    bitDiff i f ∈ U := by
  have h : rm (β := β) F t ≤ U.comap (bitDiff i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    change bitDiff i (bitMon F s) ∈ U
    rw [bitDiff_monomial]
    split
    next hi =>
      apply hU
      exact lt_of_lt_of_le (card_erase_lt_of_mem hi) hs
    next => exact U.zero_mem
  exact h hf

variable [Fintype β]

private theorem bitDiff_zero_constant {f : (β → Bool) → F} (hd : ∀ i, bitDiff i f = 0)
    (x y : β → Bool) : f x = f y := by
  suffices ∀ s : Finset β, ∀ z : β → Bool, (∀ i ∉ s, z i = y i) → f z = f y from
    this univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    rw [show z = y by funext i; exact hz i (by simp)]
  | insert i s _ ih =>
    intro z hz
    have he : f (update z i true) = f (update z i false) :=
      sub_eq_zero.mp (congrFun (hd i) z)
    have h : f (update z i (z i)) = f (update z i (y i)) := by
      cases z i <;> cases y i <;> first | rfl | exact he | exact he.symm
    rw [update_eq_self] at h
    refine h.trans (ih _ ?_)
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    · rw [update_of_ne hji]
      exact hz j (by simp [hji, hj])

private theorem bitDiff_weight (i : β) (f : (β → Bool) → F) :
    Fintype.card {x // bitDiff i f x ≠ 0} ≤ Fintype.card {x // f x ≠ 0} * 2 := by
  rw [Fintype.card_subtype, Fintype.card_subtype, mul_two]
  let S := univ.filter (fun x => f x ≠ 0)
  let B (b : Bool) := S.image (fun x => update x i b)
  have cover (x : β → Bool) (b : Bool) (hb : f (update x i b) ≠ 0) : x ∈ B true ∪ B false := by
    have h : x ∈ B (x i) := by
      refine mem_image.mpr ⟨update x i b, mem_filter.mpr ⟨mem_univ _, hb⟩, ?_⟩
      rw [update_idem, update_eq_self]
    cases e : x i <;> rw [e] at h
    · exact mem_union_right _ h
    · exact mem_union_left _ h
  refine le_trans ?_ ((card_union_le (B true) (B false)).trans
    (Nat.add_le_add card_image_le card_image_le))
  apply card_le_card
  intro x hx
  have h : f (update x i true) - f (update x i false) ≠ 0 := (mem_filter.mp hx).2
  by_cases ht : f (update x i true) = 0
  · exact cover x false (fun e => h (by rw [ht, e, sub_zero]))
  · exact cover x true ht

/-- Every nonzero degree-`t` word over an arbitrary field is supported on at least
`2 ^ (Fintype.card β - t)` points of the Boolean cube. -/
theorem rm_distance {t : ℕ} {f : (β → Bool) → F} (hf : f ∈ rm F t) (hne : f ≠ 0) :
    2 ^ (Fintype.card β - t) ≤ Fintype.card {x // f x ≠ 0} := by
  induction t using Nat.strong_induction_on generalizing f with
  | h t ih =>
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    change f x ≠ 0 at hx
    by_cases ht : Fintype.card β ≤ t
    · rw [Nat.sub_eq_zero_of_le ht, pow_zero]
      exact @Fintype.card_pos _ _ ⟨⟨x, hx⟩⟩
    by_cases hd : ∀ i, bitDiff i f = 0
    · have hall (y : β → Bool) : f y ≠ 0 := by rwa [bitDiff_zero_constant hd y x]
      rw [Fintype.card_subtype, filter_true_of_mem (fun y _ => hall y), card_univ,
        Fintype.card_fun, Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    obtain ⟨i, hi⟩ := not_forall.mp hd
    cases t with
    | zero =>
      have hz := bitDiff_mem hf i ⊥ (by intro s hs; omega)
      exact (hi hz).elim
    | succ k =>
      have hm : bitDiff i f ∈ rm F k :=
        bitDiff_mem hf i (rm F k) (fun s hs =>
          Submodule.subset_span ⟨s, Nat.le_of_lt_succ hs, rfl⟩)
      have hw := (ih k (Nat.lt_succ_self k) hm hi).trans (bitDiff_weight i f)
      rw [show Fintype.card β - k = (Fintype.card β - k.succ).succ by omega,
        pow_succ] at hw
      exact Nat.le_of_mul_le_mul_right hw (by decide)

private theorem pow_seventeen_le (b : ℕ) (hb : 32 ≤ b) :
    17 ^ b ≤ 2 ^ (b / 4) * 16 ^ (b - b / 32) := by
  apply (Nat.pow_le_pow_iff_left (n := 10) (by decide)).mp
  calc
    (17 ^ b) ^ 10 = (17 ^ 10) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b]
    _ ≤ (2 * 16 ^ 10) ^ b := Nat.pow_le_pow_left (by norm_num) b
    _ = 2 ^ (b + (4 * 10) * b) := by
      rw [mul_pow, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
        Nat.mul_assoc]
    _ ≤ 2 ^ ((b / 4 + 4 * (b - b / 32)) * 10) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ (b / 4) * 16 ^ (b - b / 32)) ^ 10 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]

omit [Fintype β] in
theorem card_small_subsets (u : Finset β) :
    (u.powerset.filter (fun s => s.card ≤ u.card / 32)).card ≤ 2 ^ (u.card / 4) := by
  by_cases hb : u.card < 32
  · rw [Nat.div_eq_of_lt hb]
    simp [filter_eq', Nat.one_le_iff_ne_zero]
  let A := u.powerset.filter (fun s => s.card ≤ u.card / 32)
  apply Nat.le_of_mul_le_mul_right (c := 16 ^ (u.card - u.card / 32)) _ (by positivity)
  calc
    A.card * 16 ^ (u.card - u.card / 32) = ∑ _s ∈ A, 16 ^ (u.card - u.card / 32) := by
      simp
    _ ≤ ∑ s ∈ A, 16 ^ (u \ s).card := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hsub, hcard⟩ := mem_filter.mp hs
      rw [card_sdiff_of_subset (mem_powerset.mp hsub)]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hcard _)
    _ ≤ ∑ s ∈ u.powerset, 16 ^ (u \ s).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = 17 ^ u.card := by
      simpa using (Finset.prod_add (fun _ => (1 : ℕ)) (fun _ => 16) u).symm
    _ ≤ 2 ^ (u.card / 4) * 16 ^ (u.card - u.card / 32) :=
      pow_seventeen_le _ (le_of_not_gt hb)

/-- At degree `⌊b / 32⌋`, the dimension is at most `2 ^ ⌊b / 4⌋` for every
block length `b` and every field. -/
theorem finrank_rm_le (β F : Type) [Fintype β] [Field F] :
    Module.finrank F (rm (β := β) F (Fintype.card β / 32)) ≤ 2 ^ (Fintype.card β / 4) := by
  let A := (univ : Finset β).powerset.filter (fun s => s.card ≤ Fintype.card β / 32)
  have h : rm (β := β) F (Fintype.card β / 32) = Submodule.span F ↑(A.image (bitMon F)) := by
    unfold rm
    congr 1
    ext g
    simp [A, eq_comm]
  rw [h]
  refine (finrank_span_finset_le_card (R := F) _).trans (card_image_le.trans ?_)
  simpa [A] using card_small_subsets (univ : Finset β)

end Ramsey
