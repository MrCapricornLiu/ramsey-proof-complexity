module
public import Ramsey.Coordinate

@[expose] public section
noncomputable section
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J : Finset ι} {f : Arr ι X F}

variable {G : Family ι X} {q : ℕ}

theorem box_le_width (U : Submodule F (X → F)) (h : S.card ≤ q) :
    boxSpace U S ≤ widthSpace U q :=
  le_iSup₂_of_le S h le_rfl

theorem part_le_ideal (U : Submodule F (X → F)) (G : Family ι X) (h : S.card ≤ q) :
    vanish F (G.K S) ⊓ boxSpace U S ≤ idealSpace U G q :=
  le_iSup₂_of_le S h le_rfl

theorem ideal_mono (U : Submodule F (X → F)) (G : Family ι X) :
    Monotone (idealSpace U G) :=
  fun _ _ hab => iSup₂_le fun _ hs => part_le_ideal U G (hs.trans hab)

theorem ideal_zero (U : Submodule F (X → F)) (G : Family ι X) :
    idealSpace U G 0 = ⊥ := by
  refine bot_unique (iSup₂_le fun S h f hf => ?_)
  have he : S = ∅ := by simpa using h
  subst S
  change f = 0
  exact funext (fun a => hf.1 a (G.empty a))

theorem widths_low (U : Submodule F (X → F)) (h : q < S.card) :
    widthSpace U q ≤ lows U S := by
  refine iSup₂_le fun T hT f hf => ?_
  obtain ⟨i, hi, hit⟩ := Finset.exists_mem_notMem_of_card_lt_card (hT.trans_lt h)
  exact low_le_lows U hi (mem_box.mp hf i hit)

theorem part_others (U : Submodule F (X → F)) {T : Finset ι}
    (ht : T.card ≤ S.card) (hne : T ≠ S) : boxSpace U T ≤ lows U S := by
  have : ¬ S ⊆ T := fun h => hne (Finset.eq_of_subset_of_card_le h ht).symm
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp this
  exact fun _ hf => low_le_lows U hi (mem_box.mp hf i hit)

variable [Fintype X]

/-- If a representative of one low block is already correct modulo L_J,
restore all the low coordinates outside the current color set. -/
theorem restore_outside {g : Arr ι X F}
    (hJS : J ⊆ S) (hb : g ∈ vanish F (G.K (S.erase i)))
    (hi : g ∈ low U i) (hf : f ∈ boxSpace U S) (he : f - g ∈ lows U J)
    (T : Finset ι) (ht : ∀ j ∈ T, j ∉ S) :
    ∃ p ∈ vanish F (G.K (S.erase i)), p ∈ low U i ∧
      (∀ j ∈ T, p ∈ low U j) ∧ f - p ∈ lows U J := by
  induction T using Finset.induction_on with
  | empty => exact ⟨g, hb, hi, by simp, he⟩
  | @insert j T _ ih =>
    obtain ⟨p, hp, hpi, hpt, heq⟩ := ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
    have hj := ht j (Finset.mem_insert_self _ _)
    have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    refine ⟨along j (codeProj U) p, along_vanish _ (G.free hj') hp,
      project_preserves j hpi, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact project_low _ _ _
      · exact project_preserves _ (hpt l hl)
    · have h := along_lows (i := j) (codeProj U) (fun a => hj (hJS a)) heq
      rwa [map_sub, project_fixed (mem_box.mp hf j hj)] at h

variable [Fintype ι]

/-- Eliminate low terms one at a time using the mixed detection condition. -/
theorem lower_part (hG : Regular U G S) (hs : S.card = q + 1)
    (hJS : J ⊆ S) (hf : f ∈ vanish F (G.K S) ⊓ boxSpace U S)
    (hl : f ∈ lows U J) : f ∈ idealSpace U G q := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    exact (show lows U ∅ ≤ idealSpace U G q from iSup₂_le fun _ h => False.elim (Finset.notMem_empty _ h)) hl
  | @insert i J hi ih =>
    have hiS := hJS (Finset.mem_insert_self _ _)
    have hj : J ⊆ S := fun _ h => hJS (Finset.mem_insert_of_mem h)
    have hj' : J ⊆ S.erase i := fun j h => Finset.mem_erase.mpr
      ⟨fun he => hi (he ▸ h), hj h⟩
    rw [lows_insert] at hl
    obtain ⟨p, hp, w, hw, heq⟩ := Submodule.mem_sup.mp hl
    have hp' : p ∈ vanish F (G.K (S.erase i)) ⊔ lows U J := by
      apply hG i hiS J hj'
      exact ⟨hp, Submodule.mem_sup.mpr ⟨f, hf.1, -w, (lows U J).neg_mem hw, by
        rw [← heq]; abel⟩⟩
    obtain ⟨b, hb, l, hll, hbq⟩ := Submodule.mem_sup.mp hp'
    have he : f - along i (codeProj U) b ∈ lows U J := by
      have h := (lows U J).add_mem (along_lows (codeProj U) hi hll) hw
      have e : along i (codeProj U) l = p - along i (codeProj U) b := by
        rw [eq_sub_iff_add_eq, ← map_add, add_comm l, hbq, project_fixed hp]
      rw [e] at h
      convert h using 1
      rw [← heq]
      abel
    obtain ⟨g, hg, hgi, hout, hrest⟩ :=
      restore_outside hj (along_vanish _ (G.free (Finset.notMem_erase i S)) hb)
        (project_low U i b) hf.2 he (Finset.univ \ S) (fun _ h => (Finset.mem_sdiff.mp h).2)
    have hgb : g ∈ boxSpace U (S.erase i) := by
      refine mem_box.mpr fun j h => ?_
      by_cases e : j = i
      · exact e.symm ▸ hgi
      · exact hout j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hh =>
          h (Finset.mem_erase.mpr ⟨e, hh⟩)⟩)
    have hgs : g ∈ vanish F (G.K S) ⊓ boxSpace U S :=
      ⟨fun a ha => hg a (G.shrink (Finset.erase_subset _ _) ha),
       mem_box.mpr fun j hj => hout j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    have hc : (S.erase i).card ≤ q := by rw [Finset.card_erase_of_mem hiS, hs]; omega
    have hd := ih hj (Submodule.sub_mem _ hf hgs) hrest
    have hgq := part_le_ideal U G hc (show g ∈ _ ⊓ boxSpace U _ from ⟨hg, hgb⟩)
    simpa using (idealSpace U G q).add_mem hd hgq


/-- Top-support cancellation. Every other support is low in some coordinate
of S, so a top summand that survives in a narrower sum can be eliminated. -/
theorem descend (hG : ∀ S : Finset ι, S.card = q + 1 → Regular U G S) :
    idealSpace U G (q+1) ⊓ widthSpace U q ≤ idealSpace U G q := by
  classical
  let T := Finset.univ.filter (fun S : Finset ι => S.card ≤ q + 1)
  let A := fun S : Finset ι => vanish F (G.K S) ⊓ boxSpace U S
  have he : idealSpace U G (q+1) ≤ ⨆ S ∈ T, A S := by
    refine iSup₂_le fun S hs => le_iSup₂_of_le S ?_ le_rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  intro f hf
  obtain ⟨p, ep⟩ := (Submodule.mem_iSup_finset_iff_exists_sum A f).mp (he hf.1)
  rw [← ep]
  apply Submodule.sum_mem
  intro S hst
  have hs := (Finset.mem_filter.mp hst).2
  by_cases h : S.card ≤ q
  · exact part_le_ideal U G h (p S).property
  have ht : S.card = q + 1 := by omega
  apply lower_part (hG S ht) ht (Finset.Subset.refl S) (p S).property
  have htotal : f ∈ lows U S := widths_low U (by omega : q < S.card) hf.2
  have hrest : ∑ Y ∈ T.erase S, ((p Y : A Y) : Arr ι X F) ∈ lows U S := by
    apply Submodule.sum_mem
    intro Y hy
    obtain ⟨hne, hyt⟩ := Finset.mem_erase.mp hy
    exact part_others U (S := S) (T := Y) (ht ▸ (Finset.mem_filter.mp hyt).2)
      hne (p Y).property.2
  have hdiff := (lows U S).sub_mem htotal hrest
  rw [← ep, ← Finset.sum_erase_add _ _ hst, add_sub_cancel_left] at hdiff
  exact hdiff

end Ramsey
