module
public import Ramsey.Palette.Defs

@[expose] public section

/-! # Detection is equivalent to exact decomposition of local cancellations

The criterion has a description with no distinguished index. A sum of low
terms vanishing on a legal tuple set must split into terms vanishing on
the corresponding one-position deletions. All subcollections are tested.
-/
noncomputable section
namespace Ramsey.Palette

variable {ι X F : Type} [DecidableEq ι] [Field F] {U : Submodule F (X → F)}
variable {G : Family ι X} {S D : Finset ι}

/-- Relations in which each low term already vanishes when the
corresponding position is omitted. -/
def splitSpace (U : Submodule F (X → F)) (G : Family ι X) (S D : Finset ι) :
    Submodule F (Arr ι X F) :=
  ⨆ i ∈ D, vanish F (G.K (S.erase i)) ⊓ low U i

theorem split_subset (U : Submodule F (X → F)) (G : Family ι X) (S D : Finset ι) :
    splitSpace U G S D ≤ vanish F (G.K S) ⊓ lows U D :=
  iSup₂_le fun i hi => inf_le_inf
    (vanish_mono F (fun _ => G.shrink (Finset.erase_subset i S))) (low_le_lows U hi)

theorem split_eq [Fintype X] (h : Regular U G S) (hd : D ⊆ S) :
    vanish F (G.K S) ⊓ lows U D = splitSpace U G S D := by
  refine le_antisymm ?_ (split_subset _ _ _ _)
  induction D using Finset.induction_on with
  | empty => simp [lows]
  | @insert i D hi ih =>
    have hiS := hd (Finset.mem_insert_self _ _)
    have hs : D ⊆ S := fun _ ht => hd (Finset.mem_insert_of_mem ht)
    have hdel : D ⊆ S.erase i := fun j hj => Finset.mem_erase.mpr
      ⟨fun e => hi (e ▸ hj), hs hj⟩
    rw [lows_insert]
    intro f hf
    obtain ⟨p,hp,w,hw,he⟩ := Submodule.mem_sup.mp hf.2
    have hh : p ∈ mix U G (S.erase i) D := by
      apply h i hiS D hdel
      exact ⟨hp, Submodule.mem_sup.mpr ⟨f,hf.1,-w,(lows U D).neg_mem hw,by rw [← he]; abel⟩⟩
    obtain ⟨b,hb,z,hz,heb⟩ := Submodule.mem_sup.mp hh
    let g := along i (codeProj U) b
    have hgb : g ∈ vanish F (G.K (S.erase i)) :=
      along_vanish _ (G.free (Finset.notMem_erase i S)) hb
    have hgs : g ∈ vanish F (G.K S) :=
      vanish_mono F (fun _ => G.shrink (Finset.erase_subset i S)) hgb
    have hg : g ∈ splitSpace U G S (insert i D) :=
      (le_iSup₂_of_le i (Finset.mem_insert_self i D) le_rfl :
        vanish F (G.K (S.erase i)) ⊓ low U i ≤ splitSpace U G S (insert i D))
        ⟨hgb,project_low _ _ _⟩
    have hr : f - g ∈ lows U D := by
      have heq : g + along i (codeProj U) z = p := by
        rw [← project_fixed hp]
        exact (map_add _ _ _).symm.trans (congrArg _ heb)
      have heq' : f - g = along i (codeProj U) z + w := by rw [← he, ← heq]; abel
      rw [heq']
      exact Submodule.add_mem _ (along_lows _ hi hz) hw
    have hsub : splitSpace U G S D ≤ splitSpace U G S (insert i D) :=
      iSup₂_le fun j hj => le_iSup₂_of_le j (Finset.mem_insert_of_mem hj) le_rfl
    have hrem := hsub (ih hs (show f - g ∈ _ ⊓ lows U D from
      ⟨Submodule.sub_mem _ hf.1 hgs,hr⟩))
    simpa using Submodule.add_mem _ hrem hg

/-- The reverse implication does not use interpolation or projection. -/
theorem regular_of_split (h : ∀ D ⊆ S, vanish F (G.K S) ⊓ lows U D = splitSpace U G S D) :
    Regular U G S := by
  intro i hi J hj f hf
  let M := mix U G (S.erase i) J
  have hw : lows U J ≤ M := le_sup_right
  obtain ⟨b,hb,w,hw',he⟩ := Submodule.mem_sup.mp hf.2
  have hd : insert i J ⊆ S :=
    Finset.insert_subset hi (hj.trans (Finset.erase_subset i S))
  have hsplit : b ∈ splitSpace U G S (insert i J) := by
    rw [← h _ hd, lows_insert]
    exact ⟨hb, Submodule.mem_sup.mpr ⟨f,hf.1,-w,(lows U J).neg_mem hw',by rw [← he]; abel⟩⟩
  have hh : splitSpace U G S (insert i J) ≤ M := by
    refine iSup₂_le fun j hj' => ?_
    rcases Finset.mem_insert.mp hj' with rfl | hj'
    · exact inf_le_left.trans le_sup_left
    · exact inf_le_right.trans ((low_le_lows U hj').trans hw)
  rw [← he]
  exact M.add_mem (hh hsplit) (hw hw')

theorem regular_iff_split [Fintype X] :
    Regular U G S ↔ ∀ D ⊆ S, vanish F (G.K S) ⊓ lows U D = splitSpace U G S D :=
  ⟨fun h _ => split_eq h, regular_of_split⟩

end Ramsey.Palette
