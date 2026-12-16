module
public import Ramsey.Sampling
public import Ramsey.Gate
public import Ramsey.Rank

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J T : Finset ι} {f : Arr ι X F}
variable {G : Family ι X}

/-- The modulus of the array-space quotient, with lows only at J. -/
def mix (U : Submodule F (X → F)) (G : Family ι X) (S J : Finset ι) :
    Submodule F (Arr ι X F) :=
  vanish F (G.K S) ⊔ lows U J

theorem mix_le {G H : Family ι X} (U : Submodule F (X → F))
    {S T J J' : Finset ι} (h : ∀ a, H.K T a → G.K S a) (hj : J ⊆ J') :
    mix U G S J ≤ mix U H T J' :=
  sup_le_sup (vanish_mono F h) (iSup₂_le fun _ hi => low_le_lows U (hj hi))

theorem mix_decompose {H : Family ι X} (h : f ∈ mix U H S J) (i : ι) :
    ∃ p ∈ low U i, p ∈ lows U J ∧ f - p ∈ mix U H S (J.erase i) := by
  by_cases hi : i ∈ J
  · have hJ : lows U J = low U i ⊔ lows U (J.erase i) := by
      rw [← lows_insert, Finset.insert_erase hi]
    rw [mix, hJ, sup_left_comm] at h
    obtain ⟨p, hp, g, hg, he⟩ := Submodule.mem_sup.mp h
    exact ⟨p, hp, low_le_lows U hi hp, by rwa [← he, add_sub_cancel_left]⟩
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rwa [sub_zero, Finset.erase_eq_of_notMem hi]

/-- Assemble the remainders by a partition of one coordinate. -/
theorem glue_slices [Fintype X] {α : Type} (H : α → Family ι X)
    (cover : ∀ v, ∃ l, ∀ a, a i = v → G.K S a → (H l).K S a)
    (hi : i ∉ J) (h : ∀ l, f ∈ mix U (H l) S J) :
    f ∈ mix U G S J := by
  classical
  have he : ∑ v : X, gate i (Pi.single v (1 : F)) f = f := by
    ext a
    simp [Finset.sum_apply, gate_apply, Pi.single_apply]
  rw [← he]
  apply Submodule.sum_mem
  intro v _
  obtain ⟨l, hl⟩ := cover v
  obtain ⟨g, hg, w, hw, heq⟩ := Submodule.mem_sup.mp (h l)
  rw [← heq, map_add]
  refine Submodule.mem_sup.mpr ⟨_, ?_, _, gate_lows _ hi hw, rfl⟩
  intro a ha
  by_cases e : a i = v
  · simp [gate_apply, hg _ (hl a e ha)]
  · simp [gate_apply, Pi.single_eq_of_ne e]

/-- Gluing across sets that share a detectable core. -/
theorem glue [Fintype X] {α : Type} [Nonempty α] (H : α → Family ι X)
    (C : Family ι X)
    (cover : ∀ v, ∃ l, ∀ a, a i = v → G.K S a → (H l).K S a)
    (sub : ∀ l a, C.K S a → (H l).K S a)
    (del : ∀ l a, (H l).K S a → C.K (S.erase i) a)
    (det : Detects U C S i (J.erase i))
    (h : ∀ l, f ∈ mix U (H l) S J) : f ∈ mix U G S J := by
  choose p hp hJ hrem using fun l => mix_decompose (h l) i
  obtain ⟨l₀⟩ := ‹Nonempty α›
  have hr : f - p l₀ ∈ mix U G S (J.erase i) := by
    apply glue_slices H cover (Finset.notMem_erase _ _)
    intro l
    have hm : ∀ z, f - p z ∈ mix U C S (J.erase i) :=
      fun z => mix_le U (sub z) (Finset.Subset.refl _) (hrem z)
    have hdiff : p l - p l₀ ∈ mix U C (S.erase i) (J.erase i) := by
      apply det
      refine ⟨Submodule.sub_mem _ (hp l) (hp l₀), ?_⟩
      have := (mix U C S (J.erase i)).sub_mem (hm l₀) (hm l)
      rwa [sub_sub_sub_cancel_left] at this
    have h' : p l - p l₀ ∈ mix U (H l) S (J.erase i) :=
      mix_le U (del l) (Finset.Subset.refl _) hdiff
    simpa using (mix U (H l) S (J.erase i)).add_mem (hrem l) h'
  have hr' : f - p l₀ ∈ mix U G S J :=
    mix_le U (fun _ ha => ha) (Finset.erase_subset i J) hr
  have hp' : p l₀ ∈ mix U G S J :=
    (show lows U J ≤ mix U G S J from le_sup_right) (hJ l₀)
  simpa using (mix U G S J).add_mem hr' hp'

end Ramsey
