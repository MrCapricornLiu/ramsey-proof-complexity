module
public import Ramsey.Simultaneous.History
public import Ramsey.RowRank

/-! # Detecting on the rows selected by a partial history -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

variable {ι X Y F : Type} [DecidableEq ι] [DecidableEq X] [Field F]
    {i : ι} {S J : Finset ι} {U : Submodule F (X → F)}
    (P : ι → Y → Prop) (a : Sample ι X Y)

/-- Set read membership as an extra mark for just one part. -/
def part (i : ι) (T : Finset X) (w : X → Row ι X Y) : Family ι X :=
  thin (sampled P (update a i w)) {i} (fun v => v ∈ T) (fun _ v => v)

omit [DecidableEq X] in
theorem part_erase (i : ι) (T : Finset X) (w : X → Row ι X Y) :
    (part P a i T w).K (S.erase i) = (sampled P a).K (S.erase i) := by
  funext x
  apply propext
  change ( (sampled P (update a i w)).K _ x ∧ _ ) ↔ _
  rw [sampled_update_notMem P a w (notMem_erase i S)]
  refine ⟨And.left, fun h => ⟨h,fun j hj he => ?_⟩⟩
  exact ((mem_erase.mp hj).1 (mem_singleton.mp he)).elim

theorem part_le (hi : i ∈ S) (T : Finset X) (w σ : X → Row ι X Y) (x : ι → X) :
    (part P a i T w).K S x → (sampled P (update a i (patch T w σ))).K S x := by
  intro h
  have hv : x i ∈ T := h.2 i hi (mem_singleton_self _)
  have hh (u : X → Row ι X Y) := sampled_update_mem P a u hi (x i) x
  simp only [update_eq_self] at hh
  rw [hh,show patch T w σ (x i) = w (x i) by simp [patch,hv]]
  exact (hh w).mp h.1

theorem extend (hi : i ∈ S) {T : Finset X} {w : X → Row ι X Y}
    (hd : Detects U (part P a i T w) S i J) (σ : X → Row ι X Y) :
    Detects U (sampled P (update a i (patch T w σ))) S i J := by
  unfold Detects at hd ⊢
  rw [part_erase] at hd
  rw [sampled_update_notMem P a _ (notMem_erase i S)]
  exact (inf_le_inf_left _ (mix_le U (part_le P a hi T w σ) le_rfl)).trans hd

variable [Fintype X]

omit [DecidableEq X] in
theorem from_left (hi : i ∈ S) (hj : i ∉ J) (T : Finset X) (w : X → Row ι X Y)
    (hz : left (low U i) (rowKer P a U S J i) T w ≤
      mix U (sampled P a) (S.erase i) J) :
    Detects U (part P a i T w) S i J := by
  unfold Detects
  rw [part_erase]
  refine le_trans (inf_le_inf_left _ ?_) hz
  apply le_iInf₂
  intro v hv
  rw [rowKer]
  split
  · rename_i hp
    intro f hf
    obtain ⟨g,hg,p,hp',rfl⟩ := Submodule.mem_sup.mp hf
    rw [Submodule.mem_comap,map_add]
    refine Submodule.mem_sup.mpr ⟨_,?_,_,freeze_lows _ hj hp',rfl⟩
    intro x hx
    refine hg _ ⟨(sampled_update_mem P a w hi v x).mpr ⟨hp,hx⟩,fun j _ he => ?_⟩
    obtain rfl := mem_singleton.mp he
    simpa using hv
  exact le_top

end Ramsey.Simultaneous
