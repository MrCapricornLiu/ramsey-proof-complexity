module
public import Ramsey.Descent

@[expose] public section
noncomputable section
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J : Finset ι} {f : Arr ι X F}

/-- Multiply by a scalar function of a single coordinate. -/
def gate (i : ι) (c : X → F) : Arr ι X F →ₗ[F] Arr ι X F where
  toFun f a := c (a i) * f a
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

omit [DecidableEq ι] in
theorem gate_apply (c : X → F) (a : ι → X) : gate i c f a = c (a i) * f a := rfl

theorem gate_low (c : X → F) (hne : i ≠ j) (hf : f ∈ low U j) :
    gate i c f ∈ low U j := by
  intro a
  simp only [gate_apply, update_of_ne hne]
  exact U.smul_mem (c (a i)) (hf a)

theorem gate_lows (c : X → F) (hi : i ∉ J) (hf : f ∈ lows U J) :
    gate i c f ∈ lows U J := by
  suffices lows U J ≤ (lows U J).comap (gate i c) from this hf
  exact iSup₂_le fun j hj _ hx => low_le_lows U hj
    (gate_low _ (fun e => hi (e.symm ▸ hj)) hx)

theorem gate_ideal {G : Family ι X} {q : ℕ} (c : X → F)
    (hf : f ∈ idealSpace U G q) : gate i c f ∈ idealSpace U G (q+1) := by
  suffices idealSpace U G q ≤ (idealSpace U G (q+1)).comap (gate i c) from this hf
  refine iSup₂_le fun T ht g hg => ?_
  change gate i c g ∈ idealSpace U G (q+1)
  have hcard : (insert i T).card ≤ q+1 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht)
  apply part_le_ideal U G hcard
  constructor
  · intro a ha
    rw [gate_apply, hg.1 a (G.shrink (Finset.subset_insert _ _) ha), mul_zero]
  · refine mem_box.mpr fun j hj => ?_
    have hji : j ≠ i := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
    exact gate_low c hji.symm (mem_box.mp hg.2 j (fun h => hj (Finset.mem_insert_of_mem h)))

/-- Freeze block i to one label. -/
def freeze (i : ι) (v : X) : Arr ι X F →ₗ[F] Arr ι X F :=
  along i { toFun := fun u _ => u v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem freeze_apply {v : X} (a : ι → X) : freeze i v f a = f (update a i v) := rfl

theorem freeze_lows [Fintype X] (v : X) (hi : i ∉ J) (hf : f ∈ lows U J) :
    freeze i v f ∈ lows U J :=
  along_lows _ hi hf

end Ramsey
