module
public import Ramsey.Evaluate

@[expose] public section
/-! # Descent forces detection with all remaining coordinates low -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {G : Family ι X}
variable {S J : Finset ι} {q : ℕ} {f : Arr ι X F}

/-- Freezing the coordinates outside S makes each low summand belong
to a box missing at least one coordinate of S. -/
private theorem slice_part (hu : (1 : X → F) ∈ U) (hs : S.card = q + 1)
    (hf : f ∈ lows U S) (y : ι → X) :
    (fun a => f (S.piecewise a y)) ∈ boxSpace U S ⊓ widthSpace U q := by
  let L : Arr ι X F →ₗ[F] Arr ι X F := LinearMap.funLeft F F (fun a => S.piecewise a y)
  have hb (g : Arr ι X F) : L g ∈ boxSpace U S := by
    refine mem_box.mpr fun j hj a => ?_
    have he (v : X) : S.piecewise (update a j v) y = S.piecewise a y :=
      S.piecewise_congr (fun k hk => update_of_ne (fun e : k = j => hj (e ▸ hk)) _ _)
        (fun _ _ => rfl)
    change (fun v => g (S.piecewise (update a j v) y)) ∈ U
    simp only [he]
    simpa [Pi.smul_def] using U.smul_mem (g (S.piecewise a y)) hu
  refine ⟨hb f, ?_⟩
  suffices lows U S ≤ (widthSpace U q).comap L from this hf
  refine iSup₂_le fun j hj g hg => ?_
  have hc : (S.erase j).card ≤ q := by rw [Finset.card_erase_of_mem hj, hs]; omega
  apply box_le_width U hc
  refine mem_box.mpr fun k hk => ?_
  by_cases e : k = j
  · subst k
    intro a
    change (fun v => g (S.piecewise (update a j v) y)) ∈ U
    simp only [← Finset.update_piecewise_of_mem _ _ _ hj]
    exact hg _
  exact mem_box.mp (hb g) k (fun h => hk (Finset.mem_erase.mpr ⟨e, h⟩))

/-- Recover a function from its slices one free coordinate at a time. -/
private theorem mix_of_slices [Fintype ι] [Fintype X] (hj : J ⊆ S)
    (h : ∀ y, (fun a => f (S.piecewise a y)) ∈ mix U G J J) :
    f ∈ mix U G J J := by
  classical
  have ht (T : Finset ι) : ∀ y, (fun a => f ((T ∪ S).piecewise a y)) ∈ mix U G J J := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.empty_union]; exact h
    | @insert j T _ ih =>
      intro y
      rw [Finset.insert_union]
      by_cases hjs : j ∈ T ∪ S
      · rw [Finset.insert_eq_of_mem hjs]
        exact ih y
      have hj' : j ∉ J := fun h' => hjs (Finset.mem_union_right T (hj h'))
      have he : (fun a => f ((insert j (T ∪ S)).piecewise a y)) =
          ∑ x : X, gate j (Pi.single x (1 : F))
            (fun a => f ((T ∪ S).piecewise a (update y j x))) := by
        funext a
        simp [Finset.sum_apply, gate_apply, Pi.single_apply, Finset.piecewise_insert,
          ← Finset.update_piecewise_of_notMem _ _ _ hjs]
      rw [he]
      exact Submodule.sum_mem _ fun x _ => gate_mix _ hj' (ih (update y j x))
  cases isEmpty_or_nonempty (ι → X) with
  | inl _ => rw [Subsingleton.elim f 0]; exact Submodule.zero_mem _
  | inr h' =>
    have hu := ht Finset.univ h'.some
    rw [Finset.union_eq_left.mpr (Finset.subset_univ S)] at hu
    simpa using hu

/-- At support size q+1, descent implies the case `J = S.erase i` of detection
for every constraint family. The ambient set may strictly contain S. -/
theorem full_of_descent {ι X F : Type} [DecidableEq ι] [Fintype ι] [Fintype X] [Field F]
    {U : Submodule F (X → F)} {G : Family ι X} {q : ℕ} {S : Finset ι} {i : ι}
    (hu : (1 : X → F) ∈ U) (hs : S.card = q + 1) (hi : i ∈ S)
    (h : idealSpace U G (q+1) ⊓ widthSpace U q ≤ idealSpace U G q) :
    Detects U G S i (S.erase i) := by
  intro f hf
  obtain ⟨p, hp, w, hw, he⟩ := Submodule.mem_sup.mp hf.2
  have hl : p ∈ lows U S := by
    have hw' : lows U (S.erase i) ≤ lows U S :=
      iSup₂_le fun _ hj => low_le_lows U (Finset.mem_of_mem_erase hj)
    simpa [← he] using (lows U S).sub_mem (low_le_lows U hi hf.1) (hw' hw)
  have hq : (S.erase i).card = q := by rw [Finset.card_erase_of_mem hi, hs]; omega
  have hm : idealSpace U G q ≤ mix U G (S.erase i) (S.erase i) := by
    refine iSup₂_le fun T ht => ?_
    by_cases e : T = S.erase i
    · subst T
      exact inf_le_left.trans le_sup_left
    exact inf_le_right.trans ((part_others U (ht.trans_eq hq.symm) e).trans le_sup_right)
  rw [← he]
  refine Submodule.add_mem _ ?_ ((show lows U (S.erase i) ≤ mix U G (S.erase i) (S.erase i)
    from le_sup_right) hw)
  apply mix_of_slices (Finset.erase_subset i S)
  intro y
  obtain ⟨hb, hw'⟩ := slice_part hu hs hl y
  refine hm (h ⟨part_le_ideal U G hs.le ⟨?_, hb⟩, hw'⟩)
  intro a ha
  exact hp _ (G.locality (fun j hj => (S.piecewise_eq_of_mem a y hj).symm) ha)

end Ramsey.Palette
