module
public import Ramsey.Retention
public import Ramsey.Interpolate
public import Ramsey.CodeBounds

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J T : Finset ι} {f : Arr ι X F}
variable {G : Family ι X}

variable [Fintype ι] [Fintype X] [DecidableEq X]


/-- An erasure form of the code distance. -/
def Distance (U : Submodule F (X → F)) (d : ℕ) : Prop :=
  ∀ T : Finset X, T.card < d → ∀ u ∈ U, (∀ v ∉ T, u v = 0) → u = 0

theorem rm_erasure {β : Type} [Fintype β] (F : Type) [Field F] (t : ℕ) :
    Distance (rm (β := β) F t) (2 ^ (Fintype.card β - t)) := by
  classical
  intro T ht f hf hv
  by_contra hn
  have hsub : Finset.univ.filter (fun v => f v ≠ 0) ⊆ T := fun v h =>
    by_contra fun h' => (Finset.mem_filter.mp h).2 (hv _ h')
  have h := rm_distance hf hn
  rw [Fintype.card_subtype] at h
  exact (not_le_of_gt ht) (h.trans (Finset.card_le_card hsub))

omit [Fintype ι] [Fintype X] [DecidableEq X] in
theorem gate_mix (c : X → F) (hi : i ∉ J) (hf : f ∈ mix U G S J) :
    gate i c f ∈ mix U G S J := by
  obtain ⟨g, hg, p, hp, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨_, ?_, _, gate_lows _ hi hp, rfl⟩
  intro a ha
  rw [gate_apply, hg a ha, mul_zero]

/-- Interpolation keeps the modulus fixed. Therefore some *unused* evaluation
still sees a fraction of the remaining rank, even for a chosen subspace. -/
theorem eval_fraction {d : ℕ} {L : ℝ} (hd : d ≤ Fintype.card X)
    (hL : (Module.finrank F U : ℝ) ≤ L) (hdist : Distance U d)
    (hi : i ∉ J) (G : Family ι X) (S : Finset ι)
    (R : Submodule F (Arr ι X F)) (hR : R ≤ low U i)
    (T : Finset X) (ht : T.card < d) :
    ∃ v ∉ T, qr R (mix U G S J) ≤ L * qr (R.map (freeze i v)) (mix U G S J) := by
  classical
  let N := mix U G S J
  let E := Finset.univ \ T
  have hE : E.Nonempty := by
    obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < (Finset.univ : Finset X).card from by simpa using ht.trans_le hd)
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hv'⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image E
    (fun x => qr (R.map (freeze i x)) N) hE
  have hsep : ∀ u ∈ U, (∀ x ∈ E, u x = 0) → u = 0 :=
    fun u hu he => hdist T ht u hu (fun x hx => he x
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
  obtain ⟨A, hA, hdim, c, hc⟩ := interpolation hsep
  let M := fun x => N.comap (freeze i x)
  have hdetect : R ⊓ (⨅ x ∈ A, M x) ≤ N := by
    intro f hf
    have he : f = ∑ x ∈ A, gate i (fun y => c y x) (freeze i x f) := by
      funext a
      rw [Finset.sum_apply]
      have h := hc _ (hR hf.1 a) (a i)
      simpa only [update_eq_self, gate_apply, freeze_apply] using h
    rw [he]
    exact N.sum_mem fun x hx => gate_mix _ hi
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hf.2 x) hx)
  refine ⟨v, (Finset.mem_sdiff.mp hv).2, (qr_le_sum A M hdetect).trans ?_⟩
  calc
    _ ≤ ∑ _ ∈ A, qr (R.map (freeze i v)) N := by
      apply Finset.sum_le_sum
      intro x hx
      rw [show M x = N.comap (freeze i x) by rfl, qr_comap]
      exact hmax x (hA hx)
    _ = (A.card : ℝ) * qr (R.map (freeze i v)) N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hdim).trans hL)
      (qr_nonneg _ _)

end Ramsey
