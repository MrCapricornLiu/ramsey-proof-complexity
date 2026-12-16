module
public import Ramsey.Evaluate
public import Ramsey.Expose
public import Ramsey.Adaptive
public import Ramsey.Bounds

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J T : Finset ι} {f : Arr ι X F}
variable {Y : Type} (P : ι → Y → Prop) (a : Sample ι X Y)
variable [Fintype X]

open scoped Classical in
/-- The frozen array at an active label must vanish modulo the low spaces
on the corresponding random link. Inactive labels impose no constraint. -/
def rowKer (U : Submodule F (X → F)) (S J : Finset ι) (i : ι)
    (v : X) (y : Row ι X Y) : Submodule F (Arr ι X F) :=
  if P i y.1 then
    (mix U (thin (sampled P a) (S.erase i) half (nbr a i v y.2))
      (S.erase i) J).comap (freeze i v)
  else ⊤

theorem keep_old (hj : i ∉ J) (v : X) (y : Row ι X Y) :
    mix U (sampled P a) (S.erase i) J ≤ rowKer P a U S J i v y := by
  classical
  rw [rowKer]
  split
  · intro f hf
    obtain ⟨g, hg, p, hp, rfl⟩ := Submodule.mem_sup.mp hf
    rw [Submodule.mem_comap, map_add]
    refine Submodule.mem_sup.mpr ⟨_, ?_, _, freeze_lows _ hj hp, rfl⟩
    intro x hx
    exact hg _ ((sampled P a).free (Finset.notMem_erase i S) x hx.1 v)
  · exact le_top

theorem rows_suffice (hi : i ∈ S) (hj : i ∉ J) (A : X → Row ι X Y) :
    mix U (sampled P (update a i A)) S J ≤ ⨅ v, rowKer P a U S J i v (A v) := by
  classical
  apply le_iInf
  intro v
  rw [rowKer]
  split
  · rename_i hv
    intro f hf
    obtain ⟨g, hg, p, hp, rfl⟩ := Submodule.mem_sup.mp hf
    rw [Submodule.mem_comap, map_add]
    refine Submodule.mem_sup.mpr ⟨_, ?_, _, freeze_lows _ hj hp, rfl⟩
    intro x hx
    exact hg _ ((sampled_update_mem P a A hi v x).mpr ⟨hv, hx⟩)
  · exact le_top

variable [Fintype ι]

theorem fail_le_rank (U : Submodule F (X → F)) (hi : i ∈ S) (hj : i ∉ J)
    (A : X → Row ι X Y) :
    flag (¬ Detects U (sampled P (update a i A)) S i J) ≤
      qr (low U i ⊓ ⨅ v, rowKer P a U S J i v (A v)) (mix U (sampled P a) (S.erase i) J) := by
  unfold flag
  split
  · rename_i hn
    apply one_le_qr_of_not_le
    intro h
    apply hn
    unfold Detects
    rw [sampled_update_notMem P a A (Finset.notMem_erase i S)]
    exact (inf_le_inf_left _ (rows_suffice P a hi hj A)).trans h
  · exact qr_nonneg _ _

theorem row_loss (R : Submodule F (Arr ι X F)) (U : Submodule F (X → F))
    (S J : Finset ι) (i : ι) (v : X) (y : Row ι X Y) :
    qr R (rowKer P a U S J i v y) =
      flag (P i y.1) * qr (R.map (freeze i v))
        (mix U (thin (sampled P a) (S.erase i) half (nbr a i v y.2)) (S.erase i) J) := by
  classical
  by_cases h : P i y.1
  · simp [rowKer, flag, h, qr_comap]
  · simp [rowKer, flag, h, qr_eq_zero_of_le (le_top : R ≤ ⊤)]

variable [Fintype Y] [DecidableEq X]

theorem step_eq (R : Submodule F (Arr ι X F)) (U : Submodule F (X → F))
    (S : Finset ι) (i : ι) (hj : i ∉ J) (v : X) [Nonempty Y] :
    (𝔼 y, qr (R ⊓ rowKer P a U S J i v y) (mix U (sampled P a) (S.erase i) J)) =
      qr R (mix U (sampled P a) (S.erase i) J) - rate (P i) *
        (𝔼 w : Mask ι X Bool, qr (R.map (freeze i v))
          (mix U (thin (sampled P a) (S.erase i) half w) (S.erase i) J)) := by
  have he : ∀ y : Row ι X Y,
      R ⊓ mix U (sampled P a) (S.erase i) J ≤ rowKer P a U S J i v y :=
    fun y => inf_le_right.trans (keep_old P a hj v y)
  simp_rw [fun y => qr_inf_eq_sub (he y), row_loss]
  let f := fun w => qr (R.map (freeze i v))
    (mix U (thin (sampled P a) (S.erase i) half w) (S.erase i) J)
  rw [Finset.expect_sub_distrib, Fintype.expect_const]
  congr 1
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [← Finset.mul_expect]
  rw [← Finset.expect_mul, expect_nbr a i v f]
  rfl

end Ramsey
