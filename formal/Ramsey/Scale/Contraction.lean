module
public import Ramsey.Scale.History
public import Ramsey.Scale.Power
public import Ramsey.Scale.Keep
public import Ramsey.Simultaneous.Partial
public import Ramsey.Detection

/-! # The observed rank drop is bounded by the visible rank -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
open Ramsey.Simultaneous
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

variable {b L l D : ℕ} {N e g : ℝ}
variable {Y : Type} [Fintype Y] [Nonempty Y]
    (P : ι → Y → Prop) (a : Sample ι (β → Bool) Y)

theorem row_step (F : Type) [Field F] (ctrl : Controls ι (rm (β:=β) F l) (2*D) L N)
    (hj : i ∉ J) (hp : 4*g * factor b ^ (S.erase i).card ≤ rate (P i))
    (hg : 0 ≤ g) (he : e < 1/2)
    (keep : Keeps b (sampled P a) l (S.erase i) J (S.erase i) e)
    (d : ℕ) (hd : d ≤ 2*D) :
    Step (low (rm F l) i) (rowKer P a (rm F l) S J i)
      (mix (rm F l) (sampled P a) (S.erase i) J) d L (1-g) := by
  let U := rm (β:=β) F l
  let M := mix U (sampled P a) (S.erase i) J
  let C := rowKer P a U S J i
  intro T hT R hR
  obtain ⟨v,hv,hfrac⟩ := eval_fraction ctrl.dsize ctrl.dim ctrl.distance hj
    (sampled P a) (S.erase i) R hR T (hT.trans_le hd)
  refine ⟨v,hv,?_⟩
  have hCM (w : Row ι (β → Bool) Y) : R ⊓ M ≤ C v w :=
    inf_le_right.trans (keep_old P a hj v w)
  by_cases hx : R ≤ M
  · have hzero (w) : qr (R ⊓ C v w) M = 0 :=
      qr_eq_zero_of_le (inf_le_left.trans hx)
    change (𝔼 w, qr (R ⊓ C v w) M ^ L) ≤ (1-g) * qr R M ^ L
    have hl : L ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le ctrl.lpos))
    simp [hzero,qr_eq_zero_of_le hx,hl]
  let V := R.map (freeze i v)
  have hx' : 0 < qr R M := zero_lt_one.trans_le (one_le_qr_of_not_le hx)
  have hy : 1 ≤ qr V M := by
    apply one_le_qr_of_not_le
    intro h
    change qr R M ≤ L * qr V M at hfrac
    rw [qr_eq_zero_of_le h,mul_zero] at hfrac
    exact hx'.not_ge hfrac
  let f := fun w => qr R (C v w)
  have hZ (w) : qr (R ⊓ C v w) M = qr R M - f w := qr_inf_eq_sub (hCM w)
  have hf (w) : f w ≤ qr V M := by
    unfold f C
    rw [row_loss]
    unfold flag
    split
    · rw [one_mul]
      exact qr_antitone V (mix_le U (fun _ ha => ha.1) (Subset.refl _))
    · rw [zero_mul]
      exact qr_nonneg _ _
  have hd' : 2*g*qr V M ≤ 𝔼 w, f w := by
    have hh := step_eq P a R U S i hj v
    change (𝔼 w, qr (R ⊓ C v w) M) = qr R M - _ at hh
    simp_rw [hZ] at hh
    rw [expect_sub_distrib,Fintype.expect_const] at hh
    rw [sub_right_inj.mp hh]
    let q := 𝔼 w : Mask ι (β → Bool) Bool, qr V
      (mix U (thin (sampled P a) (S.erase i) half w) (S.erase i) J)
    have hn : 0 ≤ q := expect_nonneg fun _ _ => qr_nonneg _ _
    have hk : qr V M ≤ factor b ^ (S.erase i).card * q + e := keep F V
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hn)
    rw [mul_assoc]
    nlinarith [mul_nonneg hg (show 0 ≤ 2 * (factor b ^ (S.erase i).card * q) - qr V M by
      linarith)]
  change (𝔼 w, qr (R ⊓ C v w) M ^ L) ≤ (1-g) * qr R M ^ L
  simp_rw [hZ]
  exact moment hx' (zero_lt_one.trans_le hy) hfrac f (fun w => qr_nonneg _ _)
    (fun w => qr_antitone R (keep_old P a hj v w)) hf hd'

end Ramsey.Scale
