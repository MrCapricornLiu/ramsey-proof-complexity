module
public import Ramsey.Scale.Rounds
public import Ramsey.Scale.Rate
public import Ramsey.Simultaneous.Induction

/-! # Only the next pivot pays the small common group probability -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
open Ramsey.Simultaneous
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

variable {b r D L l : ℕ} {N : ℝ}

theorem detect (hb : 2 ≤ b) (hr : 2*r ≤ b)
    (ctrl : ∀ (F : Type) [Field F], Controls ι (rm (β:=β) F l) (2*D) L N)
    (S : Finset ι) (hs : S.card ≤ r) :
    Bound b β l S ((2:ℝ)^S.card / 2^r) (loss b r D L (Simultaneous.count ι β) N S.card) := by
  have hn := (ctrl ℚ).npos
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Y hY hY' P i hi hp hrate J hJ
    have he : (S.erase i).card + 1 = S.card := card_erase_add_one hi
    have ht : (S.erase i).card ≤ r := by omega
    have ih' : Bound b β l (S.erase i) ((2:ℝ)^S.card / 2^r / 2)
        (loss b r D L (Simultaneous.count ι β) N (S.erase i).card) := by
      rw [show (2:ℝ)^S.card / 2^r / 2 = 2^(S.erase i).card / 2^r by
        conv => lhs; rw [← he, pow_succ]
        ring]
      exact ih (S.erase i) (erase_ssubset hi) ht
    obtain ⟨e,epos,er,eb⟩ := retention hb hJ (Subset.refl (S.erase i))
      (N:=N) (fun F _ => (ctrl F).cap) (by positivity : (0:ℝ) ≤ 2^S.card / 2^r)
      (loss_nonneg _ _ _ _ _ _ hn) ih'
    have hp' : 4*gain b r * factor b^(S.erase i).card ≤ rate (P i) := by
      rw [← he] at hp
      exact (affordable hb (by omega) r).trans hp
    have hj : i ∉ J := fun hx => notMem_erase i S (hJ hx)
    have heb := eb Y P (fun j hz => by
      have hh := hrate j hz
      have hpos : (0:ℝ) ≤ 2^S.card / 2^r := by positivity
      linarith) hrate
    rw [expect_resample i (fun a => flag (missed l (sampled P a) S i J)),expect_comm]
    have hmean := expect_le_expect (s:=univ) (fun a _ =>
      conditional P a ctrl hi hj hp' (gain_range _ _).1 (gain_range _ _).2
        (epos (sampled P a)) (er (sampled P a)))
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const,← mul_expect] at hmean
    refine hmean.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left heb (by norm_num : (0:ℝ) ≤ 2))
      ((1-gain b r)^D*N^L)) (show 0 ≤ 1+(Simultaneous.count ι β:ℝ) by positivity)) ?_
    rw [← he]
    exact loss_step hb ht hn

def total (k b r D L E : ℕ) (N : ℝ) : ℝ :=
  (2:ℝ)^k*k*2^k*loss b r D L E N r

theorem all (hb : 2 ≤ b) (hr : 2*r ≤ b)
    (ctrl : ∀ (F : Type) [Field F], Controls ι (rm (β:=β) F l) (2*D) L N) :
    (𝔼 a : Sample ι (β → Bool) Unit, flag (¬ ∀ (F : Type) [Field F],
      ∀ S : Finset ι, S.card ≤ r → Regular (rm F l) (sampled (alwaysOn ι) a) S)) ≤
        total (Fintype.card ι) b r D L (Simultaneous.count ι β) N := by
  have hn := (ctrl ℚ).npos
  apply all_union (fun a => sampled (alwaysOn ι) a) (loss_nonneg b r D L _ r hn)
  intro S hs i hi J hJ
  have hp (j : ι) : (2:ℝ)^S.card / 2^r ≤ rate (alwaysOn ι j) := by
    simp only [rate,alwaysOn,flag,↓reduceIte,Fintype.expect_const]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  have hp' := div_le_self (by positivity : (0:ℝ) ≤ (2:ℝ)^S.card / 2^r)
    (by simp : 1 ≤ (b:ℝ)+1)
  exact (detect hb hr ctrl S hs Unit (alwaysOn ι) i hi (hp'.trans (hp i))
    (fun j _ => hp j) J hJ).trans (loss_mono b r D L _ hn hs)

end Ramsey.Scale
