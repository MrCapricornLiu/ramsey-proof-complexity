module
public import Ramsey.Scale.Contraction

/-! # Two passes using the rank power and a single error threshold -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
open Ramsey.Simultaneous
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

variable {b D l L : ℕ} {g N e : ℝ}
variable {Y : Type} [Fintype Y] [Nonempty Y]
    (P : ι → Y → Prop) (a : Sample ι (β → Bool) Y)

/-- After the fixed history, read D more rows in one field. If the
induced partial test passes, use a continuation whose risk is at most q. -/
theorem round (F : Type) [Field F] (ctrl : Controls ι (rm (β:=β) F l) (2*D) L N)
    (hi : i ∈ S) (hj : i ∉ J)
    (hp : 4*g * factor b ^ (S.erase i).card ≤ rate (P i))
    (hg : 0 ≤ g) (hg' : g ≤ 1) (he : 0 ≤ e)
    (keep : Keeps b (sampled P a) l (S.erase i) J (S.erase i) e)
    (d : ℕ) (hd : d ≤ 2*D)
    (B : ((β → Bool) → Row ι (β → Bool) Y) → Prop)
    {q : ℝ} (hq : 0 ≤ q)
    (finish : ∀ (T : Finset (β → Bool)) w, T.card ≤ d → Detects (rm F l) (Simultaneous.part P a i T w) S i J →
      (𝔼 σ, flag (B (patch T w σ))) ≤ q)
    (T : Finset (β → Bool)) (w : (β → Bool) → Row ι (β → Bool) Y) (ht : T.card+D ≤ d) :
    (𝔼 σ, flag (B (patch T w σ))) ≤ (1-g)^D * N^L + 2 * e + q := by
  let U := rm (β:=β) F l
  let M := mix U (sampled P a) (S.erase i) J
  let C := rowKer P a U S J i
  have hρ := sub_nonneg.mpr hg'
  have hn : 0 ≤ N := zero_le_one.trans ctrl.npos
  by_cases htiny : e < 1/2
  · have step := row_step P a F ctrl hj hp hg htiny keep d hd
    have hf := continue_bound (low U i) C M B hρ hq step
      (fun T w hT hz => finish T w hT (from_left P a hi hj T w hz)) D T w ht
    refine hf.trans (add_le_add_left ?_ _)
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (qr_nonneg _ _)
      (qr_cap _ _ ctrl.cap) _) (pow_nonneg hρ D)
  apply expect_le univ_nonempty
  intro σ _
  apply le_trans (show flag (B (patch T w σ)) ≤ 1 by unfold flag; split <;> norm_num)
  have h₀ : 0 ≤ (1-g)^D*N^L := by positivity
  linarith

theorem conditional
    (ctrl : ∀ (F : Type) [Field F], Controls ι (rm (β:=β) F l) (2*D) L N)
    (hi : i ∈ S) (hj : i ∉ J)
    (hp : 4*g * factor b ^ (S.erase i).card ≤ rate (P i))
    (hg : 0 ≤ g) (hg' : g ≤ 1) (he : 0 ≤ e)
    (keep : Keeps b (sampled P a) l (S.erase i) J (S.erase i) e) :
    (𝔼 w, flag (missed l (sampled P (update a i w)) S i J)) ≤
      (1+(count ι β:ℝ))*((1-g)^D * N^L + 2 * e) := by
  let z := (1-g)^D * N^L + 2 * e
  have hz : 0 ≤ z := by
    have hn : 0 ≤ N := zero_le_one.trans (ctrl ℚ).npos
    have hh := sub_nonneg.mpr hg'
    unfold z; positivity
  let B := fun w => missed l (sampled P (update a i w)) S i J
  have finish (T : Finset (β → Bool)) (w : (β → Bool) → Row ι (β → Bool) Y)
      (hT : T.card ≤ D) (hr : Detects (rm ℚ l) (Simultaneous.part P a i T w) S i J) :
      (𝔼 σ, flag (B (patch T w σ))) ≤ count ι β * z := by
    obtain ⟨E,hE,hp'⟩ := exceptions hr
    refine union (fun σ => sampled P (update a i (patch T w σ))) hz ?_ E hE
      (fun σ F _ he' => extend P a hi (hp' F he') σ)
    intro F _
    have hu := round P a F (ctrl F) hi hj hp hg hg' he keep (2*D) le_rfl
      (fun w => ¬ Detects (rm F l) (sampled P (update a i w)) S i J) (le_refl 0)
      (fun U u _ ha => expect_le univ_nonempty fun σ _ =>
        le_of_eq (ite_eq_right (not_not.mpr (extend P a hi ha σ)))) T w (by omega)
    simpa only [add_zero] using hu
  have hu := round P a ℚ (ctrl ℚ) hi hj hp hg hg' he keep D (by omega) B
    (mul_nonneg (Nat.cast_nonneg (count ι β)) hz) finish ∅ (a i) (by simp)
  have heq (σ : (β → Bool) → Row ι (β → Bool) Y) : patch ∅ (a i) σ = σ := by
    funext x; simp [patch]
  rw [add_mul,one_mul]
  simpa only [heq] using hu

end Ramsey.Scale
