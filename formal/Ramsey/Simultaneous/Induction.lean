module
public import Ramsey.Simultaneous.Rounds

/-! # Simultaneous detection by induction on the number of parts -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {i : ι} {S J : Finset ι}

variable {r D l : ℕ} {L N : ℝ}

theorem scaled (k : ℕ) (hn : 1 ≤ N) : 1 ≤ (1+(k:ℝ))*N :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg k)) hn

theorem detect (ctrl : ∀ (F : Type) [Field F], Controls ι (rm (β:=β) F l) (2*D) L N)
    (S : Finset ι) (hs : S.card ≤ r) :
    Bound β l S ((4:ℝ)^S.card / 4^r) (loss r D L ((1+(count ι β:ℝ))*N) S.card) := by
  let A := (1+(count ι β:ℝ))*N
  have ha : 1 ≤ A := scaled _ (ctrl ℚ).npos
  have hd : 1 ≤ D := by have := (ctrl ℚ).dpos; omega
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Y hY hY' P hp i hi J hJ
    have he : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    have ht : (S.erase i).card ≤ r := by omega
    have ih' : Bound β l (S.erase i) ((4:ℝ)^S.card / 4^r / 4)
        (loss r D L A (S.erase i).card) := by
      rw [show (4:ℝ)^S.card / 4^r / 4 = 4^(S.erase i).card / 4^r by
        conv => lhs; rw [← he, pow_succ]
        ring]
      exact ih (S.erase i) (Finset.erase_ssubset hi) ht
    have heps := loss_nonneg r D (S.erase i).card (ctrl ℚ).lpos ha
    obtain ⟨e, epos, er, eb⟩ := retention hJ (Finset.Subset.refl (S.erase i))
      (N:=N) (fun F _ => (ctrl F).cap) (by positivity : (0:ℝ) ≤ 4^S.card / 4^r) heps ih'
    have hp' : (3^(S.erase i).card:ℝ) / 4^r ≤ rate (P i) := by
      refine le_trans ?_ (hp i hi)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) _)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hj : i ∉ J := fun hx => Finset.notMem_erase i S (hJ hx)
    have hrate : ∀ j ∈ S.erase i, (4:ℝ)^S.card / 4^r ≤ rate (P j) :=
      fun j hz => hp j (Finset.mem_of_mem_erase hz)
    have heb := eb Y P (fun j hz => by
      have hh := hrate j hz
      have hn : (0:ℝ) ≤ 4^S.card / 4^r := by positivity
      linarith) hrate
    rw [expect_resample i (fun a => flag (missed l (sampled P a) S i J)),expect_comm]
    have hmean := expect_le_expect (s:=univ) (fun a _ =>
      conditional P a ctrl hi hj hp' (epos (sampled P a)) (er (sampled P a)))
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const,← mul_expect] at hmean
    refine hmean.trans ?_
    have hmul := mul_le_mul_of_nonneg_left heb (Nat.cast_nonneg D)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hmul
      ((1-gain r L)^D*N)) (show 0 ≤ 1+(count ι β:ℝ) by positivity)) ?_
    rw [← he]
    refine le_trans (le_of_eq ?_) (loss_step ht hd (ctrl ℚ).lpos ha)
    unfold A
    ring

omit [Fintype β] [DecidableEq β] in
theorem all_union {Ω : Type} [Fintype Ω] [Nonempty Ω] {δ : ℝ}
    (G : Ω → Family ι (β → Bool)) (hδ : 0 ≤ δ)
    (h : ∀ S : Finset ι, S.card ≤ r → ∀ i ∈ S, ∀ J ⊆ S.erase i,
      (𝔼 ω, flag (missed l (G ω) S i J)) ≤ δ) :
    (𝔼 ω, flag (¬ ∀ (F : Type) [Field F], ∀ S : Finset ι,
        S.card ≤ r → Regular (rm F l) (G ω) S)) ≤
      (2:ℝ)^Fintype.card ι * (Fintype.card ι:ℝ) * 2^Fintype.card ι * δ := by
  let P : ((Finset ι × ι) × Finset ι) → Ω → Prop :=
    fun ((S, i), J) ω =>
      (S.card ≤ r ∧ i ∈ S ∧ J ⊆ S.erase i) ∧ missed l (G ω) S i J
  calc
    _ ≤ Fintype.card ((Finset ι × ι) × Finset ι) * δ := by
      apply flag_union_bound _ P
      · intro ω hbad
        by_contra hnone
        apply hbad
        intro F _ S hS i hi J hJ
        by_contra hfail
        exact hnone ⟨((S, i), J), ⟨hS, hi, hJ⟩, F, inferInstance, hfail⟩
      · rintro ⟨⟨S, i⟩, J⟩
        by_cases valid : S.card ≤ r ∧ i ∈ S ∧ J ⊆ S.erase i
        · simpa only [P, valid, true_and] using h S valid.1 i valid.2.1 J valid.2.2
        · apply expect_le univ_nonempty
          intro ω _
          simpa [P, valid, flag] using hδ
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_finset,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]


theorem all (ctrl : ∀ (F : Type) [Field F], Controls ι (rm (β:=β) F l) (2*D) L N) (r : ℕ) :
    (𝔼 a : Sample ι (β → Bool) Unit, flag (¬ ∀ (F : Type) [Field F],
      ∀ S : Finset ι, S.card ≤ r → Regular (rm F l) (sampled (alwaysOn ι) a) S)) ≤
        total (Fintype.card ι) r D L ((1+(count ι β:ℝ))*N) := by
  have ha := scaled (count ι β) (ctrl ℚ).npos
  have hd : 1 ≤ D := by have := (ctrl ℚ).dpos; omega
  apply all_union (fun a => sampled (alwaysOn ι) a) (loss_nonneg r D r (ctrl ℚ).lpos ha)
  intro S hs i hi J hJ
  have hp : ∀ j ∈ S, (4:ℝ)^S.card / 4^r ≤ rate (alwaysOn ι j) := by
    intro j _
    simp only [rate,alwaysOn,flag,↓reduceIte,Fintype.expect_const]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  exact (detect ctrl S hs Unit (alwaysOn ι) hp i hi J hJ).trans
    (loss_mono r hd (ctrl ℚ).lpos ha hs)

end Ramsey.Simultaneous
