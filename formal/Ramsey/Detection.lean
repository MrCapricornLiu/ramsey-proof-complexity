module
public import Ramsey.RowRank
public import Ramsey.Numerics
public import Ramsey.Union
public import Ramsey.GraphModel

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J T : Finset ι} {f : Arr ι X F}
variable {G : Family ι X}

variable [Fintype ι] [Fintype X] [DecidableEq X]


variable {L N : ℝ} {d r : ℕ}

/-- Parameters for the random detection theorem. -/
structure Controls (ι : Type) [Fintype ι] (U : Submodule F (X → F)) (d : ℕ)
    (L N : ℝ) : Prop where
  dpos : 1 ≤ d
  dsize : d ≤ Fintype.card X
  distance : Distance U d
  lpos : 1 ≤ L
  dim : (Module.finrank F U : ℝ) ≤ L
  npos : 1 ≤ N
  cap : (Module.finrank F (Arr ι X F) : ℝ) ≤ N

section Row

variable {Y : Type} [Fintype Y] [Nonempty Y]
variable (P : ι → Y → Prop) (a : Sample ι X Y)

theorem conditional_failure (ctrl : Controls ι U d L N)
    (hi : i ∈ S) (hj : i ∉ J) (hs : (S.erase i).card ≤ r)
    (hp : (4^r : ℝ)⁻¹ ≤ rate (P i)) {e : ℝ} (he : 0 ≤ e)
    (keep : ∀ R : Submodule F (Arr ι X F),
        qr R (mix U (sampled P a) (S.erase i) J) ≤
          3^(S.erase i).card * (𝔼 w : Mask ι X Bool, qr R
            (mix U (thin (sampled P a) (S.erase i) half w) (S.erase i) J)) + e) :
    (𝔼 A : X → Row ι X Y, flag (¬ Detects U (sampled P (update a i A)) S i J)) ≤
      (1 - gamma r L)^d * N + d * e := by
  have hg := gamma_range r ctrl.lpos
  let M := mix U (sampled P a) (S.erase i) J
  have step : ∀ T : Finset X, T.card < d → ∀ R : Submodule F (Arr ι X F),
      R ≤ low U i → ∃ v ∉ T, (𝔼 y, qr (R ⊓ rowKer P a U S J i v y) M) ≤
        (1 - gamma r L) * qr R M + e := by
    intro T ht R hR
    obtain ⟨v, hv, hfrac⟩ := eval_fraction ctrl.dsize ctrl.dim ctrl.distance hj
      (sampled P a) (S.erase i) R hR T ht
    refine ⟨v, hv, ?_⟩
    unfold M
    rw [step_eq P a R U S i hj v]
    exact contraction hs ctrl.lpos (Finset.expect_nonneg fun _ _ => qr_nonneg _ _)
      he hp hfrac (keep _)
  have h := adaptive_bound (low U i) M (rowKer P a U S J i) (sub_nonneg.mpr hg.2)
    (sub_le_self _ hg.1) he step
  exact (Finset.expect_le_expect (fun A _ => fail_le_rank P a U hi hj A)).trans
    (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (qr_cap _ _ ctrl.cap)
      (pow_nonneg (sub_nonneg.mpr hg.2) _)) _))

end Row

/-- Detection at level s, with per-color activation probability at least 4^(s-r).
The hypothesis at level s-1 applies on a common quarter of a random partition. -/
theorem detect_level (ctrl : Controls ι U d L N) (S : Finset ι) (hs : S.card ≤ r) :
    LocalBound U S ((4:ℝ)^S.card / 4^r) (levelErr r d L N S.card) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Y hY hY' P hp i hi J hJ
    have he : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    have ht : (S.erase i).card ≤ r := by omega
    have ih' : LocalBound U (S.erase i) ((4:ℝ)^S.card / 4^r / 4)
        (levelErr r d L N (S.erase i).card) := by
      rw [show (4:ℝ)^S.card / 4^r / 4 = 4^(S.erase i).card / 4^r by
        conv => lhs; rw [← he, pow_succ]
        ring]
      exact ih (S.erase i) (Finset.erase_ssubset hi) ht
    have heps := level_nonneg r d (S.erase i).card ctrl.lpos ctrl.npos
    obtain ⟨e, epos, er, eb⟩ := retention hJ (Finset.Subset.refl (S.erase i))
      ctrl.cap (by positivity : (0:ℝ) ≤ 4^S.card / 4^r) heps ih'
    have hp' : (4^r : ℝ)⁻¹ ≤ rate (P i) := by
      refine le_trans ?_ (hp i hi)
      rw [← one_div]
      exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
    have hj : i ∉ J := fun hx => Finset.notMem_erase i S (hJ hx)
    have hrate : ∀ j ∈ S.erase i, (4:ℝ)^S.card / 4^r ≤ rate (P j) :=
      fun j hz => hp j (Finset.mem_of_mem_erase hz)
    have heb := eb Y P (fun j hz => by
      have hh := hrate j hz
      have hn : (0:ℝ) ≤ 4^S.card / 4^r := by positivity
      linarith) hrate
    rw [expect_resample i (fun a => flag (¬ Detects U (sampled P a) S i J)),
      Finset.expect_comm]
    have hmean := Finset.expect_le_expect (s := Finset.univ)
      (fun a _ => conditional_failure P a ctrl hi hj ht hp' (epos (sampled P a))
        (er (sampled P a)))
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at hmean
    apply hmean.trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_left heb (Nat.cast_nonneg d)) _).trans
    rw [← he]
    exact level_step ht ctrl.dpos ctrl.lpos ctrl.npos

/-- The detection condition holds on all color sets up to size r. -/
theorem detect_all (ctrl : Controls ι U d L N) (r : ℕ) :
    (𝔼 a : Sample ι X Unit, flag (¬ ∀ S : Finset ι, S.card ≤ r →
      Regular U (sampled (alwaysOn ι) a) S)) ≤ totalErr (Fintype.card ι) r d L N := by
  apply regular_union U (fun a => sampled (alwaysOn ι) a)
    (level_nonneg r d r ctrl.lpos ctrl.npos)
  intro S hs i hi J hJ
  have hp : ∀ j ∈ S, (4:ℝ)^S.card / 4^r ≤ rate (alwaysOn ι j) := by
    intro j _
    simp only [rate, alwaysOn, flag, ↓reduceIte, Fintype.expect_const]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  exact (detect_level ctrl S hs Unit (alwaysOn ι) hp i hi J hJ).trans
    (level_mono r ctrl.dpos ctrl.lpos ctrl.npos hs)

end Ramsey
