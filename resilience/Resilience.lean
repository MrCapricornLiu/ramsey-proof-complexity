module
public import EditGoal
public import EditNumbers
public import Ramsey.Paper.Bounds

/-! # A single passing restriction after adversarial changes of edges -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Ramsey Ramsey.Simultaneous
namespace BinaryRamsey.Paper

set_option synthInstance.maxSize 1024
variable {m b : ℕ} {ε δ : ℝ}
open Ramsey.Parity (editLimit editB edit_capacity edit_union)

def editT (b : ℕ) := b^2/2048
def editZ (m b : ℕ) := (editT b : ℝ)/(8*(3*(m:ℝ)^2+1))

theorem edit_params {m b : ℕ} (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 8192*m ≤ b^2) :
    2*m+1 ≤ editT b ∧ 3*editT b+2 < threshold b ∧
    0 < editZ m b ∧ editZ m b ≤ 1/4 ∧
    8*editZ m b*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ editT b := by
  have ht : 2*m+1 ≤ editT b := by unfold editT; omega
  have hp : 0 < editT b := by omega
  have he : Fintype.card (Var (Positions m) (Fin m)) = 3*m*m+1 := by
    simp [Var, Positions]
  have hm' : (editT b : ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_left (by omega : b ≤ m) 2)
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · have hx : b ≤ 16*(b/8) := by omega
    have hy : b ≤ 32*(b/32+1) := by omega
    have hbound : b^2 ≤ 512 * threshold b := by
      unfold threshold
      nlinarith only [Nat.mul_le_mul hx hy]
    unfold editT
    omega
  · unfold editZ
    positivity
  · unfold editZ
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [sq_nonneg (m:ℝ)]
  · rw [he]
    push_cast
    unfold editZ
    apply le_of_eq
    field_simp

theorem edit_exp (m b : ℕ) :
    editZ m b * editT b / 2 = (editT b : ℝ)^2 / (16 * (3*(m:ℝ)^2+1)) := by
  unfold editZ
  field_simp
  ring

theorem suffix_bounds (hp : 0 < ε) (he : ε ≤ 1)
    (hlarge : 2 ^ 81 / ε ^ 2 ≤ (m : ℝ)) :
    let b := ⌊ε * (m : ℝ) / 8⌋₊
    8 * b ≤ m ∧ 2 ^ 73 * m ≤ b ^ 2 ∧
      ε ^ 2 / 256 * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 ∧
      ⌊((2 : ℝ) ^ m) ^ (2 - ε)⌋₊ ≤ editLimit m b := by
  intro b
  have hsize : (2 : ℝ) ^ 81 ≤ ε ^ 2 * m := (div_le_iff₀' (by positivity)).mp hlarge
  have hlin : 16 ≤ ε * m := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    linarith only [hsize, mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg m)]
  have hhi : (b : ℝ) ≤ ε * m / 8 := Nat.floor_le (by positivity)
  have hlo : ε * m / 16 ≤ (b : ℝ) := by
    have h : ε * m / 8 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h, hlin]
  have hsq : ε ^ 2 / 256 * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by
    rw [show ε ^ 2 / 256 * (m : ℝ) ^ 2 = (ε * m / 16) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hlo 2
  have hm : 8 * b ≤ m := by
    have hr : 8 * (b : ℝ) ≤ m := by
      linarith only [hhi, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg m)]
    exact_mod_cast hr
  refine ⟨hm, ?_, hsq, ?_⟩
  · have hr : 2 ^ 73 * (m : ℝ) ≤ (b : ℝ) ^ 2 := by
      linarith only [hsq, mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg m)]
    exact_mod_cast hr
  · apply Nat.floor_le_of_le
    unfold editLimit
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) (2 * m - 8 * b)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub (by omega : 8 * b ≤ 2 * m)]
    push_cast
    linarith only [hhi]

theorem suffix_degree (hb : 512 ≤ b) : b ^ 2 ≤ 512 * threshold b := by
  have hx : b ≤ 16 * (b / 8) := by omega
  have hy : b ≤ 32 * (b / 32 + 1) := by omega
  unfold threshold
  nlinarith only [Nat.mul_le_mul hx hy]

private theorem affine_exponent (hδ : 0 < δ) (hm : 1 ≤ m) (hb : 512 ≤ b)
    (hs : δ * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2) :
    (δ / 4096) ^ 2 / 64 * (m : ℝ) ^ 2 ≤
      (editT b : ℝ) ^ 2 / (16 * (3 * (m : ℝ) ^ 2 + 1)) := by
  have h : b ^ 2 ≤ 4096 * editT b := by
    have hbig : 4096 ≤ b ^ 2 := by nlinarith
    unfold editT
    omega
  have ht : δ / 4096 * (m : ℝ) ^ 2 ≤ (editT b : ℝ) := by
    have hr : (b : ℝ) ^ 2 ≤ 4096 * (editT b : ℝ) := by exact_mod_cast h
    linarith only [hs, hr]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (δ / 4096) ^ 2 / 64 * (m : ℝ) ^ 2 * (16 * (4 * (m : ℝ) ^ 2)) := by
      have hone : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      gcongr
      linarith
    _ = (δ / 4096 * (m : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht 2

/-- Combine the edit codes with vertex permutations before exposing G. -/
theorem edited_tests (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 3*m ≤ b^2)
    (e : Fin (m-b) ⊕ Fin b ≃ Fin m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ H, Edit (editLimit m b) G H →
      ∀ u, Common e (reindex u H))) ≤ (1/2:ℝ)^m := by
  let T := Equiv.Perm (Vertex m) × (Fin (editLimit m b) → Vertex m × Vertex m)
  let U : T → Equiv.Perm (SimpleGraph (Vertex m)) :=
    fun p => (editPerm p.2).trans (reindex p.1)
  have hc : (3*m)*((3*m)*editB m b) ≤ 2^(m-b) := by
    refine le_trans ?_ (edit_capacity hb hm hk)
    gcongr
    omega
  refine le_trans ?_ ((Scale.prefix_solution _ _ _ _ e hb hk hc T U).trans ?_)
  · refine Finset.expect_le_expect fun G _ => flag_mono ?_
    intro h
    by_contra none
    apply h
    intro H hGH u
    obtain ⟨p,rfl⟩ := edit_cover hGH
    exact by_contra fun h' => none ⟨(u,p),h'⟩
  · have hcount : Fintype.card T =
        (2^m : ℕ).factorial * ((2^m)*(2^m))^(editLimit m b) := by
      simp [T, Fintype.card_perm, Vertex]
    rw [hcount]
    refine le_trans ?_ (edit_union hb hm hk)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (scale_half _ hb) _)
    exact le_mul_of_one_le_left (by positivity) (by simp)

theorem resilience : ResilienceGoal := by
  intro ε hp he m hlarge
  let δ := ε^2/256
  let b := ⌊ε*(m:ℝ)/8⌋₊
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hm,hk,hs,hed⟩ := suffix_bounds hp he hlarge
  change 2^73*m ≤ b^2 at hk
  change 8*b ≤ m at hm
  change δ*(m:ℝ)^2 ≤ (b:ℝ)^2 at hs
  have hmpos : 0 < m := by
    have h : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hlarge
    exact_mod_cast h
  have hb : 512 ≤ b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left h.le 2
    omega
  let e : Fin (m-b) ⊕ Fin b ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega)
  obtain ⟨hw,hd,hz,hz',ht⟩ := edit_params hb hm (by omega)
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_)
    (edited_tests hb hm (by omega) e)
  intro hbad hgood
  apply hbad
  intro H hGH u
  obtain ⟨p,hp',htest⟩ := hgood H (le_trans hGH hed) u
  have strong (g : RG m) (hg : simple g = reindex u H) :
      Strong b (editT b) (editZ m b) g := by
    have w : Witnesses e g := fun F _ => ⟨p,hp',htest g hg F⟩
    exact w.strong hb hw hd hz hz' ht
  have bound (g : RG m) (hg : simple g = reindex u H) (n : ℕ)
      (π : Parity.Refutation (Parity.leaf (Positions m) g) n) :
      Real.exp ((δ/4096)^2/64*(m:ℝ)^2) ≤ 2*(n:ℝ) := by
    have haff := (strong g hg).2 n π
    rw [edit_exp] at haff
    exact (Real.exp_le_exp.mpr (affine_exponent hδ hmpos hb hs)).trans haff
  refine ⟨?_,representative _,?_⟩
  · obtain ⟨g,hg⟩ := representative (reindex u H)
    intro n π
    apply bound g hg n
    rw [← hg] at π
    exact affineProof g π
  intro g hg
  refine ⟨?_,bound g hg⟩
  intro F _ D π
  have hd' : threshold b ≤ D := le_of_not_gt fun h => (strong g hg).1 F D h π
  have hr : (b:ℝ)^2 ≤ 512*(D:ℝ) := by
    exact_mod_cast (suffix_degree hb).trans (Nat.mul_le_mul_left _ hd')
  change δ/512*(m:ℝ)^2 ≤ D
  linarith only [hs,hr]

end BinaryRamsey.Paper
