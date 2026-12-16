module
public import Ramsey.WideDrop

@[expose] public section

/-! # A multiplier annihilating all errors on the subcube -/
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} [Fintype σ] {I J A : Space σ} {s t w : ℕ} {z : ℝ}

theorem wide_one (h1 : 1 ∉ J) (hz : 0 ≤ z) (w t : ℕ) : 1 ≤ wideMass J w t z := by
  have h₀ := one_le_qr_of_not_le (show ¬ V σ 0 ≤ J from fun h => h1 (h (one_V σ 0)))
  calc
    _ ≤ (z^w)^0 * qr (V σ (0*w)) J := by simpa using h₀
    _ ≤ wideMass J w t z := Finset.single_le_sum
      (f := fun k => (z^w)^k * qr (V σ (k*w)) J) (fun k _ =>
        mul_nonneg (by positivity) (qr_nonneg _ _)) (Finset.mem_range.mpr (Nat.succ_pos t))

theorem wide_iterate (hJ : Multiplicative J) (hA : A ≤ V σ w)
    (hz : 0 ≤ z) (hz' : z^w ≤ 1/4) (a t : ℕ) :
    ∃ P : Func σ, Approx A a P ∧ wideCost J A P w t z ≤
      (1-z^w/2)^a * wideMass J w t z + tail σ (t*w) z := by
  induction a with
  | zero =>
    refine ⟨1, Approx.one, ?_⟩
    rw [pow_zero, one_mul]
    have : 0 ≤ tail σ (t*w) z := by unfold tail; positivity
    refine le_trans ?_ (le_add_of_nonneg_right this)
    apply pot_mono (pow_nonneg hz w)
    intro k _
    apply qr_antitone
    intro f hf
    apply errors_mem.mpr
    intro g _
    rw [one_mul, mul_comm]
    exact hJ _ hf _
  | succ a ih =>
    obtain ⟨P,hp,hb⟩ := ih
    obtain ⟨q,hq⟩ := wide_next hJ hA P hz t
    refine ⟨_, Approx.more hp q.property, ?_⟩
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-z^w/2)]

theorem wide_small [DecidableEq σ] (hJ : Multiplicative J) (h1 : 1 ∉ J)
    (hA : A ≤ V σ w) (hw : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card σ : ℝ) ≤ ↑(t*w)) :
    ∃ P : Func σ, Approx A t P ∧ wideCost J A P w t z ≤
      2*Real.exp (-(z^w*t)/2) * wideMass J w t z := by
  have hzw : z^w ≤ 1/4 :=
    (pow_le_of_le_one hz.le (by linarith) (show w ≠ 0 by omega)).trans hz'
  obtain ⟨P,hp,h⟩ := wide_iterate hJ hA hz.le hzw t t
  have hm := wide_one h1 hz.le w t
  have hx : (1-z^w/2)^t ≤ Real.exp (-(z^w*t)/2) := by
    rw [show -(z^w * (t:ℝ)) / 2 = t * (-(z^w/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(z^w/2))]) _
  have hy : tail σ (t*w) z ≤ Real.exp (-(z^w*t)/2) := by
    apply (layer_tail σ hz hz' ht).trans
    apply Real.exp_le_exp.mpr
    have htw : (t:ℝ) ≤ ↑(t*w) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right t hw)
    nlinarith [show (0:ℝ) ≤ t by positivity]
  refine ⟨P,hp,h.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ wideMass J w t z by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(z^w*t)/2)).le
  linarith

theorem wide_joint (I J : Space σ) (A : Fin s → Space σ) (P : Fin s → Func σ)
    (hz : 0 ≤ z) (h : ∀ k ≤ t, V σ (k*w) ⊓ (⨅ i, errors J (A i) (P i)) ≤ I) :
    wideMass I w t z ≤ ∑ i, wideCost J (A i) (P i) w t z := by
  have h' : ∀ k ≤ t, qr (V σ (k*w)) I ≤ ∑ i, cost J (A i) (P i) (k*w) := by
    intro k hk
    apply qr_le_sum Finset.univ (fun i => errors J (A i) (P i))
    simpa using h k hk
  apply (pot_mono (pow_nonneg hz w) h').trans
  unfold wideCost potential
  rw [Finset.sum_comm (s := Finset.univ)]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _)

theorem exact_multiplier [DecidableEq σ] (A : Fin s → Space σ)
    (hJ : Multiplicative J) (h1 : 1 ∉ J) (hA : ∀ i, A i ≤ V σ w)
    (hw : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card σ : ℝ) ≤ ↑(t*w))
    (hl : ∀ j ≤ t*w, qr (V σ j) J / 2 ≤ qr (V σ j) I)
    (hs : 4 * (s:ℝ) < Real.exp (z^w*t/2)) :
    ∃ P : Fin s → Func σ, (∀ i, Approx (A i) t (P i)) ∧
      ∃ f ∈ V σ (t*w), f ∉ I ∧ ∀ i, f ∈ errors J (A i) (P i) := by
  choose P hp hc using fun i => wide_small hJ h1 (hA i) hw hz hz' ht
  refine ⟨P, hp, ?_⟩
  by_contra hn
  have h : ∀ k ≤ t, V σ (k*w) ⊓ (⨅ i, errors J (A i) (P i)) ≤ I := by
    intro k hk f hf
    by_contra hfi
    exact hn ⟨f,V_mono _ (Nat.mul_le_mul_right w hk) hf.1,hfi,(Submodule.mem_iInf _).mp hf.2⟩
  have hm : wideMass J w t z / 2 ≤ wideMass I w t z := by
    unfold wideMass potential
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (hl _ (Nat.mul_le_mul_right w (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))) (by positivity)
  have htotal := (hm.trans (wide_joint I J A P hz.le h)).trans
    (Finset.sum_le_sum fun i _ => hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  have hpos : 0 < wideMass J w t z := lt_of_lt_of_le zero_lt_one (wide_one h1 hz.le w t)
  have hs' : 4 * (s:ℝ) * Real.exp (-(z^w*t)/2) < 1 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hs
  linarith [mul_lt_mul_of_pos_right hs' hpos]

end Ramsey.Parity
