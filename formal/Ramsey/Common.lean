module
public import Ramsey.Weighted

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {R A I N B : Space σ} {f g q P : Func σ} {a b k t D : ℕ}

variable [Fintype σ] {n : ℕ} {z : ℝ}

theorem joint_mass (I : Space σ) (A : Fin n → Space σ) (P : Fin n → Func σ)
    (hz : 0 ≤ z) (h : ∀ k ≤ t, V σ k ⊓ (⨅ i, errors I (A i) (P i)) ≤ I) :
    mass I t z ≤ ∑ i, potential t z (cost I (A i) (P i)) := by
  have h' : ∀ k ≤ t, qr (V σ k) I ≤ ∑ i, cost I (A i) (P i) k := by
    intro k hk
    apply qr_le_sum Finset.univ (fun i => errors I (A i) (P i))
    simpa using h k hk
  apply (pot_mono hz h').trans
  unfold potential
  rw [Finset.sum_comm (s := Finset.univ)]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _)

variable [DecidableEq σ]

/-- A simultaneous multiplier survives if the affine DAG is too short. -/
theorem common_multiplier (A : Fin n → Space σ)
    (hI : Stable I D) (h1 : 1 ∉ I) (hA : ∀ i, A i ≤ V σ 1)
    (hd : 2*t + 1 ≤ D) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8 * z * (Fintype.card σ : ℝ) ≤ t)
    (hs : 2 * (n:ℝ) < Real.exp (z*t/2)) :
    ∃ P : Fin n → Func σ, (∀ i, Approx (A i) t (P i)) ∧
      ∃ k ≤ t, ∃ f ∈ V σ k, f ∉ I ∧ ∀ i, f ∈ errors I (A i) (P i) := by
  choose P hp hc using fun i => approx_small hI h1 (hA i) hd hz hz' ht
  refine ⟨P, hp, ?_⟩
  by_contra hn
  have h : ∀ k ≤ t, V σ k ⊓ (⨅ i, errors I (A i) (P i)) ≤ I := by
    intro k hk f hf
    by_contra hfi
    exact hn ⟨k,hk,f,hf.1,hfi,(Submodule.mem_iInf _).mp hf.2⟩
  have htotal := (joint_mass I A P hz.le h).trans
    (Finset.sum_le_sum (fun i _ => hc i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  have hpos : 0 < mass I t z := lt_of_lt_of_le zero_lt_one (mass_one h1 hz.le t)
  have hs' : 2 * (n:ℝ) * Real.exp (-(z*t)/2) < 1 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hs
  linarith [mul_lt_mul_of_pos_right hs' hpos]

end Ramsey.Parity
