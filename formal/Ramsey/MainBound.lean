module
public import Ramsey.Lift

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
namespace Ramsey.Parity

set_option synthInstance.maxSize 1024

/-- Every graph in the event is Ramsey and has no short affine DAG proof. -/
def Good {m : ℕ} (g : RG m) : Prop :=
  (¬ ∃ a, ∀ p ∈ ramseyInputs (Positions m) K g, booleanEval p a = 0) ∧
  (∀ n, Refutation (leaf (Positions m) g) n → Real.exp ((m:ℝ)^2 / 2^37) ≤ n)

def risk (m : ℕ) := 𝔼 g : RG m, flag (¬ Good g)

def z₀ : ℝ := 1 / 2^20

theorem parameters {m : ℕ} (hm : 2^19 ≤ m) :
    2*m+1 ≤ m^2/16384 ∧
    3*(m^2/16384)+2 ≤ m^2/4096 ∧
    8 * z₀ * (Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ ((m^2/16384 : ℕ) : ℝ) ∧
    (m:ℝ)^2 / 2^36 ≤ z₀ * ((m^2/16384 : ℕ) : ℝ) / 2 := by
  have hg : 32768 * (2*m+1) ≤ m^2 := by nlinarith
  have ht : m^2 ≤ 32768 * (m^2 / 16384) := by omega
  have ht' : (m:ℝ)^2 ≤ 32768 * ((m^2 / 16384 : ℕ) : ℝ) := by exact_mod_cast ht
  have he : Fintype.card (Var (Positions m) (Fin m)) = 3*m*m+1 := by
    simp [Var, Positions]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [he]
    push_cast
    unfold z₀
    have hm' : (2:ℝ)^19 ≤ m := by exact_mod_cast hm
    nlinarith
  · unfold z₀
    linarith

theorem remove_two {m n : ℕ} (hm : 2^19 ≤ m)
    (h : Real.exp (z₀ * ((m^2/16384 : ℕ) : ℝ) / 2) ≤ 2*(n:ℝ)) :
    Real.exp ((m:ℝ)^2 / 2^37) ≤ n := by
  have hm' : (2:ℝ)^19 ≤ m := by exact_mod_cast hm
  have h₁ : 2 ≤ Real.exp ((m:ℝ)^2 / 2^37) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  have h₂ := (Real.exp_le_exp.mpr (parameters hm).2.2.2).trans h
  have h₃ : (m:ℝ)^2 / 2^36 = (m:ℝ)^2 / 2^37 + (m:ℝ)^2 / 2^37 := by ring
  rw [h₃, Real.exp_add] at h₂
  nlinarith

/-- Simulating every line on the original variables in a single obstruction. -/
theorem size_of_regular {m : ℕ} (hm : 2^19 ≤ m)
    (e : Fin (leftBits m) ⊕ Fin (rightBits m) ≃ Fin m)
    (p : Positions m ↪ Vert (leftBits m)) (g : RG m)
    (h : ∀ S : Finset (Positions m), S.card ≤ rightBits m / 8 →
      Regular (rm K (rightBits m / 32))
        (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g)) S)
    (n : ℕ) (π : Refutation (leaf (Positions m) g) n) :
    Real.exp ((m:ℝ)^2 / 2^37) ≤ n := by
  have ⟨hb,_,hd⟩ := parameter_bounds (by omega : 1024 ≤ m)
  have ⟨hw,ht,hz,_⟩ := parameters hm
  have hr : 3 ≤ rightBits m/8 := by omega
  have stab := obstruction_stable e p hr hd h
  have had := obstruction_admissible e p p.injective g hr (rightBits m/32)
  rw [Fintype.card_fin] at had
  exact remove_two hm (affine_size π stab (obstruction_proper e p h) had hw ht
    (by unfold z₀; positivity) (by unfold z₀; norm_num) hz)

theorem failure_cap {m : ℕ} (hm : 1024 ≤ m) :
    Real.exp (-((2:ℝ)^(rightBits m / 8))) ≤ (1/2:ℝ)^m := by
  have h : ∀ n : ℕ, 64 ≤ n → 16*n+14 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  have h₁ := right_size (by omega : 12 ≤ m)
  have he : m ≤ 2^(rightBits m / 8) := le_trans (by omega) (h _ (by omega))
  have h' : (m:ℝ) ≤ 2^(rightBits m/8) := by exact_mod_cast he
  calc
    _ ≤ Real.exp ((m:ℝ) * (-1)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1))^m := Real.exp_nat_mul _ _
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem prob_regular {m : ℕ} (hm : 1024 ≤ m)
    (e : Fin (leftBits m) ⊕ Fin (rightBits m) ≃ Fin m)
    (p : Positions m ↪ Vert (leftBits m)) :
    (𝔼 g : RG m, flag (¬ ∀ S : Finset (Positions m), S.card ≤ rightBits m / 8 →
      Regular (rm K (rightBits m / 32))
        (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g)) S)) ≤
      (1/2:ℝ)^m := by
  let f := fun a : Sample (Positions m) (Vert (rightBits m)) Unit =>
    flag (¬ ∀ S : Finset (Positions m), S.card ≤ rightBits m / 8 →
      Regular (rm K (rightBits m/32)) (sampled (alwaysOn (Positions m)) a) S)
  rw [expect_restrictRows (embedLabel e p) (embed_inj e p p.injective) f]
  have h := detect_all (rm_controls (Positions m) (Fin (rightBits m)) K) (rightBits m/8)
  simp only [Positions, Fintype.card_fin] at h
  have ⟨hb,hk,_⟩ := parameter_bounds hm
  exact h.trans ((cubeErr_le_exp hb hk).trans (failure_cap hm))

/-- Explicit version of the average-case Ramsey lower bound. -/
theorem risk_bound {m : ℕ} (hm : 2^19 ≤ m) : risk m ≤ 2 * (1/2:ℝ)^m := by
  obtain ⟨⟨e⟩, ⟨p⟩⟩ := prefix_exists (by omega : 12 ≤ m)
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := prob_regular (by omega : 1024 ≤ m) e p
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  by_cases hgood : Good g
  · simp only [flag, hgood, not_true_eq_false, ↓reduceIte]
    split_ifs <;> norm_num
  by_cases hbad : RamseyBad (Positions m) g
  · have hbad' : RamseyBad (Fin (3*m)) g := hbad
    simp only [flag, hbad', ↓reduceIte]
    split_ifs <;> norm_num
  have hn : ¬ ∀ S : Finset (Positions m), S.card ≤ rightBits m / 8 →
      Regular (rm K (rightBits m / 32))
        (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g)) S := by
    intro hr
    exact hgood ⟨fun h => hbad ((ramsey_sat_iff _ K g).mp h), size_of_regular hm e p g hr⟩
  unfold flag
  split_ifs
  norm_num


open Filter Topology

theorem risk_tendsto_zero : Tendsto risk atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hlim : Tendsto (fun m : ℕ => (2:ℝ)*(1/2)^m) atTop (𝓝 0) := by
    simpa using hpow.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun m => ?_) ?_ hlim
  · exact Finset.expect_nonneg (fun _ _ => flag_nonnegative _)
  · filter_upwards [eventually_ge_atTop (2^19 : ℕ)] with m hm
    exact risk_bound hm

theorem ramsey_dag_whp :
    Tendsto (fun m : ℕ => 𝔼 g : RG m, flag (Good g)) atTop (𝓝 1) := by
  have he : (fun m : ℕ => 𝔼 g : RG m, flag (Good g)) = fun m => 1 - risk m := by
    funext m
    have h : ∀ g : RG m, flag (Good g) = 1 - flag (¬ Good g) := by
      intro g
      by_cases hg : Good g <;> simp [flag, hg]
    simp_rw [h, Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [he]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub risk_tendsto_zero

end Ramsey.Parity
