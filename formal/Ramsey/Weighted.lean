module
public import Ramsey.Drop
public import Ramsey.Tail

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {R A I N B : Space σ} {f g q P : Func σ} {a b k t D : ℕ}

variable {z : ℝ}

/-- A geometric weight over available multiplier degrees. -/
def potential (t : ℕ) (z : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t+1), z^k * u k

theorem pot_mono (hz : 0 ≤ z) {u v : ℕ → ℝ} (h : ∀ k ≤ t, u k ≤ v k) :
    potential t z u ≤ potential t z v :=
  Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (pow_nonneg hz _)

theorem pot_succ (u : ℕ → ℝ) :
    potential (t+1) z u = potential t z u + z^(t+1) * u (t+1) := by
  rw [potential, potential, Finset.sum_range_succ]

/-- The one-degree shift costs only the final summand. -/
theorem telescope (hz : 0 ≤ z) {u v : ℕ → ℝ} (h₀ : v 0 ≤ u 0)
    (h : ∀ k < t, v (k+1) ≤ u (k+1) - u k/2) :
    potential t z v ≤ (1-z/2) * potential t z u + z/2 * (z^t * u t) := by
  induction t with
  | zero =>
    simp [potential]
    linarith
  | succ t ih =>
    have hh := ih (fun k hk => h k (by omega))
    have he := mul_le_mul_of_nonneg_left (h t (by omega)) (pow_nonneg hz (t+1))
    rw [pot_succ, pot_succ, pow_succ]
    rw [pow_succ] at he
    linarith

variable [Fintype σ]

def mass (I : Space σ) (t : ℕ) (z : ℝ) : ℝ :=
  potential t z (fun k => qr (V σ k) I)

def tail (σ : Type) [Fintype σ] (t : ℕ) (z : ℝ) : ℝ :=
  z^t * (Module.finrank K (V σ t) : ℝ)

theorem mass_one (h1 : 1 ∉ I) (hz : 0 ≤ z) (t : ℕ) : 1 ≤ mass I t z := by
  have h₀ := one_le_qr_of_not_le (show ¬ V σ 0 ≤ I from fun h => h1 (h (one_V σ 0)))
  calc
    _ ≤ z^0 * qr (V σ 0) I := by simpa using h₀
    _ ≤ mass I t z := Finset.single_le_sum
      (f := fun k => z^k * qr (V σ k) I) (fun k _ =>
        mul_nonneg (pow_nonneg hz k) (qr_nonneg _ _)) (Finset.mem_range.mpr (Nat.succ_pos t))

theorem choose_next (hI : Stable I D) (hA : A ≤ V σ 1) (hp : Approx A a P)
    (hd : a + t + 2 ≤ D) (hz : 0 ≤ z) :
    ∃ q : A, potential t z (cost I A (P * (1+q.val))) ≤
      (1-z/2) * potential t z (cost I A P) + z/2 * tail σ t z := by
  let v := fun k => 𝔼 q : A, cost I A (P * (1+q.val)) k
  have h₀ : v 0 ≤ cost I A P 0 := Finset.expect_le Finset.univ_nonempty
    (fun q _ => cost_mono hI hA hp (by omega) q.property)
  have h₁ : ∀ k < t, v (k+1) ≤ cost I A P (k+1) - cost I A P k / 2 :=
    fun k hk => mean_drop hI hA hp (by omega)
  have h₂ : z^t * cost I A P t ≤ tail σ t z :=
    mul_le_mul_of_nonneg_left (qr_le_finrank _ _) (pow_nonneg hz _)
  have h₃ : (𝔼 q : A, potential t z (cost I A (P * (1+q.val)))) ≤
      (1-z/2) * potential t z (cost I A P) + z/2 * tail σ t z := by
    have h := (telescope hz h₀ h₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ z/2)) _)
    unfold potential v at *
    rw [Finset.expect_sum_comm]
    simp_rw [← Finset.mul_expect]
    exact h
  obtain ⟨q, _, hq⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h₃
  exact ⟨q,hq⟩

theorem approx_potential (hI : Stable I D) (hA : A ≤ V σ 1) (hd : 2*t + 1 ≤ D)
    (hz : 0 ≤ z) (hz' : z ≤ 1/4) (ha : a ≤ t) :
    ∃ P : Func σ, Approx A a P ∧ potential t z (cost I A P) ≤
      (1-z/2)^a * mass I t z + tail σ t z := by
  induction a with
  | zero =>
    refine ⟨1, Approx.one, ?_⟩
    rw [pow_zero, one_mul]
    have : 0 ≤ tail σ t z := by unfold tail; positivity
    exact (pot_mono hz fun _ hk => cost_start hI hA (by omega)).trans
      (le_add_of_nonneg_right this)
  | succ a ih =>
    obtain ⟨P, hp, hb⟩ := ih (by omega)
    obtain ⟨q, hq⟩ := choose_next (t := t) hI hA hp (by omega) hz
    refine ⟨_, Approx.more hp q.property, ?_⟩
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-z/2)]

variable [DecidableEq σ]

theorem approx_small (hI : Stable I D) (h1 : 1 ∉ I) (hA : A ≤ V σ 1)
    (hd : 2*t + 1 ≤ D) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8 * z * (Fintype.card σ : ℝ) ≤ t) :
    ∃ P : Func σ, Approx A t P ∧ potential t z (cost I A P) ≤
      2 * Real.exp (-(z*t)/2) * mass I t z := by
  obtain ⟨P,hp,h⟩ := approx_potential hI hA hd hz.le hz' (le_refl t)
  have hm := mass_one h1 hz.le t
  have hx : (1-z/2)^t ≤ Real.exp (-(z*t)/2) := by
    rw [show -(z * (t:ℝ)) / 2 = t * (-(z/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(z/2))]) _
  have hy : tail σ t z ≤ Real.exp (-(z*t)/2) := by
    apply (layer_tail σ hz hz' ht).trans
    apply Real.exp_le_exp.mpr
    nlinarith [show (0:ℝ) ≤ t by positivity]
  refine ⟨P,hp,h.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ mass I t z by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(z*t)/2)).le
  linarith

end Ramsey.Parity
