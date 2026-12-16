module
public import Ramsey.Common

@[expose] public section
/-! # Rank contraction for factors of degree w

Here the error space is computed modulo the functions vanishing on a
fixed subcube.  They are closed under arbitrary multiplication, in contrast
to the obstruction used later to simulate the inferences.
-/
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {J A : Space σ} {q P : Func σ} {w t k : ℕ}

def Multiplicative (J : Space σ) : Prop :=
  ∀ f ∈ J, ∀ g : Func σ, f * g ∈ J

theorem Multiplicative.step (hJ : Multiplicative J) (P q : Func σ) :
    errors J A P ≤ errors J A (P * (1+q)) := by
  intro f hf
  apply errors_mem.mpr
  intro g hg
  rw [show P*(1+q)*g*f = P*g*f*(1+q) by ring]
  exact hJ _ (errors_mem.mp hf _ hg) _

theorem wide_shift (P : Func σ) (hA : A ≤ V σ w) (hq : q ∈ A)
    (J : Space σ) (k : ℕ) :
    (V σ k).map (mulOp q) ≤ V σ (k+w) ⊓ errors J A (P * (1+q)) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨?_, errors_mem.mpr fun g _ => ?_⟩
  · rw [mulOp_apply, mul_comm]
    exact mul_V hx (hA hq)
  · rw [mulOp_apply, show P*(1+q)*g*(q*x) = P*((1+q)*q)*g*x by ring,
      complementary, mul_zero, zero_mul, zero_mul]
    exact J.zero_mem

variable [Fintype σ]

theorem wide_gain (hJ : Multiplicative J) (hA : A ≤ V σ w) (P : Func σ)
    (hq : q ∈ A) :
    qr (V σ k) ((errors J A P).comap (mulOp q)) ≤
      cost J A P (k+w) - cost J A (P * (1+q)) (k+w) := by
  have h : V σ (k+w) ⊓ errors J A P ≤ errors J A (P * (1+q)) :=
    inf_le_of_right_le (hJ.step P q)
  unfold cost
  rw [← qr_inf_eq_sub h, qr_comap]
  exact qr_mono _ (wide_shift P hA hq J k)

theorem wide_drop (hJ : Multiplicative J) (hA : A ≤ V σ w) (P : Func σ) (k : ℕ) :
    (𝔼 q : A, cost J A (P * (1+q.val)) (k+w)) ≤ cost J A P (k+w) - cost J A P k / 2 := by
  have hclosed : ∀ u q : A, ∀ f ∈ V σ k, P*u.val*f ∈ J → P*u.val*(q.val*f) ∈ J := by
    intro u q x _ h
    rw [show P * u.val * (q.val * x) = P * u.val * x * q.val by ring]
    exact hJ _ h _
  have h₁ := rank_pairing J A (V σ k) P hclosed
  have h₂ := Finset.expect_le_expect (s := Finset.univ)
    (fun q : A => fun _ => wide_gain (k:=k) hJ hA P q.property)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h₂
  change cost J A P k ≤ _ at h₁
  linarith

def wideMass (J : Space σ) (w t : ℕ) (z : ℝ) : ℝ :=
  potential t (z^w) (fun k => qr (V σ (k*w)) J)

def wideCost (J A : Space σ) (P : Func σ) (w t : ℕ) (z : ℝ) : ℝ :=
  potential t (z^w) (fun k => cost J A P (k*w))

variable {z : ℝ}

theorem wide_next (hJ : Multiplicative J) (hA : A ≤ V σ w) (P : Func σ)
    (hz : 0 ≤ z) (t : ℕ) :
    ∃ q : A, wideCost J A (P*(1+q.val)) w t z ≤
      (1-z^w/2)*wideCost J A P w t z + z^w/2 * tail σ (t*w) z := by
  let v := fun k : ℕ => 𝔼 q : A, cost J A (P * (1+q.val)) (k*w)
  let u := fun k : ℕ => cost J A P (k*w)
  have h₀ : v 0 ≤ u 0 := Finset.expect_le Finset.univ_nonempty
    (fun q _ => qr_antitone _ (hJ.step P q.val))
  have h₁ : ∀ k < t, v (k+1) ≤ u (k+1) - u k / 2 := by
    intro k _
    unfold v u
    rw [Nat.succ_mul]
    exact wide_drop hJ hA P (k*w)
  have h₂ : (z^w)^t * u t ≤ tail σ (t*w) z := by
    rw [← pow_mul, mul_comm w t]
    exact mul_le_mul_of_nonneg_left (qr_le_finrank _ _) (pow_nonneg hz _)
  have h₃ : (𝔼 q : A, wideCost J A (P*(1+q.val)) w t z) ≤
      (1-z^w/2)*wideCost J A P w t z + z^w/2 * tail σ (t*w) z := by
    have h := (telescope (pow_nonneg hz w) h₀ h₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ z^w/2)) _)
    unfold wideCost potential
    unfold potential v u at h
    rw [Finset.expect_sum_comm]
    simp_rw [← Finset.mul_expect]
    exact h
  obtain ⟨q, _, hq⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h₃
  exact ⟨q,hq⟩

end Ramsey.Parity
