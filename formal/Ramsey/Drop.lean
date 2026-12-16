module
public import Ramsey.Grading
public import Ramsey.Pairing

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {R A I N B : Space σ} {f g q P : Func σ} {a b k t D : ℕ}

/-- Product length plus multiplier degree plus two affine factors must fit. -/
theorem errors_add_factor (hI : Stable I D) (hA : A ≤ V σ 1) (hp : Approx A a P)
    (hd : a + k + 2 ≤ D) (hq : q ∈ A) :
    V σ k ⊓ errors I A P ≤ errors I A (P * (1 + q)) := by
  intro x hx
  apply errors_mem.mpr
  intro g hg
  have hv := mul_V (mul_V (hp.deg hA) (hA hg)) hx.1
  have hu := hI.mul hv ((V σ 1).add_mem (one_V σ 1) (hA hq))
    (errors_mem.mp hx.2 g hg) (by omega)
  rw [show P * (1+q) * g * x = P * g * x * (1+q) by ring]
  exact hu

theorem shifted_le (P : Func σ) (hA : A ≤ V σ 1) (hq : q ∈ A)
    (I : Space σ) (k : ℕ) :
    (V σ k).map (mulOp q) ≤ V σ (k+1) ⊓ errors I A (P * (1+q)) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, errors_mem.mpr fun g _ => ?_⟩
  · rw [mulOp_apply, mul_comm]
    exact mul_V hx (hA hq)
  · rw [mulOp_apply, show P*(1+q)*g*(q*x) = P*((1+q)*q)*g*x by ring,
      complementary, mul_zero, zero_mul, zero_mul]
    exact I.zero_mem

variable [Fintype σ]

def cost (I A : Space σ) (P : Func σ) (k : ℕ) : ℝ :=
  qr (V σ k) (errors I A P)

/-- A new factor cannot increase cost on any admissible degree. -/
theorem cost_mono (hI : Stable I D) (hA : A ≤ V σ 1) (hp : Approx A a P)
    (hd : a + k + 2 ≤ D) (hq : q ∈ A) : cost I A (P * (1+q)) k ≤ cost I A P k := by
  have he := qr_inf_eq_sub (errors_add_factor hI hA hp hd hq)
  exact sub_nonneg.mp (he ▸ qr_nonneg _ _)

theorem cost_gain (hI : Stable I D) (hA : A ≤ V σ 1) (hp : Approx A a P)
    (hd : a + (k+1) + 2 ≤ D) (hq : q ∈ A) :
    qr (V σ k) ((errors I A P).comap (mulOp q)) ≤
      cost I A P (k+1) - cost I A (P * (1+q)) (k+1) := by
  unfold cost
  rw [← qr_inf_eq_sub (errors_add_factor hI hA hp hd hq), qr_comap]
  exact qr_mono _ (shifted_le _ hA hq I k)

theorem mean_drop (hI : Stable I D) (hA : A ≤ V σ 1) (hp : Approx A a P)
    (hd : a + (k+1) + 2 ≤ D) :
    (𝔼 q : A, cost I A (P * (1+q.val)) (k+1)) ≤ cost I A P (k+1) - cost I A P k / 2 := by
  have hclosed : ∀ u q : A, ∀ f ∈ V σ k, P*u.val*f ∈ I → P*u.val*(q.val*f) ∈ I := by
    intro u q x hx h
    rw [show P * u.val * (q.val * x) = P * u.val * x * q.val by ring]
    exact hI.mul (mul_V (mul_V (hp.deg hA) (hA u.property)) hx) (hA q.property)
      h (by omega)
  have h₁ := rank_pairing I A (V σ k) P hclosed
  have h₂ := Finset.expect_le_expect (s := Finset.univ)
    (fun q : A => fun _ => cost_gain hI hA hp hd q.property)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h₂
  change cost I A P k ≤ _ at h₁
  linarith

theorem cost_start (hI : Stable I D) (hA : A ≤ V σ 1) (hk : k < D) :
    cost I A 1 k ≤ qr (V σ k) I := by
  have he : V σ k ⊓ I ≤ errors I A 1 := by
    intro f hf
    apply errors_mem.mpr
    intro g hg
    rw [one_mul, mul_comm]
    exact hI.mul hf.1 (hA hg) hf.2 (by omega)
  have h := qr_inf_eq_sub he
  exact sub_nonneg.mp (h ▸ qr_nonneg _ _)

end Ramsey.Parity
