module
public import Ramsey.Rank

@[expose] public section

/-! # Adaptive exposure of independent uniform coordinates

Exchanging one coordinate with an independent sample preserves the uniform
distribution. This lets the choice of the next coordinate depend on the
subspace left after earlier constraints.
-/

noncomputable section
open Function Finset
open scoped BigOperators
namespace Ramsey

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Resample coordinate `v` of a uniform function using a fresh uniform value. -/
theorem expect_resample (v : X) (f : (X → Y) → ℝ) :
    (𝔼 σ, f σ) = 𝔼 y, 𝔼 σ, f (update σ v y) := by
  let exchange : Y × (X → Y) → Y × (X → Y) :=
    fun p => (p.2 v, update p.2 v p.1)
  have hinv : Involutive exchange := by
    rintro ⟨y, σ⟩
    simp [exchange, update_idem]
  calc
    (𝔼 σ, f σ) = 𝔼 p : Y × (X → Y), f p.2 := by
      rw [← univ_product_univ, expect_product]
      exact (Fintype.expect_const (ι := Y) (𝔼 σ, f σ)).symm
    _ = 𝔼 p : Y × (X → Y), f (exchange p).2 :=
      (Fintype.expect_bijective exchange hinv.bijective
        (fun p => f (exchange p).2) (fun p => f p.2) (fun _ => rfl)).symm
    _ = 𝔼 y, 𝔼 σ, f (update σ v y) := by
      rw [← univ_product_univ, expect_product]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {d : ℕ} {ρ e : ℝ}

/-- The expected relative rank after all constraints is bounded by iterating
the single-coordinate estimate for `d` adaptively chosen coordinates. -/
theorem adaptive_bound (R₀ N : Submodule F V) (C : X → Y → Submodule F V)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (he : 0 ≤ e)
    (step : ∀ T : Finset X, T.card < d → ∀ R : Submodule F V, R ≤ R₀ →
      ∃ v ∉ T, (𝔼 y : Y, qr (R ⊓ C v y) N) ≤ ρ * qr R N + e) :
    (𝔼 σ : X → Y, qr (R₀ ⊓ (⨅ v, C v (σ v))) N) ≤ ρ ^ d * qr R₀ N + d * e := by
  have aux (k : ℕ) (T : Finset X) (R : Submodule F V) (hT : T.card + k ≤ d)
      (hR : R ≤ R₀) :
      (𝔼 σ : X → Y, qr (R ⊓ (⨅ i ∉ T, C i (σ i))) N) ≤ ρ ^ k * qr R N + k * e := by
    induction k generalizing T R with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact expect_le univ_nonempty (fun _ _ => qr_mono N inf_le_left)
    | succ k ih =>
      obtain ⟨v, hv, hstep⟩ := step T (by omega) R hR
      have hnext : (insert v T).card + k ≤ d := by
        rw [card_insert_of_notMem hv]
        omega
      rw [expect_resample v]
      calc
        _ ≤ 𝔼 y : Y, (ρ ^ k * qr (R ⊓ C v y) N + k * e) := by
          apply expect_le_expect
          intro y _
          refine le_trans ?_ (ih (insert v T) (R ⊓ C v y) hnext (inf_le_left.trans hR))
          apply expect_le_expect
          intro σ _
          apply qr_mono
          refine le_inf (le_inf inf_le_left (inf_le_right.trans ?_)) ?_
          · exact iInf₂_le_of_le v hv (by rw [update_self])
          · refine le_iInf₂ (fun i hi => inf_le_right.trans ?_)
            have hi' : i ≠ v ∧ i ∉ T := by simpa using hi
            exact iInf₂_le_of_le i hi'.2 (by rw [update_of_ne hi'.1])
        _ = ρ ^ k * (𝔼 y : Y, qr (R ⊓ C v y) N) + k * e := by
          rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
        _ ≤ ρ ^ k * (ρ * qr R N + e) + k * e :=
          add_le_add_left (mul_le_mul_of_nonneg_left hstep (pow_nonneg hρ k)) _
        _ ≤ ρ ^ (k + 1) * qr R N + ↑(k + 1) * e := by
          have herr : ρ ^ k * e ≤ e := mul_le_of_le_one_left he (pow_le_one₀ hρ hρ')
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          linarith only [herr]
  simpa using aux d ∅ R₀ (by simp) le_rfl

end Ramsey
