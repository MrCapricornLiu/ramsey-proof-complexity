module
public import Ramsey.Simultaneous.History

/-! # Continue from rank zero under a power contraction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

open Ramsey.Simultaneous
variable {X Y : Type} [DecidableEq X]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (R₀ : Submodule F V) (C : X → Y → Submodule F V)

variable [FiniteDimensional F V] [Fintype X] [Fintype Y] [Nonempty Y]
variable {ρ q : ℝ} {d L : ℕ}

def Step (N : Submodule F V) (d L : ℕ) (ρ : ℝ) : Prop :=
  ∀ T : Finset X, T.card < d → ∀ R : Submodule F V, R ≤ R₀ →
    ∃ v ∉ T, (𝔼 y : Y, qr (R ⊓ C v y) N ^ L) ≤ ρ * qr R N ^ L

/-- At each terminal history with rank zero, an arbitrary subsequent
experiment may fail with conditional probability at most q. No independence
of the chosen continuation from the history is assumed. -/
theorem continue_bound (N : Submodule F V) (B : (X → Y) → Prop)
    (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (hs : Step R₀ C N d L ρ)
    (finish : ∀ (T : Finset X) (w : X → Y), T.card ≤ d → left R₀ C T w ≤ N →
      (𝔼 σ, flag (B (patch T w σ))) ≤ q)
    (k : ℕ) (T : Finset X) (w : X → Y) (ht : T.card+k ≤ d) :
    (𝔼 σ, flag (B (patch T w σ))) ≤ ρ^k * qr (left R₀ C T w) N ^ L + q := by
  induction k generalizing T w with
  | zero =>
    simp only [pow_zero,one_mul]
    by_cases hz : left R₀ C T w ≤ N
    · exact (finish T w (by omega) hz).trans (le_add_of_nonneg_left (pow_nonneg (qr_nonneg _ _) L))
    apply expect_le univ_nonempty
    intro σ _
    exact le_trans (show flag (B _) ≤ 1 by unfold flag; split <;> norm_num)
      ((one_le_pow₀ (one_le_qr_of_not_le hz)).trans (le_add_of_nonneg_right hq))
  | succ k ih =>
    let R := left R₀ C T w
    obtain ⟨v,hv,hv'⟩ := hs T (by omega) R inf_le_left
    have hn : (insert v T).card + k ≤ d := by rw [card_insert_of_notMem hv]; omega
    rw [expect_resample v (fun σ => flag (B (patch T w σ)))]
    calc
      _ ≤ 𝔼 y : Y, (ρ^k * qr (R ⊓ C v y) N ^ L + q) := by
        apply expect_le_expect
        intro y _
        simp_rw [read_next T w _ hv y]
        unfold R; rw [← left_next R₀ C T w hv y]
        exact ih _ _ hn
      _ = ρ^k * (𝔼 y : Y, qr (R ⊓ C v y) N ^ L) + q := by
        rw [expect_add_distrib,← mul_expect,Fintype.expect_const]
      _ ≤ ρ^k * (ρ * qr R N ^ L) + q :=
        add_le_add_left (mul_le_mul_of_nonneg_left hv' (pow_nonneg hρ k)) _
      _ = _ := by rw [pow_succ, mul_assoc]

end Ramsey.Scale
