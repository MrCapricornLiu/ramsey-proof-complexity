module
public import Ramsey.Adaptive
public import Ramsey.Sampling

/-! # Adaptive sampling with a continuation after the last row -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous



variable {X Y : Type} [DecidableEq X]

/-- Keep the read coordinates of w, using fresh draws elsewhere. -/
def patch (T : Finset X) (w σ : X → Y) : X → Y := fun v => if v ∈ T then w v else σ v

theorem read_next (T : Finset X) (w σ : X → Y) {v : X} (hv : v ∉ T) (y : Y) :
    patch T w (update σ v y) = patch (insert v T) (update w v y) σ := by
  funext i
  by_cases h : i = v
  · subst i; simp [patch,hv]
  simp [patch,h]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (R₀ : Submodule F V) (C : X → Y → Submodule F V)

def left (T : Finset X) (w : X → Y) : Submodule F V :=
  R₀ ⊓ ⨅ v ∈ T, C v (w v)

theorem left_next (T : Finset X) (w : X → Y) {v : X} (hv : v ∉ T) (y : Y) :
    left R₀ C (insert v T) (update w v y) = left R₀ C T w ⊓ C v y := by
  have old (i : X) (hi : i ∈ T) : update w v y i = w i :=
    update_of_ne (show i ≠ v by rintro rfl; exact hv hi) _ _
  ext z
  simp +contextual [left,Submodule.mem_iInf,old,and_left_comm,and_comm]

variable [FiniteDimensional F V] [Fintype X] [Fintype Y] [Nonempty Y]
variable {ρ e q : ℝ} {d : ℕ}

def Step (N : Submodule F V) (d : ℕ) (ρ e : ℝ) : Prop :=
  ∀ T : Finset X, T.card < d → ∀ R : Submodule F V, R ≤ R₀ →
    ∃ v ∉ T, (𝔼 y : Y, qr (R ⊓ C v y) N) ≤ ρ * qr R N + e

/-- At each terminal history with rank zero, an arbitrary subsequent
experiment may fail with conditional probability at most q. No independence
of the chosen continuation from the history is assumed. -/
theorem continue_bound (N : Submodule F V) (B : (X → Y) → Prop)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hs : Step R₀ C N d ρ e)
    (finish : ∀ (T : Finset X) (w : X → Y), T.card ≤ d → left R₀ C T w ≤ N →
      (𝔼 σ, flag (B (patch T w σ))) ≤ q)
    (k : ℕ) (T : Finset X) (w : X → Y) (ht : T.card+k ≤ d) :
    (𝔼 σ, flag (B (patch T w σ))) ≤ ρ^k * qr (left R₀ C T w) N + k * e + q := by
  induction k generalizing T w with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
    by_cases hz : left R₀ C T w ≤ N
    · exact (finish T w (by omega) hz).trans (le_add_of_nonneg_left (qr_nonneg _ _))
    apply expect_le univ_nonempty
    intro σ _
    exact le_trans (show flag (B _) ≤ 1 by unfold flag; split <;> norm_num)
      ((one_le_qr_of_not_le hz).trans (le_add_of_nonneg_right hq))
  | succ k ih =>
    let R := left R₀ C T w
    obtain ⟨v,hv,hv'⟩ := hs T (by omega) R inf_le_left
    have hn : (insert v T).card + k ≤ d := by rw [card_insert_of_notMem hv]; omega
    rw [expect_resample v (fun σ => flag (B (patch T w σ)))]
    calc
      _ ≤ 𝔼 y : Y, (ρ^k * qr (R ⊓ C v y) N + k*e + q) := by
        apply expect_le_expect
        intro y _
        simp_rw [read_next T w _ hv y]
        unfold R; rw [← left_next R₀ C T w hv y]
        exact ih _ _ hn
      _ = ρ^k * (𝔼 y : Y, qr (R ⊓ C v y) N) + k*e + q := by
        rw [expect_add_distrib,expect_add_distrib,← mul_expect,
          Fintype.expect_const,Fintype.expect_const]
      _ ≤ ρ^k * (ρ * qr R N + e) + k*e + q :=
        add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hv' (pow_nonneg hρ k)) _) _
      _ ≤ _ := by
        have herr := mul_le_of_le_one_left he (pow_le_one₀ hρ hρ' (n:=k))
        rw [pow_succ,Nat.cast_add,Nat.cast_one]
        change _ ≤ ρ^k * ρ * qr R N + _ + _
        linarith only [herr]

end Ramsey.Simultaneous
