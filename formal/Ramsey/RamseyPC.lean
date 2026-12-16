module
public import Ramsey.Clique
public import Ramsey.RamseyFormula
public import Ramsey.FirstMoment

@[expose] public section
noncomputable section
open scoped BigOperators
open Function
set_option synthInstance.maxSize 1024
namespace Ramsey

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β]

theorem prefix_pc (e : γ ⊕ β ≃ α) (p : ι → γ → Bool) (hp : Injective p)
    (F : Type) [Field F] (hb : 512 ≤ Fintype.card β)
    (hk : Fintype.card ι ≤ Fintype.card β ^ 2) :
    (𝔼 g : BitsGraph (α → Bool), flag (∃ D < threshold (Fintype.card β),
      PC (ramseyInputs ι F g) D 1)) ≤ Real.exp (-((2:ℝ)^(Fintype.card β / 8))) := by
  let test := fun a : Sample ι (β → Bool) Unit =>
    flag (∃ D < threshold (Fintype.card β), PC (inputs (sampled (alwaysOn ι) a) F) D 1)
  apply le_trans _ (random_clique_pc_exp ι β F hb hk)
  rw [← expect_restrictRows (embedLabel e p) (embed_inj e p hp) test]
  refine Finset.expect_le_expect fun g _ => flag_mono ?_
  rintro ⟨D, hd, hc⟩
  exact ⟨D, hd, restrict_pc e p hp g hc⟩

abbrev Vert (m : ℕ) := Fin m → Bool
abbrev RG (m : ℕ) := BitsGraph (Vert m)
abbrev Positions (m : ℕ) := Fin (3*m)

def leftBits (m : ℕ) := Nat.clog 2 (3*m)
def rightBits (m : ℕ) := m - leftBits m

theorem prefix_size {m : ℕ} (hm : 12 ≤ m) : leftBits m ≤ m / 2 := by
  have h : ∀ n : ℕ, 6 ≤ n → 6*n + 3 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  apply Nat.clog_le_of_le_pow
  exact (show 3*m ≤ 6 * (m / 2) + 3 by omega).trans (h _ (by omega))

theorem right_size {m : ℕ} (hm : 12 ≤ m) : m ≤ 2 * rightBits m := by
  unfold rightBits
  have := prefix_size hm
  omega

theorem parameter_bounds {m : ℕ} (hm : 1024 ≤ m) :
    512 ≤ rightBits m ∧ 3*m ≤ (rightBits m)^2 ∧ m^2 / 4096 < threshold (rightBits m) := by
  have h := right_size (by omega : 12 ≤ m)
  set b := rightBits m
  have hb : 512 ≤ b := by omega
  refine ⟨hb, ?_, ?_⟩
  · nlinarith
  · unfold threshold
    have h1 : m ≤ 32 * (b / 8) := by omega
    have h2 : m ≤ 64 * (b / 32 + 1) := by omega
    have he := Nat.mul_le_mul h1 h2
    have hp : 0 < b / 8 * (b / 32 + 1) := by exact Nat.mul_pos (by omega) (by omega)
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr
    nlinarith

theorem prefix_exists {m : ℕ} (hm : 12 ≤ m) :
    Nonempty (Fin (leftBits m) ⊕ Fin (rightBits m) ≃ Fin m) ∧
    Nonempty (Positions m ↪ Vert (leftBits m)) := by
  have h := prefix_size hm
  constructor
  · refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, rightBits]
    omega
  · apply Function.Embedding.nonempty_of_card_le
    unfold Positions Vert
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide : 1 < 2) (3*m)

theorem ramsey_pc (F : Type) [Field F] {m : ℕ} (hm : 1024 ≤ m) :
    (𝔼 g : RG m, flag (PC (ramseyInputs (Positions m) F g) (m^2 / 4096) 1)) ≤
      Real.exp (-((2:ℝ)^(rightBits m / 8))) := by
  obtain ⟨⟨e⟩, ⟨p⟩⟩ := prefix_exists (by omega : 12 ≤ m)
  obtain ⟨hb,hk,hd⟩ := parameter_bounds hm
  have h := prefix_pc e p p.injective F (by simpa using hb) (by simpa [Positions] using hk)
  simp only [Fintype.card_fin] at h
  refine le_trans (Finset.expect_le_expect fun g _ => flag_mono ?_) h
  exact fun hp => ⟨_, hd, hp⟩

end Ramsey
