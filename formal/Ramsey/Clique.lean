module
public import Ramsey.Detection
public import Ramsey.Calculus
public import Ramsey.Asymptotic

@[expose] public section
noncomputable section
open scoped BigOperators
set_option synthInstance.maxSize 512
namespace Ramsey


/-- The promised degree threshold on b-bit blocks. -/
def threshold (b : ℕ) : ℕ := b / 8 * (b / 32 + 1)

theorem rm_controls (ι β F : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    [Field F] :
    Controls ι (rm (β := β) F (Fintype.card β / 32))
      (2^(Fintype.card β - Fintype.card β / 32))
      (2^(Fintype.card β / 4)) ((2^Fintype.card β)^Fintype.card ι) where
  dpos := Nat.one_le_two_pow
  dsize := by
    simp only [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  distance := rm_erasure _ _
  lpos := one_le_pow₀ (by norm_num)
  dim := by exact_mod_cast finrank_rm_le β F
  npos := one_le_pow₀ (one_le_pow₀ (by norm_num))
  cap := by simp [Arr]

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  unfold flag
  split_ifs <;> first | linarith | tauto

/-- All degree-bounded refutations are excluded on the same high-probability
event. The proof system may use every valid ordered forbidden pair. -/
theorem random_clique_pc (ι β F : Type) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Field F] (hb : 24 ≤ Fintype.card β) :
    (𝔼 a : Sample ι (β → Bool) Unit, flag (∃ D < threshold (Fintype.card β),
      PC (inputs (sampled (alwaysOn ι) a) F) D 1)) ≤
      cubeErr (Fintype.card β) (Fintype.card ι) := by
  apply le_trans _ (detect_all (rm_controls ι β F) (Fintype.card β / 8))
  refine Finset.expect_le_expect fun a _ => flag_mono ?_
  rintro ⟨D, hd, hp⟩ hr
  exact no_pc_of_regular (r := Fintype.card β / 8) (t := Fintype.card β / 32)
    (by omega) hd hr hp

/-- Explicit tail bound with no asymptotic assumptions. -/
theorem random_clique_pc_exp (ι β F : Type) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Field F] (hb : 512 ≤ Fintype.card β)
    (hk : Fintype.card ι ≤ Fintype.card β ^ 2) :
    (𝔼 a : Sample ι (β → Bool) Unit, flag (∃ D < threshold (Fintype.card β),
      PC (inputs (sampled (alwaysOn ι) a) F) D 1)) ≤
        Real.exp (-((2:ℝ)^(Fintype.card β / 8))) :=
  (random_clique_pc ι β F (by omega)).trans (cubeErr_le_exp hb hk)

end Ramsey
