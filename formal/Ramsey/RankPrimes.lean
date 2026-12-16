module
public import Mathlib

@[expose] public section

/-! # Ranks of zero-one matrices across characteristics

A nonzero minor of maximal order over the rationals certifies the same rank
outside the prime divisors of its integer determinant. The bound on the number
of exceptional primes uses only the number of rows.
-/

noncomputable section
namespace Ramsey

variable {X Y F K : Type} [Field F] [Field K]

/-- Rank over a field after interpreting the two entries as zero and one. -/
def bitRank (F : Type) [Field F] [Fintype Y] (A : Matrix X Y Bool) : ℕ :=
  (A.map (fun b => if b then (1 : F) else 0)).rank

/-- Choose a spanning family of columns indexed by the rank. -/
private theorem select_columns [Fintype X] [Fintype Y] (M : Matrix X Y F)
    {d : ℕ} (h : M.rank = d) : ∃ c : Fin d → Y, (M.submatrix id c).rank = d := by
  subst d
  rw [M.rank_eq_finrank_span_cols]
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.col)
  choose c hc using hf
  have he : (M.submatrix id c).col = f := funext hc
  refine ⟨c, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols, he, hspan]

private theorem maximal_minor [Fintype X] [Fintype Y] (M : Matrix X Y F) :
    ∃ (r : Fin M.rank → X) (c : Fin M.rank → Y), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := select_columns M rfl
  obtain ⟨r, hr⟩ := select_columns (M.submatrix id c).transpose
    ((Matrix.rank_transpose _).trans hc)
  have h : (M.submatrix r c).rank = M.rank :=
    (Matrix.rank_transpose (M.submatrix r c)).symm.trans hr
  refine ⟨r, c, ?_⟩
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (h.trans (Fintype.card_fin _).symm))
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

private theorem bit_det_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) Bool) :
    (B.map (fun b => if b then (1 : ℤ) else 0)).det.natAbs ≤ d.factorial := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans (by simp [Fintype.card_perm])
  intro σ _
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  change Int.natAbsHom (∏ i, if B (σ i) i then (1 : ℤ) else 0) ≤ 1
  rw [map_prod]
  apply Finset.prod_le_one
  intro i _
  split <;> simp

private theorem bit_det_cast (F : Type) [Field F] {d : ℕ} (B : Matrix (Fin d) (Fin d) Bool) :
    ((B.map (fun b => if b then (1 : ℤ) else 0)).det : F) =
      (B.map (fun b => if b then (1 : F) else 0)).det := by
  refine ((Int.castRingHom F).map_det _).trans ?_
  congr 1
  ext i j
  simp [apply_ite]

/-- A maximal minor over one field supplies a lower bound over every field in
which its determinant survives. -/
theorem rank_certificate (F : Type) [Field F] [Fintype X] [Fintype Y]
    (A : Matrix X Y Bool) :
    ∃ a : ℤ, (a : F) ≠ 0 ∧ a.natAbs ≤ (bitRank F A).factorial ∧
      ∀ K : Type, ∀ [Field K], (a : K) ≠ 0 → bitRank F A ≤ bitRank K A := by
  let M := A.map (fun b => if b then (1 : F) else 0)
  obtain ⟨r, c, h⟩ := maximal_minor M
  let B := A.submatrix r c
  refine ⟨(B.map (fun b => if b then (1 : ℤ) else 0)).det, ?_, bit_det_bound B, ?_⟩
  · rw [bit_det_cast]
    exact h
  intro K _ ha
  rw [bit_det_cast] at ha
  have hk := Matrix.rank_of_det_ne_zero ha
  rw [Fintype.card_fin] at hk
  exact hk.symm.le.trans (Matrix.rank_submatrix_le (A.map (fun b => if b then (1 : K) else 0)) r c)

private theorem card_prime_factors_bound {n d : ℕ} (hn : n ≠ 0) (hd : n ≤ d.factorial) :
    n.primeFactors.card ≤ d ^ 2 := by
  apply (pow_le_pow_iff_right₀ (show (1 : ℕ) < 2 by decide)).mp
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd
    _ ≤ d ^ d := hd.trans d.factorial_le_pow
    _ ≤ (2 ^ d) ^ d := Nat.pow_le_pow_left d.lt_two_pow_self.le d
    _ = 2 ^ (d ^ 2) := by rw [← pow_mul, sq]

variable [Fintype X] [Fintype Y]

theorem rank_le_of_char_dvd (h : ringChar F ∣ ringChar K) (A : Matrix X Y Bool) :
    bitRank F A ≤ bitRank K A := by
  obtain ⟨a, ha, -, hle⟩ := rank_certificate F A
  refine hle K (fun hk => ha ?_)
  rw [CharP.intCast_eq_zero_iff F (ringChar F), Int.natCast_dvd]
  rw [CharP.intCast_eq_zero_iff K (ringChar K), Int.natCast_dvd] at hk
  exact h.trans hk

/-- The rank of a zero-one matrix depends only on the characteristic. -/
theorem rank_same_char (h : ringChar F = ringChar K) (A : Matrix X Y Bool) :
    bitRank F A = bitRank K A :=
  le_antisymm (rank_le_of_char_dvd h.dvd A) (rank_le_of_char_dvd h.symm.dvd A)

/-- For an `m`-row zero-one matrix, at most `m²` characteristics can have
rank different from the rank over the rationals. -/
theorem rank_exceptional (A : Matrix X Y Bool) :
    ∃ s : Finset ℕ, s.card ≤ (Fintype.card X) ^ 2 ∧
      ∀ F : Type, ∀ [Field F], ringChar F ∉ s → bitRank F A = bitRank ℚ A := by
  obtain ⟨a, ha, hb, hle⟩ := rank_certificate ℚ A
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mt Int.cast_eq_zero.mpr ha)
  have hd : bitRank ℚ A ≤ Fintype.card X := Matrix.rank_le_card_height _
  refine ⟨a.natAbs.primeFactors, (card_prime_factors_bound hn hb).trans
    (Nat.pow_le_pow_left hd 2), ?_⟩
  intro F _ hF
  have hdiv : ringChar F ∣ ringChar ℚ := by
    rw [show ringChar ℚ = 0 from ringChar.eq_zero]
    exact dvd_zero _
  refine le_antisymm (rank_le_of_char_dvd hdiv A) (hle F ?_)
  intro hz
  rw [CharP.intCast_eq_zero_iff F (ringChar F), Int.natCast_dvd] at hz
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hp
  · exact hF (Nat.mem_primeFactors.mpr ⟨hp, hz, hn⟩)
  · exact hn (zero_dvd_iff.mp (hp ▸ hz))

end Ramsey
