module
public import Ramsey.Definitions

@[expose] public section

/-! # Boolean evaluation and block width
A formal monomial may have repeated variables. On the cube, only their
support matters. The total degree pays for every distinct variable in each
block, so fewer than `r` blocks can exceed the cutoff `t`.
-/

noncomputable section
open Function Finset MvPolynomial
namespace Ramsey

variable {ι β F : Type} [Field F]

/-- Evaluate a formal polynomial on a tuple of Boolean strings. -/
def peval (p : MvPolynomial (ι × β) F) (a : ι → β → Bool) : F :=
  MvPolynomial.eval (fun v => if a v.1 v.2 then (1 : F) else 0) p

section Width

variable [Fintype β]

private def blockSupport (e : (ι × β) →₀ ℕ) (i : ι) : Finset β :=
  univ.filter fun b => e (i, b) ≠ 0

variable [Fintype ι]

private lemma sum_blockSupport_le (e : (ι × β) →₀ ℕ) :
    ∑ i, (blockSupport e i).card ≤ e.sum (fun _ n => n) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [blockSupport, card_filter]
  refine sum_le_sum fun b _ => ?_
  split <;> omega

private lemma peval_monomial_eq (e : (ι × β) →₀ ℕ) (c : F) (a : ι → β → Bool) :
    peval (monomial e c) a = c * ∏ i, bitMon F (blockSupport e i) (a i) := by
  rw [peval, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [bitMon, blockSupport, prod_filter]
  refine prod_congr rfl fun b _ => ?_
  by_cases h : e (i, b) = 0
  · simp [h]
  · cases a i b <;> simp [h]

variable [DecidableEq ι]

private lemma peval_monomial_width (e : (ι × β) →₀ ℕ) (c : F) {t r : ℕ}
    (h : e.sum (fun _ n => n) < r * (t + 1)) :
    peval (monomial e c) ∈ widthSpace (rm F t) (r - 1) := by
  let S := univ.filter fun i => t < (blockSupport e i).card
  have hS : S.card ≤ r - 1 := by
    have bound : S.card * (t + 1) < r * (t + 1) := calc
      _ = ∑ _i ∈ S, (t + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, (blockSupport e i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, (blockSupport e i).card := sum_le_sum_of_subset (subset_univ S)
      _ ≤ e.sum (fun _ n => n) := sum_blockSupport_le e
      _ < r * (t + 1) := h
    have := Nat.lt_of_mul_lt_mul_right bound
    omega
  unfold widthSpace
  refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS ?_)
  simp only [boxSpace, Submodule.mem_iInf]
  intro i hi a
  have hc : (blockSupport e i).card ≤ t := by simpa [S] using hi
  have hm : bitMon F (blockSupport e i) ∈ rm F t :=
    Submodule.subset_span ⟨_, hc, rfl⟩
  let d := c * ∏ j ∈ univ.erase i, bitMon F (blockSupport e j) (a j)
  have hsection : (fun v => peval (monomial e c) (update a i v)) =
      d • bitMon F (blockSupport e i) := by
    funext v
    rw [peval_monomial_eq, ← mul_prod_erase univ _ (mem_univ i), update_self,
      Pi.smul_apply, smul_eq_mul]
    unfold d
    rw [mul_assoc, mul_comm (bitMon F (blockSupport e i) v)]
    congr 2
    refine prod_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [hsection]
  exact (rm F t).smul_mem d hm

/-- Below degree `r * (t + 1)`, Boolean evaluation lies in width `r - 1`
for the code of squarefree monomials of degree at most `t`. -/
theorem peval_width {p : MvPolynomial (ι × β) F} {t r : ℕ}
    (h : p.totalDegree < r * (t + 1)) :
    peval p ∈ widthSpace (rm F t) (r - 1) := by
  have hexpand : peval p = ∑ e ∈ p.support, peval (monomial e (p.coeff e)) := by
    funext a
    rw [Finset.sum_apply]
    unfold peval
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hexpand]
  refine Submodule.sum_mem _ fun e he => ?_
  exact peval_monomial_width e _ ((le_totalDegree he).trans_lt h)

end Width

section Clauses

variable [Fintype β]

/-- A product of literals testing that block `i` equals label `x`. -/
def blockIndicator (i : ι) (x : β → Bool) : MvPolynomial (ι × β) F :=
  ∏ b, if x b then X (i, b) else 1 - X (i, b)

/-- Falsity polynomial for the clause excluding the indicated pair. -/
def forbid (i j : ι) (x y : β → Bool) : MvPolynomial (ι × β) F :=
  blockIndicator i x * blockIndicator j y

theorem peval_blockIndicator (i : ι) (x : β → Bool) (a : ι → β → Bool) :
    peval (blockIndicator (F := F) i x) a = if a i = x then 1 else 0 := by
  rw [peval, blockIndicator, map_prod]
  calc
    _ = ∏ b, if a i b = x b then (1 : F) else 0 := by
      refine prod_congr rfl fun b _ => ?_
      cases x b <;> cases ha : a i b <;> simp [ha]
    _ = _ := by simp [Fintype.prod_ite_zero, funext_iff]

@[simp] theorem peval_forbid (i j : ι) (x y : β → Bool) (a : ι → β → Bool) :
    peval (forbid (F := F) i j x y) a = if a i = x ∧ a j = y then 1 else 0 := by
  have hm : peval (forbid (F := F) i j x y) a =
      peval (blockIndicator i x) a * peval (blockIndicator j y) a := by
    rw [forbid, peval, map_mul]
    rfl
  rw [hm, peval_blockIndicator, peval_blockIndicator]
  split_ifs <;> simp_all

end Clauses

end Ramsey
