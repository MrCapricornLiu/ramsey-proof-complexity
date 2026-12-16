module
public import Ramsey.Gate
public import Ramsey.Polynomial

@[expose] public section
noncomputable section
open MvPolynomial Function
namespace Ramsey

variable {σ ι β F : Type} [Field F]

/-- Ordinary polynomial calculus in syntactic total degree at most D.
Proofs can be unfolded into finite derivation trees without changing degree. -/
inductive PC (A : Set (MvPolynomial σ F)) (D : ℕ) : MvPolynomial σ F → Prop
  | input {p} (ha : p ∈ A) (hd : p.totalDegree ≤ D) : PC A D p
  | boolean (z : σ) (hd : ((X z : MvPolynomial σ F)^2 - X z).totalDegree ≤ D) :
      PC A D (X z ^ 2 - X z)
  | linear {p q} (c d : F) (hp : PC A D p) (hq : PC A D q) : PC A D (c • p + d • q)
  | times {p} (z : σ) (hp : PC A D p) (hd : (X z * p).totalDegree ≤ D) :
      PC A D (X z * p)

variable [DecidableEq ι] [Fintype β]

/-- All two-block exclusions. The graph family determines which pairs are
legal. The order of the two distinct colors is immaterial. -/
def inputs (G : Family ι (β → Bool)) (F : Type) [Field F] :
    Set (MvPolynomial (ι × β) F) :=
  {p | ∃ i j, i ≠ j ∧ ∃ x y, p = forbid i j x y ∧
    ∀ a, G.K {i,j} a → ¬(a i = x ∧ a j = y)}

omit [Fintype β] in
theorem rm_const (F : Type) [Field F] (t : ℕ) (c : F) :
    (fun _ : β → Bool => c) ∈ rm F t := by
  have h : bitMon F (∅ : Finset β) ∈ rm F t :=
    Submodule.subset_span ⟨∅, by simp, rfl⟩
  simpa [bitMon, Pi.smul_def] using (rm F t).smul_mem c h

variable {G : Family ι (β → Bool)} {t r D : ℕ} {p : MvPolynomial (ι × β) F}

theorem eval_input (t : ℕ) (hp : p ∈ inputs G F) :
    peval p ∈ idealSpace (rm F t) G 2 := by
  obtain ⟨i, j, _, x, y, rfl, h⟩ := hp
  have hc : ({i,j} : Finset ι).card ≤ 2 := by
    simpa using Finset.card_insert_le i ({j} : Finset ι)
  apply part_le_ideal (rm F t) G hc
  constructor
  · intro a ha
    simp [h a ha]
  · refine mem_box.mpr fun l hl a => ?_
    have hi : i ≠ l := fun e => hl (by simp [e])
    have hj : j ≠ l := fun e => hl (by simp [e])
    simp only [peval_forbid, update_of_ne hi, update_of_ne hj]
    exact rm_const _ _ _

variable [Fintype ι]

theorem pc_invariant (hr : 3 ≤ r) (hd : D < r * (t+1))
    (hg : ∀ S : Finset ι, S.card = r → Regular (rm F t) G S)
    (hp : PC (inputs G F) D p) :
    peval p ∈ idealSpace (rm F t) G (r-1) := by
  classical
  induction hp with
  | input ha _ => exact ideal_mono _ _ (show 2 ≤ r-1 by omega) (eval_input t ha)
  | boolean z _ =>
    have he : peval ((X z : MvPolynomial (ι × β) F)^2 - X z) = 0 := by
      funext a
      simp only [peval, map_sub, map_pow, eval_X]
      split <;> simp
    rw [he]
    exact Submodule.zero_mem _
  | @linear p q c d _ _ h₁ h₂ =>
    have he : peval (c • p + d • q) = c • peval p + d • peval q := by
      funext a
      simp [peval, MvPolynomial.smul_eq_C_mul]
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c h₁) (Submodule.smul_mem _ d h₂)
  | @times p z _ hm ih =>
    have he : peval (X z * p) =
        gate z.1 (fun x : β → Bool => if x z.2 then (1:F) else 0) (peval p) := by
      funext a
      simp [peval, gate_apply]
    have hg' : ∀ S : Finset ι, S.card = (r-1)+1 → Regular (rm F t) G S :=
      fun S h => hg S (by omega)
    apply descend hg'
    refine ⟨?_, peval_width (hm.trans_lt hd)⟩
    rw [he]
    exact gate_ideal _ ih

theorem const_not_ideal (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F t) G S) :
    (1 : Arr ι (β → Bool) F) ∉ idealSpace (rm F t) G r := by
  classical
  induction r with
  | zero =>
    rw [ideal_zero]
    exact fun h => one_ne_zero (congrFun (show (1 : Arr ι (β → Bool) F) = 0 from h)
      (fun _ _ => false))
  | succ r ih =>
    intro h
    apply ih (fun S hs => hg S (hs.trans (Nat.le_succ _)))
    refine descend (fun S hs => hg S hs.le) ⟨h, ?_⟩
    apply box_le_width (rm F t) (show (∅ : Finset ι).card ≤ r by simp)
    exact mem_box.mpr fun _ _ _ => rm_const F t 1

/-- The deterministic degree theorem. -/
theorem no_pc_of_regular (hr : 3 ≤ r) (hd : D < r * (t+1))
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F t) G S) :
    ¬ PC (inputs G F) D 1 := by
  intro h
  have hi := pc_invariant hr hd (fun S hs => hg S hs.le) h
  have h1 : peval (1 : MvPolynomial (ι × β) F) = 1 := by ext; simp [peval]
  rw [h1] at hi
  exact const_not_ideal (fun S hs => hg S (hs.trans (Nat.sub_le r 1))) hi

end Ramsey
