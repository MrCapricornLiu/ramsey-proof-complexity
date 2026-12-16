module
public import Ramsey.Parity
public import Ramsey.Semantics

@[expose] public section

/-! # Degree on the Boolean cube
The spaces `V σ k` are spanned by squarefree monomials. Products combine
their supports by union, and stability under multiplication by a coordinate
extends to multiplication by any polynomial within the degree budget.
-/

noncomputable section
open MvPolynomial
namespace Ramsey.Parity

variable {σ : Type} {k a b D : ℕ} {f g : Func σ} {I A : Space σ}

theorem V_mono (σ : Type) : Monotone (V σ) := by
  intro a b hab
  apply Submodule.span_mono
  rintro f ⟨s, hs, rfl⟩
  exact ⟨s, hs.trans hab, rfl⟩

theorem bitMon_V {s : Finset σ} (hs : s.card ≤ k) : bitMon K s ∈ V σ k :=
  Submodule.subset_span ⟨s, hs, rfl⟩

private theorem bitMon_empty (σ : Type) : bitMon K (∅ : Finset σ) = 1 := by
  ext
  simp [bitMon]

theorem one_V (σ : Type) (k : ℕ) : (1 : Func σ) ∈ V σ k := by
  rw [← bitMon_empty]
  exact bitMon_V (by simp)

theorem coord_V (z : σ) : coord z ∈ V σ 1 := by
  have he : bitMon K {z} = coord z := by ext; simp [bitMon, coord]
  rw [← he]
  exact bitMon_V (by simp)

/-- Repeated coordinates in a product are idempotent on Boolean inputs. -/
theorem bitMon_mul [DecidableEq σ] (s t : Finset σ) :
    bitMon K s * bitMon K t = bitMon K (s ∪ t) := by
  funext u
  simp only [Pi.mul_apply, bitMon, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem mul_V (hf : f ∈ V σ a) (hg : g ∈ V σ b) : f * g ∈ V σ (a + b) := by
  classical
  refine Submodule.span_induction₂ (p := fun f g _ _ => f * g ∈ V σ (a + b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [bitMon_mul]
    exact bitMon_V ((Finset.card_union_le s t).trans (Nat.add_le_add hs ht))
  · intro _ _
    simp
  · intro _ _
    simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro c x y _ _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx
  · intro c x y _ _ hy
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hy

private theorem Stable.mul_bitMon (hI : Stable I D) (hf : f ∈ V σ a) (hi : f ∈ I)
    (s : Finset σ) (hd : a + s.card ≤ D) : f * bitMon K s ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [bitMon_empty, mul_one]
  | @insert z s hz ih =>
    rw [Finset.card_insert_of_notMem hz] at hd
    have he : bitMon K (insert z s) = bitMon K s * coord z := by
      funext u
      simp only [Pi.mul_apply, bitMon, Finset.prod_insert hz, coord, mul_comm]
    rw [he, ← mul_assoc]
    exact hI (a + s.card) (by omega) _ (mul_V hf (bitMon_V le_rfl)) (ih (by omega)) z

/-- Single-coordinate closure suffices for all products whose input degree
bounds sum to at most `D`. -/
theorem Stable.mul (hI : Stable I D) (hf : f ∈ V σ a) (hg : g ∈ V σ b) (hi : f ∈ I)
    (hd : a + b ≤ D) : f * g ∈ I := by
  refine Submodule.span_induction (p := fun g _ => f * g ∈ I) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨s, hs, rfl⟩
    exact hI.mul_bitMon hf hi s ((Nat.add_le_add_left hs a).trans hd)
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact I.add_mem hx hy
  · intro c x _ hx
    rw [mul_smul_comm]
    exact I.smul_mem c hx

theorem Approx.deg (h : Approx A k f) (ha : A ≤ V σ 1) : f ∈ V σ k := by
  induction h with
  | one => exact one_V _ _
  | more _ hg ih => exact mul_V ih (Submodule.add_mem _ (one_V _ 1) (ha hg))

/-- Every function in the degree filtration has a formal representative
of at most the indicated total degree, also for infinite variable sets. -/
theorem V_rep (hf : f ∈ V σ k) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ k ∧ Ramsey.booleanEval p = f := by
  refine Submodule.span_induction (p := fun u _ =>
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ k ∧ Ramsey.booleanEval p = u)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨∏ z ∈ s, X z, ?_, ?_⟩
    · refine (totalDegree_finsetProd _ _).trans ?_
      simpa using hs
    · funext u
      simp [booleanEval, bitMon]
  · refine ⟨0, by simp, ?_⟩
    funext u
    simp [booleanEval]
  · rintro _ _ _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), ?_⟩
    funext u
    simp [booleanEval]
  · rintro c _ _ ⟨p, hp, rfl⟩
    refine ⟨c • p, (totalDegree_smul_le _ _).trans hp, ?_⟩
    funext u
    simp [booleanEval, MvPolynomial.smul_eq_C_mul]

end Ramsey.Parity
