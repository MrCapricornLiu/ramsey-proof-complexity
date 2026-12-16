module
public import Ramsey.Amplification
public import Ramsey.RobustNumbers
public import Ramsey.Solution

@[expose] public section

/-! # Permutations and families of graph transformations

The choice of a labeling may depend on the entire input graph. We pay
the union bound for short proofs, but the Ramsey property need only be
verified once.
-/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {a b m B t : ℕ} {z : ℝ}

def Tiny (z : ℝ) (t : ℕ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∃ n, Nonempty (Refutation G n) ∧ 2*(n:ℝ) < Real.exp (z*t/2)

/-- Parameterized size tail, using every test in the packing. -/
theorem tiny_bound (e : Fin a ⊕ Fin b ≃ Fin m) (hb : 512 ≤ b)
    (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*B) ≤ 2^a)
    (hw : 2*m+1 ≤ t) (hd : 3*t+2 < threshold b)
    (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (Variable m) : ℝ) ≤ t) :
    (𝔼 G : SimpleGraph (Vertex m), flag (Tiny z t G)) ≤
      Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := by
  rw [← expect_simple]
  apply amplify Parity.K e hb hk hc
  rintro p hp g h ⟨n,⟨π⟩,hn⟩
  have hr : 3 ≤ b/8 := by omega
  have stab := Parity.obstruction_stable e p hr hd h
  have had := Parity.obstruction_admissible e p hp g hr (b/32)
  rw [Fintype.card_fin] at had
  exact hn.not_ge (Parity.affine_size (affineProof g π) stab (Parity.obstruction_proper e p h)
    had hw le_rfl hz hz' ht)

/-- A union bound for arbitrary finite families of bijections. -/
theorem transformed_bound {X T : Type} [Fintype X] [Fintype T]
    (P : X → Prop) (U : T → Equiv.Perm X) {δ : ℝ} (h : (𝔼 x, flag (P x)) ≤ δ) :
    (𝔼 x, flag (∃ i, P (U i x))) ≤ Fintype.card T * δ := by
  apply flag_union_bound _ (fun i x => P (U i x)) (fun _ h => h)
  intro i
  exact le_trans (Fintype.expect_equiv (U i) _ (fun x => flag (P x)) (fun _ => rfl)).le h

def reindex {V : Type} (u : Equiv.Perm V) : Equiv.Perm (SimpleGraph V) where
  toFun := fun G => G.comap u
  invFun := fun G => G.comap u.symm
  left_inv := by intro G; ext; simp [Function.comp_def]
  right_inv := by intro G; ext; simp [Function.comp_def]

theorem reindex_simple (u : Equiv.Perm (Vertex m)) (g : RG m) :
    reindex u (simple g) = simple (fun x y => g (u x) (u y)) := rfl

theorem unsat_of_not_bad (u : Equiv.Perm (Vertex m)) (g : RG m)
    (hg : ¬RamseyBad (Positions m) g) : Unsat (reindex u (simple g)) := by
  rw [reindex_simple]
  let h : RG m := fun x y => g (u x) (u y)
  rintro ⟨a,ha⟩
  let x : Position m → Vertex m := fun i b => a (some (i,b))
  have pair : ∀ i j, i < j → x i ≠ x j ∧ edge h (x i) (x j) = a none := by
    intro i j hij
    have hc := ha _ ⟨i,j,hij,x i,x j,rfl⟩
    have hn : ¬(x i = x j ∨ edge h (x i) (x j) ≠ a none) :=
      fun ht => (sat_clause h a i j (x i) (x j)).mpr ⟨rfl,rfl,ht⟩ hc
    exact ⟨fun he => hn (.inl he), by_contra fun he => hn (.inr he)⟩
  apply hg
  refine ⟨fun i => u (x i), a none, ?_, ?_⟩
  · intro i j hij
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij' | hij'
    · exact (pair i j hij').1 (u.injective hij)
    · exact (pair j i hij').1 (u.injective hij.symm)
  · intro i j hij
    change edge h (x i) (x j) = a none
    rcases lt_or_gt_of_ne hij with hij' | hij'
    · exact (pair i j hij').2
    · simpa only [edge, Bool.xor_comm (h (x j) (x i))] using (pair j i hij').2

open Ramsey.Parity (rb copies rz rt robust_params robust_union robust_size)

theorem tiny_all (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (∃ u : Equiv.Perm (Vertex m),
      Tiny rz (rt m) (reindex u G))) ≤ (1/2:ℝ)^m := by
  obtain ⟨hb,hk,hc,hw,hd,ht⟩ := robust_params hm
  let e : Fin (m-rb m) ⊕ Fin (rb m) ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, rb]
    omega)
  have h := tiny_bound e hb hk hc hw hd (by unfold rz; positivity) (by unfold rz; norm_num) ht
  have hhalf : Real.exp (-(2:ℝ)^(rb m/8)) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := rb m/8)])
        (Real.add_one_le_exp _))
  have h' := transformed_bound _ reindex (h.trans (pow_le_pow_left₀ (Real.exp_pos _).le
    hhalf (copies m * copies m)))
  apply h'.trans
  simpa [Fintype.card_perm, Vertex] using robust_union hm

/-- Simultaneous in all labelings, including the Ramsey property. -/
theorem all_labelings (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      Hard (1/2^45) (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := tiny_all hm
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  by_cases hbad : RamseyBad (Fin (3*m)) g
  · simp only [flag, hbad, ↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad (Fin (3*m)) g) = 0 from ite_eq_right hbad, zero_add]
  apply flag_mono
  intro h
  by_contra htiny
  apply h
  intro u
  refine ⟨unsat_of_not_bad u g hbad, ?_⟩
  intro n π
  have h : Real.exp (rz * rt m / 2) ≤ 2 * (n:ℝ) :=
    le_of_not_gt fun h' => htiny ⟨u,n,⟨π⟩,h'⟩
  apply le_trans _ (robust_size hm h)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have he : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (m:ℝ))]

end BinaryRamsey
