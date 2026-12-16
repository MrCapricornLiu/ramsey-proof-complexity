module
public import Ramsey.Challenge
public import Ramsey.MainBound
public import Ramsey.SimpleModel

@[expose] public section
noncomputable section
open Ramsey
open scoped BigOperators Classical
namespace BinaryRamsey

variable {m n : ℕ}

theorem bit_inj (x y : Bool) : bit x = bit y ↔ x = y := by
  revert x y
  decide

theorem holds_single (a : Assignment m) (z : Variable m) (v : Bool) :
    Holds a ({z},v) ↔ a z = v := by simp [Holds, bit_inj]

theorem sat_union (a : Assignment m) (A B : Clause m) :
    Sat a (A ∪ B) ↔ Sat a A ∨ Sat a B := by
  simp only [Sat, Finset.mem_union]
  grind

theorem sat_insert (a : Assignment m) (e : Equation m) (A : Clause m) :
    Sat a (insert e A) ↔ Holds a e ∨ Sat a A := by
  simp only [Sat, Finset.mem_insert]
  grind

theorem sat_mismatch (a : Assignment m) (i : Position m) (x : Vertex m) :
    Sat a (mismatch i x) ↔ (fun b => a (some (i,b))) ≠ x := by
  simp only [Sat, mismatch, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, h⟩ he
    rw [holds_single] at h
    have h' : a (some (i,b)) = x b := congrFun he b
    rw [h'] at h
    simp at h
  · intro h
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    have hn : ∀ x y : Bool, x ≠ y → x = !y := by decide
    exact ⟨_, ⟨b,rfl⟩, (holds_single _ _ _).mpr (hn _ _ hb)⟩

theorem sat_clause (g : RG m) (a : Assignment m)
    (i j : Position m) (x y : Vertex m) :
    ¬ Sat a (clause (simple g) i j x y) ↔
      (fun b => a (some (i,b))) = x ∧ (fun b => a (some (j,b))) = y ∧
        (x = y ∨ edge g x y ≠ a none) := by
  have h : decide ((simple g).Adj x y) = edge g x y := by
    simp [simple_adj]
  by_cases he : x = y
  · simp [clause, he, sat_union, sat_mismatch]
  · rw [clause]
    simp only [he, ↓reduceIte, h, sat_insert, sat_union, sat_mismatch,
      holds_single, false_or]
    tauto

theorem unsat_of_good (g : RG m) (hg : Parity.Good g) : Unsat (simple g) := by
  rintro ⟨a,ha⟩
  apply hg.1
  refine ⟨a, ?_⟩
  rintro _ ⟨i,j,hij,x,y,rfl⟩
  rw [booleanEval_ramseyInput]
  apply ite_eq_right
  intro h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (sat_clause g a i j x y).mpr h (ha _ ⟨i,j,hlt,x,y,rfl⟩)
  · apply (sat_clause g a j i y x).mpr _ (ha _ ⟨j,i,hgt,y,x,rfl⟩)
    exact ⟨h.2.1,h.1,h.2.2.imp Eq.symm (by simp [edge, Bool.xor_comm])⟩

def falseSet (C : Clause m) : Set (Assignment m) := {a | ¬Sat a C}

/-- A form evaluating to one exactly when this equation holds. -/
def truth (e : Equation m) : Parity.Func (Variable m) :=
  (∑ z ∈ e.1, Parity.coord z) - bit (!e.2) • 1

theorem truth_zero (a : Assignment m) (e : Equation m) :
    truth e a = 0 ↔ ¬Holds a e := by
  have h : ∀ (x : ZMod 2) (b : Bool), x - bit (!b) = 0 ↔ ¬x = bit b := by decide
  rw [truth, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact h _ _

theorem falseSet_flat (C : Clause m) : Parity.Flat (falseSet C) := by
  let A := truth '' (C : Set (Equation m))
  have he : falseSet C = {x | ∀ g ∈ A, g x = 0} := by
    ext a
    constructor
    · rintro h _ ⟨e,he,rfl⟩
      exact (truth_zero _ _).mpr fun hv => h ⟨e,he,hv⟩
    · rintro h ⟨e,he,hv⟩
      exact (truth_zero _ _).mp (h _ ⟨e,he,rfl⟩) hv
  rw [he]
  apply Parity.flat_zeros
  rintro _ ⟨e,_,rfl⟩
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => Parity.coord_V _)
    (Submodule.smul_mem _ _ (Parity.one_V _ 1))

theorem resolve_cover (A B : Clause m) (f : Finset (Variable m)) :
    falseSet (A ∪ B) ⊆ falseSet (insert (f,false) A) ∪ falseSet (insert (f,true) B) := by
  intro a h
  have h' := (not_congr (sat_union a A B)).mp h
  have hsplit : ¬Holds a (f,false) ∨ ¬Holds a (f,true) := by
    unfold Holds
    exact Classical.or_iff_not_imp_left.mpr fun ht h₁ =>
      (by decide : bit false ≠ bit true) ((not_not.mp ht).symm.trans h₁)
  simp only [Set.mem_union, falseSet, Set.mem_ofPred_eq, sat_insert]
  tauto

/-- The reduction preserves the very same topological indexing. -/
def affineProof (g : RG m) (π : Refutation (simple g) n) :
    Parity.Refutation (Parity.leaf (Positions m) g) n where
  line i := falseSet (π.line i)
  flat i := falseSet_flat _
  rule i := by
    rcases π.rule i with h | ⟨j,hj,hw⟩ | ⟨j,k,hj,hk,A,B,f,h₁,h₂,h₃⟩
    · obtain ⟨u,v,hu,x,y,h⟩ := h
      left
      refine ⟨u,v,hu.ne,x,y,?_⟩
      rw [h]
      intro a ha
      rw [booleanEval_ramseyInput, ite_eq_left ((sat_clause g a u v x y).mp ha)]
    · exact .inr ⟨j,j,hj,hj, fun a ha => Or.inl (fun h => ha (hw a h))⟩
    · right
      refine ⟨j,k,hj,hk,?_⟩
      rw [h₁,h₂,h₃]
      exact resolve_cover _ _ _
  root := by
    obtain ⟨i,hi⟩ := π.root
    exact ⟨i, by simp [hi, falseSet, Sat]⟩

theorem hard_of_good (g : RG m) (hg : Parity.Good g) :
    Hard (1/2^37) (simple g) := by
  refine ⟨unsat_of_good g hg, fun n π => le_trans ?_ (hg.2 n (affineProof g π))⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have he : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (m:ℝ))]

end BinaryRamsey
