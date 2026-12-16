module
public import Ramsey.Simulation
public import Ramsey.RamseyPC
public import Ramsey.Leaf

@[expose] public section
noncomputable section
open MvPolynomial Function
open scoped BigOperators
namespace Ramsey.Parity

variable {ι α β γ : Type}
variable (e : γ ⊕ β ≃ α) (p : ι → γ → Bool)

/-- The assignment of all original bits induced by suffixes. -/
def extendPoint (a : ι → β → Bool) : Var ι α → Bool
  | none => true
  | some (i,b) => embedLabel e p i (a i) b

def pull : Func (Var ι α) →ₗ[K] Arr ι (β → Bool) K where
  toFun f a := f (extendPoint e p a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_eval (P : MvPolynomial (Var ι α) K) :
    pull e p (booleanEval P) = peval (bind₁ (pin e p) P) := by
  funext a
  let ev := fun z : ι × β => if a z.1 z.2 then (1:K) else 0
  have he : (fun z => if extendPoint e p a z then (1:K) else 0) =
      fun z => aeval ev (pin (F:=K) e p z) := by
    funext z
    rcases z with _ | ⟨i,b⟩
    · simp [pin, extendPoint]
    · obtain ⟨c,rfl⟩ := e.surjective b
      cases c with
      | inl c => cases h : p i c <;> simp [extendPoint, embedLabel, pin, h]
      | inr c => simp [extendPoint, embedLabel, pin, ev]
  change aeval (fun z => if extendPoint e p a z then (1:K) else 0) P =
    aeval ev (bind₁ (pin e p) P)
  rw [he, aeval_bind₁]

variable [DecidableEq ι]
variable {G : Family ι (β → Bool)} {t r D : ℕ}

def obstruction (G : Family ι (β → Bool)) (t r : ℕ) :
    Space (Var ι α) := (idealSpace (rm K t) G (r-1)).comap (pull e p)

theorem pull_gate (z : Var ι α) {f : Func (Var ι α)}
    (hf : f ∈ obstruction e p G t r) :
    pull e p (f * coord z) ∈ idealSpace (rm K t) G ((r-1)+1) := by
  have h : pull e p f ∈ idealSpace (rm K t) G (r-1) := hf
  rcases z with _ | ⟨i,b⟩
  · have he : pull e p (f * coord none) = pull e p f := by
      ext a
      simp [pull, coord, extendPoint]
    rw [he]
    exact ideal_mono _ _ (Nat.le_succ _) h
  · let c : (β → Bool) → K := fun x => if embedLabel e p i x b then 1 else 0
    have he : pull e p (f * coord (some (i,b))) = gate i c (pull e p f) := by
      ext a
      cases hx : embedLabel e p i (a i) b <;> simp [pull, coord, extendPoint, gate_apply, c, hx]
    rw [he]
    exact gate_ideal _ h

variable [Fintype ι] [Fintype β]

theorem pull_width {q : Func (Var ι α)} (hv : q ∈ V (Var ι α) D)
    (hd : D < r*(t+1)) : pull e p q ∈ widthSpace (rm K t) (r-1) := by
  obtain ⟨P, hp, rfl⟩ := V_rep hv
  rw [pull_eval]
  apply peval_width
  have hdeg : ∀ z, (pin (F:=K) e p z).totalDegree ≤ 1 := by
    intro z
    rcases pin_leaf (F:=K) e p z with hz | hz | ⟨w, hz⟩ <;> simp [hz]
  exact (totalDegree_bind₁_le _ hdeg P).trans_lt (hp.trans_lt hd)

theorem obstruction_stable (hr : 3 ≤ r) (hd : D < r*(t+1))
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm K t) G S) :
    Stable (obstruction e p G t r) D := by
  classical
  intro k hk f hf h z
  have hG : ∀ S : Finset ι, S.card = (r-1)+1 → Regular (rm K t) G S :=
    fun S hs => hg S (by omega)
  exact descend hG ⟨pull_gate e p z h, pull_width e p (mul_V hf (coord_V z))
    (by omega : k+1 < r*(t+1))⟩

theorem obstruction_proper
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm K t) G S) :
    1 ∉ obstruction e p G t r :=
  const_not_ideal (r := r-1) (fun S hs => hg S (hs.trans (Nat.sub_le _ _)))

variable [Fintype α] [Fintype γ]

omit [Fintype ι] in
theorem obstruction_admissible (hp : Injective p) (g : BitsGraph (α → Bool))
    (hr : 3 ≤ r) (t : ℕ) :
    Admissible (leaf ι g) (obstruction e p
      (sampled (alwaysOn ι) (restrictRows (embedLabel e p) g)) t r) (2*Fintype.card α+1) := by
  apply leaf_admissible
  intro P hP
  unfold obstruction
  rw [Submodule.mem_comap, pull_eval]
  rcases pin_input e p hp g P hP with h | h
  · rw [h, show peval (0 : MvPolynomial (ι × β) K) = 0 by ext; simp [peval]]
    exact Submodule.zero_mem _
  · exact ideal_mono _ _ (by omega : 2 ≤ r-1) (eval_input t h)

end Ramsey.Parity
