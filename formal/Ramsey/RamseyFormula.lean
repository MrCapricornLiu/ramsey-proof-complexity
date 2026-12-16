module
public import Ramsey.Substitution
public import Ramsey.GraphModel

@[expose] public section
noncomputable section
open MvPolynomial Function
namespace Ramsey

variable {ι α β γ F : Type} [Field F]
abbrev Var (ι α : Type) := Option (ι × α)

/-- A pair test is multiplied by one selector factor. For equal vertices
there is no selector. Otherwise 1 selects cliques and 0 independent sets. -/
def selector (g : BitsGraph (α → Bool)) (x y : α → Bool) :
    MvPolynomial (Var ι α) F := by
  classical
  exact if x = y then 1 else if edge g x y then 1 - X none else X none

variable [Fintype α]

def labelTest (i : ι) (x : α → Bool) : MvPolynomial (Var ι α) F :=
  ∏ a, if x a then X (some (i, a)) else 1 - X (some (i, a))

def ramseyInput (g : BitsGraph (α → Bool)) (i j : ι) (x y : α → Bool) :
    MvPolynomial (Var ι α) F :=
  labelTest i x * labelTest j y * selector g x y

/-- Both orientations of each distinct pair of positions are allowed. -/
def ramseyInputs (ι F : Type) [Field F] (g : BitsGraph (α → Bool)) :
    Set (MvPolynomial (Var ι α) F) :=
  {q | ∃ i j, i ≠ j ∧ ∃ x y, q = ramseyInput g i j x y}

variable (e : γ ⊕ β ≃ α) (p : ι → γ → Bool)

def pref (x : α → Bool) (a : γ) := x (e (.inl a))

def suf (x : α → Bool) (b : β) := x (e (.inr b))

def embedLabel (i : ι) (x : β → Bool) : α → Bool :=
  fun a => Sum.elim (p i) x (e.symm a)

omit [Fintype α] in
theorem embed_eq {i : ι} {x : α → Bool} (hx : pref e x = p i) :
    embedLabel e p i (suf e x) = x := by
  funext a
  obtain ⟨a, rfl⟩ := e.surjective a
  cases a with
  | inl a => simpa [embedLabel, pref] using (congrFun hx a).symm
  | inr b => simp [embedLabel, suf]

omit [Fintype α] in
theorem embed_inj (hp : Injective p) : Injective (uncurry (embedLabel e p)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  apply Prod.ext
  · apply hp
    funext a
    simpa [uncurry, embedLabel] using congrFun h (e (.inl a))
  · funext b
    simpa [uncurry, embedLabel] using congrFun h (e (.inr b))

/-- Restrict y to 1 and position i to the subcube with prefix p i. -/
def pin : Var ι α → MvPolynomial (ι × β) F
  | none => 1
  | some (i,a) => Sum.elim (fun z => if p i z then 1 else 0) (fun b => X (i,b)) (e.symm a)

omit [Fintype α] in
theorem pin_leaf (z : Var ι α) :
    pin (F := F) e p z = 0 ∨ pin (F := F) e p z = 1 ∨
      ∃ w, pin (F := F) e p z = X w := by
  rcases z with _ | ⟨i,a⟩
  · exact .inr (.inl rfl)
  · obtain ⟨a,rfl⟩ := e.surjective a
    cases a with
    | inl a => cases h : p i a <;> simp [pin, h]
    | inr b => exact .inr (.inr ⟨(i,b), by simp [pin]⟩)

variable [Fintype β] [Fintype γ]

open scoped Classical in
theorem pin_test (i : ι) (x : α → Bool) :
    bind₁ (pin e p) (labelTest (F := F) i x) =
      if pref e x = p i then blockIndicator i (suf e x) else 0 := by
  rw [labelTest, map_prod, ← e.prod_comp, Fintype.prod_sum_type]
  have hpre : (∏ a : γ, bind₁ (pin (F := F) e p)
      (if x (e (.inl a)) then X (some (i, e (.inl a))) else 1 - X (some (i, e (.inl a))))) =
      ∏ a : γ, if pref e x a = p i a then (1 : MvPolynomial (ι × β) F) else 0 := by
    apply Finset.prod_congr rfl
    intro a _
    cases h : x (e (.inl a)) <;> cases h' : p i a <;> simp [pin, pref, h, h']
  have hsuf : (∏ b : β, bind₁ (pin (F := F) e p)
      (if x (e (.inr b)) then X (some (i, e (.inr b))) else 1 - X (some (i, e (.inr b))))) =
      blockIndicator i (suf e x) := by
    rw [blockIndicator]
    apply Finset.prod_congr rfl
    intro b _
    cases h : x (e (.inr b)) <;> simp [pin, suf, h]
  rw [hpre, hsuf]
  simp [Fintype.prod_ite_zero, funext_iff]

variable [DecidableEq ι]

theorem pin_input (hp : Injective p) (g : BitsGraph (α → Bool))
    (q : MvPolynomial (Var ι α) F) (hq : q ∈ ramseyInputs ι F g) :
    bind₁ (pin e p) q = 0 ∨ bind₁ (pin e p) q ∈
      inputs (sampled (alwaysOn ι) (restrictRows (embedLabel e p) g)) F := by
  classical
  obtain ⟨i,j,hij,x,y,rfl⟩ := hq
  rw [ramseyInput, map_mul, map_mul, pin_test, pin_test]
  by_cases hx : pref e x = p i
  case neg => simp [hx]
  by_cases hy : pref e y = p j
  case neg => simp [hy]
  have hxy : x ≠ y := by
    rintro rfl
    exact hij (hp (hx.symm.trans hy))
  by_cases h : edge g x y = true
  · left
    simp [selector, hxy, h, pin]
  · right
    simp only [hx, hy, ↓reduceIte]
    have hsel : bind₁ (pin (F := F) e p) (selector g x y) = 1 := by
      simp [selector, hxy, h, pin]
    rw [hsel, mul_one]
    refine ⟨i, j, hij, suf e x, suf e y, rfl, ?_⟩
    rintro a ha ⟨hi,hj⟩
    have he := ha.2 i (by simp) j (by simp) hij
    change g (embedLabel e p i (a i)) (embedLabel e p j (a j)) ≠
      g (embedLabel e p j (a j)) (embedLabel e p i (a i)) at he
    rw [hi, hj, embed_eq e p hx, embed_eq e p hy] at he
    apply h
    unfold edge
    cases h₁ : g x y <;> cases h₂ : g y x <;> simp_all only [ne_eq, not_true_eq_false,
      Bool.xor_false, Bool.xor_true, Bool.not_false]

theorem restrict_pc (hp : Injective p) (g : BitsGraph (α → Bool)) {D : ℕ}
    (h : PC (ramseyInputs ι F g) D 1) :
    PC (inputs (sampled (alwaysOn ι) (restrictRows (embedLabel e p) g)) F) D 1 :=
  pc_substitution (pin e p) (pin_leaf e p) (pin_input e p hp g) h

end Ramsey
