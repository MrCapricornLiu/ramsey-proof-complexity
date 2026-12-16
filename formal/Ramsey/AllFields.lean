module
public import Ramsey.Batch
public import Ramsey.TwoTests
public import Ramsey.FullNumbers
public import Ramsey.Robust

@[expose] public section

/-! # Simultaneous hardness for all fields and all vertex labelings -/

noncomputable section
open scoped BigOperators Classical
open Function
namespace Ramsey

set_option synthInstance.maxSize 1024
variable {a b m B t : ℕ} {z : ℝ}

/-- One statement for both models. The field can be chosen after seeing g. -/
def Strong (b t : ℕ) (z : ℝ) (g : RG m) : Prop :=
  (∀ (F : Type) [Field F], ∀ D < threshold b, ¬PC (ramseyInputs (Positions m) F g) D 1) ∧
  (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n → Real.exp (z*t/2) ≤ 2*(n:ℝ))

/-- All fields have witnesses on a common graph. The choice of a passing
prefix test may depend on the field. -/
def Witnesses (e : Fin a ⊕ Fin b ≃ Fin m) (g : RG m) : Prop :=
  ∀ (F : Type) [Field F], ∃ p : Positions m → Vert a, Injective p ∧ Tested F e p g

theorem witness_failure (e : Fin a ⊕ Fin b ≃ Fin m) (hb : 512 ≤ b)
    (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*(2*B)) ≤ 2^a) :
    (𝔼 g : RG m, flag (¬Witnesses e g)) ≤ (1 + (exCount m b : ℝ)) *
      Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := by
  obtain ⟨p,hp,hdis⟩ := double_packing e hc
  have hδ : ∀ u i, (𝔼 g : RG m, flag (Miss e (p u) i g)) ≤
      Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := fun u =>
    miss_bound e (p u) (hp u) (fun _ _ _ _ h h' => (hdis _ _ _ _ _ _ h h').2) hb hk
  have hq : ∀ i g h, (∀ x y, ¬footprint e (p false) x y → g x y = h x y) →
      (Miss e (p true) i g ↔ Miss e (p true) i h) := by
    intro i g h he
    apply miss_local
    rintro x y ⟨r,hr⟩
    apply he
    rintro ⟨s,hs⟩
    exact Bool.false_ne_true (hdis _ _ _ _ _ _ hs hr).1
  apply le_trans _ (two_tests _ _ _ (by positivity) (miss_local e (p false)) hq
    (hδ _ 0) (hδ _) (miss_count e (p false)))
  refine Finset.expect_le_expect fun g _ => flag_mono ?_
  intro hbad
  by_contra hnone
  apply hbad
  have htest : ∀ (F : Type) [Field F], ∃ u r, Tested F e (p u r) g := by
    intro F _
    by_contra! hn
    exact hnone ⟨ringChar F,⟨F,inferInstance,rfl,hn false⟩,⟨F,inferInstance,rfl,hn true⟩⟩
  intro F _
  obtain ⟨u,r,h⟩ := htest F
  exact ⟨p u r,hp u r,h⟩

theorem Witnesses.strong {e : Fin a ⊕ Fin b ≃ Fin m} {g : RG m} (htest : Witnesses e g)
    (hb : 512 ≤ b) (hw : 2*m+1 ≤ t) (hd : 3*t+2 < threshold b)
    (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ t) :
    Strong b t z g := by
  have hr : 3 ≤ b/8 := by omega
  constructor
  · intro F _ D hD hpc
    obtain ⟨p,hp,h⟩ := htest F
    exact no_pc_of_regular hr hD h (restrict_pc e _ hp g hpc)
  · intro n π
    obtain ⟨p,hp,h⟩ := htest Parity.K
    have stab := Parity.obstruction_stable e p hr hd h
    have had := Parity.obstruction_admissible e p hp g hr (b/32)
    rw [Fintype.card_fin] at had
    exact Parity.affine_size π stab (Parity.obstruction_proper e p h) had hw le_rfl hz hz' ht

theorem strong_fail (e : Fin a ⊕ Fin b ≃ Fin m) (hb : 512 ≤ b)
    (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*(2*B)) ≤ 2^a)
    (hw : 2*m+1 ≤ t) (hd : 3*t+2 < threshold b)
    (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ t) :
    (𝔼 g : RG m, flag (¬Strong b t z g)) ≤ (1 + (exCount m b : ℝ)) *
      Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := by
  refine le_trans (Finset.expect_le_expect fun g _ => flag_mono ?_) (witness_failure e hb hk hc)
  exact fun hn h => hn (h.strong hb hw hd hz hz' ht)

theorem strong_congr {g h : RG m} (he : simple g = simple h) :
    Strong b t z g ↔ Strong b t z h := by
  have he' : ∀ x y, edge g x y = edge h x y := by
    intro x y
    rw [Bool.eq_iff_iff, ← simple_adj, ← simple_adj, he]
  have hsel : ∀ (F : Type) [Field F] (x y : Vert m),
      selector (ι:=Positions m) (F:=F) g x y = selector h x y := by
    intro F _ x y
    unfold selector
    rw [he']
  have hl : Parity.leaf (Positions m) g = Parity.leaf (Positions m) h := by
    funext L
    simp only [Parity.leaf, ramseyInput, hsel]
  simp only [Strong, ramseyInputs, hl, ramseyInput, hsel]

/-- The property depends only on the underlying simple graph. -/
def AllBounds (b t : ℕ) (z : ℝ) (G : SimpleGraph (Vert m)) : Prop :=
  ∀ g : RG m, simple g = G → Strong b t z g

theorem allBounds_simple (g : RG m) :
    AllBounds b t z (simple g) ↔ Strong b t z g :=
  ⟨fun h => h g rfl, fun h _ he => (strong_congr he).mpr h⟩

theorem family_bound {T : Type} [Fintype T] (U : T → Equiv.Perm (SimpleGraph (Vert m)))
    (e : Fin a ⊕ Fin b ≃ Fin m) (hb : 512 ≤ b)
    (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*(2*B)) ≤ 2^a)
    (hw : 2*m+1 ≤ t) (hd : 3*t+2 < threshold b)
    (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ t) :
    (𝔼 G, flag (∃ u, ¬AllBounds b t z (U u G))) ≤ Fintype.card T *
      ((1 + (exCount m b : ℝ)) * Real.exp (-(2:ℝ)^(b/8)) ^ (B*B)) := by
  apply BinaryRamsey.transformed_bound (fun G => ¬AllBounds b t z G) U
  rw [← expect_simple]
  simp_rw [allBounds_simple]
  exact strong_fail e hb hk hc hw hd hz hz' ht

end Ramsey
