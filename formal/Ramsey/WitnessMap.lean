module
public import Ramsey.AllFields
public import Ramsey.DepthLift

@[expose] public section

/-! # An event with simultaneous lower bounds in several proof systems -/
noncomputable section
open scoped BigOperators Classical
open Function
namespace Ramsey

set_option synthInstance.maxSize 1024
variable {a b m B t : ℕ} {z : ℝ}
variable {e : Fin a ⊕ Fin b ≃ Fin m}

theorem tested_congr {g h : RG m} (he : simple g = simple h)
    (F : Type) [Field F] (p : Positions m → Vert a) :
    Tested F e p g ↔ Tested F e p h := by
  let H := fun w => sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) w)
  have hx : ∀ x y, g x y ≠ g y x ↔ h x y ≠ h y x := by
    intro x y
    have hw := (simple_adj g x y).symm.trans
      (show (simple g).Adj x y ↔ edge h x y = true by rw [he,simple_adj])
    have hh : ∀ v w : Bool, v ≠ w ↔ xor v w = true := by decide
    exact (hh _ _).trans (hw.trans (hh _ _).symm)
  have hk : (H g).K = (H h).K := by
    funext S x
    apply propext
    refine and_congr Iff.rfl ?_
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    exact hx _ _
  change (∀ S : Finset (Positions m), S.card ≤ b/8 →
      Regular (rm F (b/32)) (H g) S) ↔ ∀ S : Finset (Positions m), S.card ≤ b/8 →
      Regular (rm F (b/32)) (H h) S
  simp only [Regular, Detects, hk]

def HasTests (e : Fin a ⊕ Fin b ≃ Fin m) (G : SimpleGraph (Vert m)) : Prop :=
  ∀ g : RG m, simple g = G → Witnesses e g

theorem hasTests_simple (g : RG m) : HasTests e (simple g) ↔ Witnesses e g := by
  refine ⟨fun h => h g rfl, ?_⟩
  intro hw h he F _
  obtain ⟨p,hp,ht⟩ := hw F
  exact ⟨p,hp,(tested_congr he F p).mpr ht⟩

theorem family_tests {T : Type} [Fintype T] (U : T → Equiv.Perm (SimpleGraph (Vert m)))
    (e : Fin a ⊕ Fin b ≃ Fin m) (hb : 512 ≤ b)
    (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*(2*B)) ≤ 2^a) :
    (𝔼 G, flag (∃ u, ¬HasTests e (U u G))) ≤ Fintype.card T *
      ((1 + (exCount m b : ℝ)) * Real.exp (-(2:ℝ)^(b/8)) ^ (B*B)) := by
  apply BinaryRamsey.transformed_bound (fun G => ¬HasTests e G) U
  rw [← expect_simple]
  simp_rw [hasTests_simple]
  exact witness_failure e hb hk hc

theorem HasTests.bounds {G : SimpleGraph (Vert m)} (h : HasTests e G) (hb : 512 ≤ b)
    (hw : 2*m+1 ≤ t) (hd : 3*t+2 < threshold b)
    (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ t) :
    AllBounds b t z G := fun g he => (h g he).strong hb hw hd hz hz' ht

def WideAll (b : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  ∀ g : RG m, simple g = G → Parity.WideBounds m b g

theorem HasTests.wide {G : SimpleGraph (Vert m)} (h : HasTests e G) (hb : 512 ≤ b)
    (hk : 3*m ≤ b^2) : WideAll b G := by
  intro g he
  obtain ⟨p,hp,ht⟩ := h g he Parity.K
  exact Parity.wide_of_test e p hp _ hb hk ht

end Ramsey
