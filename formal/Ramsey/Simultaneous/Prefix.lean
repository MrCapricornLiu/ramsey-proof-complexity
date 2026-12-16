module
public import Ramsey.Simultaneous.Degree
public import Ramsey.WitnessMap

/-! # One packed test witnesses simultaneous regularity -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Simultaneous

set_option synthInstance.maxSize 1024
variable {a b m B : ℕ}


def good (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a) (g : RG m) : Prop :=
  ∀ (F : Type) [Field F], Tested F e p g

theorem common_simple (e : Fin a ⊕ Fin b ≃ Fin m) (g : RG m) :
    Common e (simple g) ↔ ∃ p, Injective p ∧ good e p g := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,h g rfl⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,fun g' he F _ => (tested_congr he F p).mpr (h F)⟩

theorem one (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (hp : Injective p)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) :
    (𝔼 g : RG m, flag (¬ good e p g)) ≤ Real.exp (-(2:ℝ)^(b/2)) := by
  let f := fun u : Sample (Positions m) (Vert b) Unit =>
    flag (¬ ∀ (F : Type) [Field F], ∀ S : Finset (Positions m), S.card ≤ b / 8 →
      Regular (rm F (b/32)) (sampled (alwaysOn (Positions m)) u) S)
  unfold good Tested
  rw [expect_restrictRows (embedLabel e p) (embed_inj e p hp) f]
  simpa only [Pass,Positions,Fintype.card_fin] using strong_regular (Positions m) (Fin b)
    (by simpa) (by simpa [Positions])

/-- Exponential amplification by tests on disjoint sets of graph bits.
They may have entire vertex subcubes in common. -/
theorem packed (e : Fin a ⊕ Fin b ≃ Fin m)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*B) ≤ 2^a)
    (Bad : RG m → Prop)
    (kill : ∀ p : Positions m → Vert a, Injective p → ∀ g, good e p g → ¬Bad g) :
    (𝔼 g : RG m, flag (Bad g)) ≤ Real.exp (-(2:ℝ)^(b/2)) ^ (B*B) := by
  obtain ⟨p,hp,hcross⟩ := pack_prefix hc
  let D := fun r => inspected e (p r)
  let f := fun r (g : RG m) => flag (¬good e (p r) g)
  have hd : ∀ r s x y, D r x y → D s x y → r = s := by
    rintro r s x y ⟨i,j,hij,u,v,heu,hev⟩ ⟨i',j',_,u',v',heu',hev'⟩
    apply hcross r s i j i' j' hij
    · simpa only [pref_embed] using congrArg (pref e) (heu.trans heu'.symm)
    · simpa only [pref_embed] using congrArg (pref e) (hev.trans hev'.symm)
  have hl : ∀ r g h, (∀ x y, D r x y → g x y = h x y) → f r g = f r h := by
    intro r g h hgh
    simp only [f,good,tested_locally _ e (p r) g h hgh]
  have hprod : ∀ g, flag (Bad g) ≤ ∏ r, f r g := by
    intro g
    by_cases h : Bad g
    · have ht : ∀ r, ¬good e (p r) g := fun r h' => kill _ (hp r) g h' h
      simp [flag, h, f, ht]
    · rw [show flag (Bad g) = 0 from ite_eq_right h]
      exact Finset.prod_nonneg fun r _ => flag_nonnegative _
  apply (Finset.expect_le_expect (s := Finset.univ) fun g _ => hprod g).trans
  rw [expect_prod_disjoint D f hd hl]
  calc
    _ ≤ ∏ _ : Fin B × Fin B, Real.exp (-(2:ℝ)^(b/2)) :=
      Finset.prod_le_prod₀ (fun r _ => Finset.expect_nonneg (f := f r) fun _ _ => flag_nonnegative _)
        (fun r _ => one e (p r) (hp r) hb hk)
    _ = _ := by simp

theorem strong_prefix : StrongPrefixGoal := by
  intro m a b B e hb hk hc T _ U
  apply BinaryRamsey.transformed_bound (fun G => ¬ Common e G) U
  rw [← expect_simple]
  exact packed e hb hk hc (fun g => ¬ Common e (simple g))
    (fun p hp g ht hnone => hnone ((common_simple e g).mpr ⟨p,hp,ht⟩))

theorem prefix_solution : PrefixGoal := by
  intro m a b B e hb hk hc T _ U
  exact (strong_prefix m a b B e hb hk hc T U).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (weaken _) _) (by positivity))

end Ramsey.Simultaneous
