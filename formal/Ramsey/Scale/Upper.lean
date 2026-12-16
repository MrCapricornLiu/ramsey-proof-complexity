module
public import Ramsey.Scale.Numbers
public import Ramsey.Simultaneous.Prefix

/-! # Probability and packing at the distance times link-density scale -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
open Ramsey.Simultaneous


theorem controls (ι β F : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    [Field F] (hb : 512 ≤ Fintype.card β) :
    Controls ι (rm (β := β) F (Fintype.card β / 32))
      (2*2^(Fintype.card β - Fintype.card β / 32 - 1))
      (↑(2^(Fintype.card β / 4):ℕ)) ((2^Fintype.card β)^Fintype.card ι) := by
  rw [← pow_succ',show Fintype.card β - Fintype.card β / 32 - 1 + 1 =
    Fintype.card β - Fintype.card β / 32 by omega]
  push_cast
  exact rm_controls ι β F

theorem upper_solution : UpperGoal := by
  intro ι β _ _ _ _ hb hk
  have h := all (l:=Fintype.card β/32) (b:=Fintype.card β) (r:=Fintype.card β/8)
    (by omega) (by omega) (fun F _ => controls ι β F hb)
  refine le_trans ?_ (numeric hb hk)
  simpa only [Pass,Simultaneous.count,raw] using h

theorem degree_solution : DegreeGoal := by
  intro ι β _ _ _ _ hb hk
  apply le_trans _ (upper_solution ι β hb hk)
  refine expect_le_expect fun a _ => flag_mono ?_
  rintro ⟨F,_,D,hd,hpc⟩ hr
  exact no_pc_of_regular (r := Fintype.card β / 8) (t := Fintype.card β / 32)
    (by omega) hd (hr F) hpc

variable {m a b B : ℕ}

theorem one (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (hp : Injective p)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) :
    (𝔼 g : RG m, flag (¬ good e p g)) ≤ Real.exp (-exponent b) := by
  let f := fun u : Sample (Positions m) (Vert b) Unit =>
    flag (¬ ∀ (F : Type) [Field F], ∀ S : Finset (Positions m), S.card ≤ b / 8 →
      Regular (rm F (b/32)) (sampled (alwaysOn (Positions m)) u) S)
  unfold good Tested
  rw [expect_restrictRows (embedLabel e p) (embed_inj e p hp) f]
  simpa only [Pass,Positions,Fintype.card_fin] using upper_solution (Positions m) (Fin b)
    (by simpa) (by simpa [Positions])

/-- Exponential amplification by tests on disjoint sets of graph bits.
They may have entire vertex subcubes in common. -/
theorem packed (e : Fin a ⊕ Fin b ≃ Fin m)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*B) ≤ 2^a)
    (Bad : RG m → Prop)
    (kill : ∀ p : Positions m → Vert a, Injective p → ∀ g, good e p g → ¬Bad g) :
    (𝔼 g : RG m, flag (Bad g)) ≤ Real.exp (-exponent b) ^ (B*B) := by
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
    _ ≤ ∏ _ : Fin B × Fin B, Real.exp (-exponent b) :=
      Finset.prod_le_prod₀ (fun r _ => Finset.expect_nonneg (f := f r) fun _ _ => flag_nonnegative _)
        (fun r _ => one e (p r) (hp r) hb hk)
    _ = _ := by simp

theorem prefix_solution : PrefixGoal := by
  intro m a b B e hb hk hc T _ U
  apply BinaryRamsey.transformed_bound (fun G => ¬ Common e G) U
  rw [← expect_simple]
  exact packed e hb hk hc (fun g => ¬ Common e (simple g))
    (fun p hp g ht hnone => hnone ((common_simple e g).mpr ⟨p,hp,ht⟩))

end Ramsey.Scale
