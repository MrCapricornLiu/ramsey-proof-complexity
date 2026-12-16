module
public import Ramsey.MainBound
public import Ramsey.Disjoint
public import Ramsey.Packing

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Function
namespace Ramsey

set_option synthInstance.maxSize 1024
variable {a b m B : ℕ}

def inspected (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (x y : Vert m) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ u v, embedLabel e p i u = x ∧ embedLabel e p j v = y

/-- Test one family of k disjoint subcubes. -/
def Tested (F : Type) [Field F] (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (g : RG m) : Prop :=
  ∀ S : Finset (Positions m), S.card ≤ b / 8 →
    Regular (rm F (b/32))
      (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g)) S

theorem tested_locally (F : Type) [Field F] (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (g h : RG m)
    (agree : ∀ x y, inspected e p x y → g x y = h x y) :
    Tested F e p g ↔ Tested F e p h := by
  let H := fun w => sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) w)
  have he : (H g).K = (H h).K := by
    funext S x
    apply propext
    refine and_congr Iff.rfl ?_
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
      forall_congr' fun _ => forall_congr' fun hij => ?_
    change (g (embedLabel e p i (x i)) (embedLabel e p j (x j)) ≠
      g (embedLabel e p j (x j)) (embedLabel e p i (x i))) ↔ _
    rw [agree _ _ ⟨i,j,hij,_,_,rfl,rfl⟩, agree _ _ ⟨j,i,hij.symm,_,_,rfl,rfl⟩]
    rfl
  change (∀ S : Finset (Positions m), S.card ≤ b / 8 →
    Regular (rm F (b/32)) (H g) S) ↔ ∀ S : Finset (Positions m), S.card ≤ b / 8 →
      Regular (rm F (b/32)) (H h) S
  simp only [Regular, Detects, he]

theorem tested_prob (F : Type) [Field F] (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (hp : Injective p)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) :
    (𝔼 g : RG m, flag (¬ Tested F e p g)) ≤ Real.exp (-(2:ℝ)^(b/8)) := by
  let f := fun u : Sample (Positions m) (Vert b) Unit =>
    flag (¬ ∀ S : Finset (Positions m), S.card ≤ b / 8 →
      Regular (rm F (b/32)) (sampled (alwaysOn (Positions m)) u) S)
  unfold Tested
  rw [expect_restrictRows (embedLabel e p) (embed_inj e p hp) f]
  have h := detect_all (rm_controls (Positions m) (Fin b) F) (b/8)
  simp only [Positions, Fintype.card_fin] at h
  exact h.trans (cubeErr_le_exp hb hk)

theorem pref_embed (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (i : Positions m) (x : Vert b) : pref e (embedLabel e p i x) = p i := by
  funext z
  simp [pref, embedLabel]

/-- Exponential amplification by tests on disjoint sets of graph bits.
They may have entire vertex subcubes in common. -/
theorem amplify (F : Type) [Field F] (e : Fin a ⊕ Fin b ≃ Fin m)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) (hc : (3*m)*((3*m)*B) ≤ 2^a)
    (Bad : RG m → Prop)
    (kill : ∀ p : Positions m → Vert a, Injective p → ∀ g, Tested F e p g → ¬Bad g) :
    (𝔼 g : RG m, flag (Bad g)) ≤ Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := by
  obtain ⟨p,hp,hcross⟩ := pack_prefix hc
  let D := fun r => inspected e (p r)
  let f := fun r (g : RG m) => flag (¬Tested F e (p r) g)
  have hd : ∀ r s x y, D r x y → D s x y → r = s := by
    rintro r s x y ⟨i,j,hij,u,v,heu,hev⟩ ⟨i',j',_,u',v',heu',hev'⟩
    apply hcross r s i j i' j' hij
    · simpa only [pref_embed] using congrArg (pref e) (heu.trans heu'.symm)
    · simpa only [pref_embed] using congrArg (pref e) (hev.trans hev'.symm)
  have hl : ∀ r g h, (∀ x y, D r x y → g x y = h x y) → f r g = f r h := by
    intro r g h hgh
    exact congrArg flag (congrArg Not (propext (tested_locally F e (p r) g h hgh)))
  have hprod : ∀ g, flag (Bad g) ≤ ∏ r, f r g := by
    intro g
    by_cases h : Bad g
    · have ht : ∀ r, ¬Tested F e (p r) g := fun r h' => kill _ (hp r) g h' h
      simp [flag, h, f, ht]
    · rw [show flag (Bad g) = 0 from ite_eq_right h]
      exact Finset.prod_nonneg fun r _ => flag_nonnegative _
  apply (Finset.expect_le_expect (s := Finset.univ) fun g _ => hprod g).trans
  rw [expect_prod_disjoint D f hd hl]
  calc
    _ ≤ ∏ _ : Fin B × Fin B, Real.exp (-(2:ℝ)^(b/8)) :=
      Finset.prod_le_prod₀ (fun r _ => Finset.expect_nonneg (f := f r) fun _ _ => flag_nonnegative _)
        (fun r _ => tested_prob F e (p r) (hp r) hb hk)
    _ = _ := by simp

end Ramsey
