module
public import Ramsey.GraphModel

@[expose] public section
noncomputable section
namespace Ramsey
open scoped BigOperators

variable {ι X V : Type}

/-- A uniform array of ordered-pair bits restricts to a uniform array on any
injectively labeled set of vertices, including all its diagonal entries. -/
theorem expect_restrictGraph [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]
    (x : ι → V) (hx : Function.Injective x) (f : BitsGraph ι → ℝ) :
    (𝔼 g : BitsGraph V, f (fun i j => g (x i) (x j))) = 𝔼 b : BitsGraph ι, f b := by
  classical
  -- Separate the entries indexed by the embedded pairs from all unused entries.
  let A := Set.range (Prod.map x x)
  let labels : ι × ι ≃ A := Equiv.ofInjective _ (hx.prodMap hx)
  let relabel : (A → Bool) ≃ BitsGraph ι :=
    (Equiv.arrowCongr labels.symm (Equiv.refl Bool)).trans (Equiv.curry ι ι Bool)
  let split : BitsGraph V ≃ BitsGraph ι × (↥(Aᶜ) → Bool) :=
    ((Equiv.curry V V Bool).symm.trans
      (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => Bool))).trans
      (Equiv.prodCongr relabel (Equiv.refl _))
  trans 𝔼 p : BitsGraph ι × (↥(Aᶜ) → Bool), f p.1
  · exact Fintype.expect_equiv split _ _ fun _ => rfl
  · rw [← Finset.univ_product_univ, Finset.expect_product]
    simp

/-- Group ordered-pair bits into rows with a trivial mark. -/
private def graphRows : BitsGraph (ι × X) ≃ Sample ι X Unit where
  toFun g i x := ((), fun j y => g (i, x) (j, y))
  invFun a u v := (a u.1 u.2).2 v.1 v.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem expect_restrictRows [Fintype ι] [Fintype X] [Fintype V]
    [DecidableEq ι] [DecidableEq X] [DecidableEq V]
    (p : ι → X → V) (hp : Function.Injective (Function.uncurry p))
    (f : Sample ι X Unit → ℝ) :
    (𝔼 g : BitsGraph V, f (restrictRows p g)) = 𝔼 a : Sample ι X Unit, f a := by
  refine Eq.trans (expect_restrictGraph (Function.uncurry p) hp (fun b => f (graphRows b))) ?_
  exact Fintype.expect_equiv graphRows _ _ fun _ => rfl

end Ramsey
