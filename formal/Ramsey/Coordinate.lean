module
public import Ramsey.Definitions

@[expose] public section
noncomputable section
open Function
namespace Ramsey

variable {ι X F : Type} [DecidableEq ι] [Field F]
variable {U : Submodule F (X → F)} {i j : ι} {S J : Finset ι} {f : Arr ι X F}

theorem mem_low : f ∈ low U i ↔ ∀ a, (fun v => f (update a i v)) ∈ U := Iff.rfl

theorem mem_box : f ∈ boxSpace U S ↔ ∀ i ∉ S, f ∈ low U i := by
  simp only [boxSpace, Submodule.mem_iInf]

omit [DecidableEq ι] in
theorem mem_vanish {P : (ι → X) → Prop} :
    f ∈ vanish F P ↔ ∀ a, P a → f a = 0 := Iff.rfl

theorem low_le_lows (U : Submodule F (X → F)) (hi : i ∈ S) : low U i ≤ lows U S :=
  le_iSup₂_of_le i hi le_rfl

theorem lows_insert :
    lows U (insert i S) = low U i ⊔ lows U S := by
  exact Finset.iSup_insert i S (low U)

omit [DecidableEq ι] in
theorem vanish_mono (F : Type) [Field F] {P Q : (ι → X) → Prop} (h : ∀ a, P a → Q a) :
    vanish F Q ≤ vanish F P :=
  fun _ hf a ha => hf a (h a ha)

/-- Act on one block by an arbitrary linear operator on its alphabet. -/
def along (i : ι) (A : (X → F) →ₗ[F] (X → F)) : Arr ι X F →ₗ[F] Arr ι X F where
  toFun f a := A (fun v => f (update a i v)) (a i)
  map_add' f g := by
    funext a
    exact congrFun (map_add A (fun v => f (update a i v))
      (fun v => g (update a i v))) (a i)
  map_smul' c f := by
    funext a
    exact congrFun (map_smul A c (fun v => f (update a i v))) (a i)

theorem along_apply (A : (X → F) →ₗ[F] (X → F)) (a : ι → X) :
    along i A f a = A (fun v => f (update a i v)) (a i) := rfl

theorem along_slice (A : (X → F) →ₗ[F] (X → F)) (a : ι → X) :
    (fun v => along i A f (update a i v)) = A (fun v => f (update a i v)) := by
  funext v
  simp [along_apply]

theorem along_vanish {P : (ι → X) → Prop}
    (A : (X → F) →ₗ[F] (X → F))
    (hp : ∀ a, P a → ∀ v, P (update a i v)) (hf : f ∈ vanish F P) :
    along i A f ∈ vanish F P := by
  intro a ha
  have h : (fun v => f (update a i v)) = 0 := funext (fun v => hf _ (hp a ha v))
  rw [along_apply, h, map_zero]
  rfl

theorem Family.free (G : Family ι X) (hi : i ∉ S) (a : ι → X) (ha : G.K S a) (v : X) :
    G.K S (update a i v) := by
  apply G.locality _ ha
  intro j hj
  exact (update_of_ne (show j ≠ i from by rintro rfl; exact hi hj) v a).symm

theorem along_low [Fintype X] (A : (X → F) →ₗ[F] (X → F))
    (hij : i ≠ j) (hf : f ∈ low U j) :
    along i A f ∈ low U j := by
  classical
  intro a
  have he : (fun v => along i A f (update a j v)) =
      ∑ x : X, (A (Pi.single x 1) (a i)) • (fun v => f (update (update a i x) j v)) := by
    funext v
    rw [along_apply, update_of_ne hij, Finset.sum_apply]
    let g : X → F := fun x => f (update (update a j v) i x)
    change A g (a i) = _
    conv => lhs; rw [← Finset.univ_sum_single g, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro x _
    have e : (Pi.single x (g x) : X → F) = g x • Pi.single x 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul]
    simp [g, update_comm hij, mul_comm]
  rw [he]
  exact U.sum_mem fun x _ => U.smul_mem _ (hf (update a i x))

theorem along_lows [Fintype X] (A : (X → F) →ₗ[F] (X → F)) (hi : i ∉ J)
    (hf : f ∈ lows U J) : along i A f ∈ lows U J := by
  suffices lows U J ≤ (lows U J).comap (along i A) from this hf
  exact iSup₂_le fun j hj _ hx => low_le_lows U hj
    (along_low A (fun e => hi (e.symm ▸ hj)) hx)

def codeProj (U : Submodule F (X → F)) : (X → F) →ₗ[F] (X → F) :=
  U.subtype.comp (Classical.choose (U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)))

theorem codeProj_fixed {u : X → F} (hu : u ∈ U) : codeProj U u = u := by
  have h := Classical.choose_spec (U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective))
  exact congrArg U.subtype (LinearMap.congr_fun h (⟨u, hu⟩ : U))

theorem project_low (U : Submodule F (X → F)) (i : ι) (f : Arr ι X F) :
    along i (codeProj U) f ∈ low U i := by
  intro a
  rw [along_slice]
  exact Subtype.property _

theorem project_fixed (hf : f ∈ low U i) : along i (codeProj U) f = f := by
  funext a
  simp only [along_apply, codeProj_fixed (hf a), update_eq_self]

theorem project_preserves [Fintype X] (i : ι) (hf : f ∈ low U j) :
    along i (codeProj U) f ∈ low U j := by
  by_cases h : i = j
  · subst j
    exact project_low _ _ _
  · exact along_low _ h hf

end Ramsey
