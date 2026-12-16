module
public import Ramsey.Sampling

@[expose] public section
noncomputable section
namespace Ramsey
open scoped BigOperators

variable {ι X Y Z : Type}

private theorem family_eq {G H : Family ι X} (h : ∀ S x, G.K S x ↔ H.K S x) : G = H := by
  cases G
  cases H
  congr 1
  exact funext fun S => funext fun x => propext (h S x)

/-- Pack each extra mark into its row without changing any edge bit. -/
private def packSample : Sample ι X Y × Mask ι X Z ≃ Sample ι X (Y × Z) where
  toFun p i x := (((p.1 i x).1, p.2 i x), (p.1 i x).2)
  invFun b := (fun i x => ((b i x).1.1, (b i x).2), fun i x => (b i x).1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section
variable [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]

/-- An independent thinning mask may be sampled together with the original marks. -/
theorem sample_thin [Fintype Y] [Fintype Z] (P : ι → Y → Prop) (T : Finset ι)
    (D : Z → Prop) (f : Family ι X → ℝ) :
    (𝔼 a : Sample ι X Y, 𝔼 w : Mask ι X Z, f (thin (sampled P a) T D w)) =
      𝔼 b : Sample ι X (Y × Z), f (sampled (mark P T D) b) := by
  rw [← Finset.expect_product', Finset.univ_product_univ]
  apply Fintype.expect_equiv packSample
  intro p
  apply congrArg f
  apply family_eq
  intro S x
  constructor
  · rintro ⟨⟨hP, hE⟩, hD⟩
    exact ⟨fun i hi => ⟨hP i hi, hD i hi⟩, hE⟩
  · rintro ⟨hPD, hE⟩
    exact ⟨⟨fun i hi => (hPD i hi).1, hE⟩, fun i hi => (hPD i hi).2⟩

/-- For disjoint sets of colors, the two masks can be replaced by a single uniform mask. -/
theorem merge_thin (G : Family ι X) (T : Finset ι) (i : ι) (hi : i ∉ T)
    (f : Family ι X → ℝ) :
    (𝔼 w : Mask ι X Bool, 𝔼 u : Mask ι X Bool, f (thin (thin G {i} half w) T half u)) =
      𝔼 v : Mask ι X Bool, f (thin G (insert i T) half v) := by
  -- Swap row i of the two masks, so that the second mask carries all tested bits.
  let swap (p : Mask ι X Bool × Mask ι X Bool) : Mask ι X Bool × Mask ι X Bool :=
    (fun j => if j = i then p.2 j else p.1 j, fun j => if j = i then p.1 j else p.2 j)
  have inv : Function.Involutive swap := by
    intro p
    ext j x <;> by_cases hji : j = i <;> simp [swap, hji]
  rw [← Finset.expect_product', Finset.univ_product_univ]
  refine Eq.trans (Fintype.expect_equiv (Function.Involutive.toPerm swap inv) _
    (fun p => f (thin G (insert i T) half p.2)) ?_) ?_
  · intro p
    apply congrArg f
    apply family_eq
    intro S x
    change (thin (thin G {i} half p.1) T half p.2).K S x ↔
      (thin G (insert i T) half (swap p).2).K S x
    constructor
    · rintro ⟨⟨hG, hw⟩, hu⟩
      refine ⟨hG, fun j hj hjT => ?_⟩
      by_cases hji : j = i
      · simpa [swap, hji] using hw j hj (Finset.mem_singleton.mpr hji)
      · simpa [swap, hji] using hu j hj ((Finset.mem_insert.mp hjT).resolve_left hji)
    · rintro ⟨hG, hv⟩
      refine ⟨⟨hG, fun j hj hji => ?_⟩, fun j hj hjT => ?_⟩
      · obtain rfl := Finset.mem_singleton.mp hji
        simpa [swap] using hv j hj (Finset.mem_insert_self _ _)
      · have hji : j ≠ i := fun h => hi (h ▸ hjT)
        simpa [swap, hji] using hv j hj (Finset.mem_insert_of_mem hjT)
  · rw [← Finset.univ_product_univ, Finset.expect_product]
    simp

end

/-- The retention probabilities multiply exactly on the colors in T. -/
theorem rate_mark [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
    (P : ι → Y → Prop) (T : Finset ι) (D : Z → Prop) (i : ι) :
    rate (mark P T D i) = rate (P i) * (if i ∈ T then rate D else 1) := by
  unfold rate
  rw [← Finset.univ_product_univ, Finset.expect_product]
  by_cases hi : i ∈ T
  · have mul_flag (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
      by_cases hp : p <;> by_cases hq : q <;> simp [flag, hp, hq]
    rw [ite_eq_left hi, Fintype.expect_mul_expect]
    simp only [mark, hi, true_implies, mul_flag]
  · simp [mark, hi]

theorem rate_half : rate half = 1 / 2 := by
  rw [rate, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [flag, half]

theorem rate_core : rate core = 1 / 4 := by
  rw [rate, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  norm_num [flag, core]

end Ramsey
