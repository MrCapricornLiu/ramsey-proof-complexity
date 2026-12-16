module
public import Ramsey.Sampling

@[expose] public section

/-! # Exposing one color of a sampled graph

After fixing a vertex in the exposed color, the remaining clique condition
is the old condition restricted to the neighborhood of that vertex.
-/

noncomputable section
namespace Ramsey
open Function Finset
open scoped BigOperators

variable {ι X Y : Type}

/-- Compare each outgoing bit from vertex `(i, v)` with the corresponding incoming bit. -/
def nbr (a : Sample ι X Y) (i : ι) (v : X) (w : Mask ι X Bool) : Mask ι X Bool :=
  fun j u => xor (w j u) ((a j u).2 i v)

section
variable [DecidableEq ι] (P : ι → Y → Prop) (a : Sample ι X Y) (A : X → Row ι X Y)

/-- Replacing the rows of color `i` leaves all clique tests outside `i` unchanged. -/
theorem sampled_update_notMem {i : ι} {T : Finset ι} (hi : i ∉ T) :
    (sampled P (update a i A)).K T = (sampled P a).K T := by
  have h (j : ι) (hj : j ∈ T) : update a i A j = a j :=
    update_of_ne (show j ≠ i by rintro rfl; exact hi hj) _ _
  funext x
  simp +contextual [sampled, h]

private theorem sampled_erase {i : ι} {S : Finset ι} (hi : i ∈ S) (x : ι → X) :
    (sampled P a).K S x ↔ P i (a i (x i)).1 ∧ (sampled P a).K (S.erase i) x ∧
      ∀ j ∈ S.erase i, (a i (x i)).2 j (x j) ≠ (a j (x j)).2 i (x i) := by
  constructor
  · intro h
    refine ⟨h.1 i hi, (sampled P a).shrink (erase_subset i S) h, ?_⟩
    intro j hj
    obtain ⟨hji, hjs⟩ := mem_erase.mp hj
    exact h.2 i hi j hjs hji.symm
  · rintro ⟨hp, hrest, he⟩
    constructor
    · intro j hj
      by_cases hji : j = i
      · subst j; exact hp
      · exact hrest.1 j (mem_erase.mpr ⟨hji, hj⟩)
    · intro j hj k hk hjk
      by_cases hji : j = i
      · subst j; exact he k (mem_erase.mpr ⟨hjk.symm, hk⟩)
      by_cases hki : k = i
      · subst k; exact (he j (mem_erase.mpr ⟨hji, hj⟩)).symm
      exact hrest.2 j (mem_erase.mpr ⟨hji, hj⟩) k (mem_erase.mpr ⟨hki, hk⟩) hjk

/-- A clique containing `(i, v)` requires its mark to pass and the other
vertices to form a clique inside its neighborhood. -/
theorem sampled_update_mem {i : ι} {S : Finset ι} (hi : i ∈ S) (v : X) (x : ι → X) :
    (sampled P (update a i A)).K S (update x i v) ↔
      P i (A v).1 ∧ (thin (sampled P a) (S.erase i) half (nbr a i v (A v).2)).K (S.erase i) x := by
  have h (j : ι) (hj : j ∈ S.erase i) : update x i v j = x j :=
    update_of_ne (mem_erase.mp hj).1 _ _
  have hrest : (sampled P a).K (S.erase i) (update x i v) ↔ (sampled P a).K (S.erase i) x :=
    ⟨(sampled P a).locality h, (sampled P a).locality (fun j hj => (h j hj).symm)⟩
  have half_xor (b c : Bool) : half (xor b c) ↔ b ≠ c := by
    cases b <;> cases c <;> simp [half]
  rw [sampled_erase P _ hi, sampled_update_notMem P a A (notMem_erase i S), hrest]
  simp +contextual [thin, nbr, half_xor, update_of_ne]

end

/-- XOR with the fixed incoming bits preserves the uniform distribution on masks. -/
theorem expect_nbr [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    (a : Sample ι X Y) (i : ι) (v : X) (f : Mask ι X Bool → ℝ) :
    (𝔼 w, f (nbr a i v w)) = 𝔼 w, f w := by
  have h : Involutive (nbr a i v) := by
    intro w
    funext j u
    simp [nbr]
  exact Fintype.expect_bijective _ h.bijective _ _ (fun _ => rfl)

end Ramsey
