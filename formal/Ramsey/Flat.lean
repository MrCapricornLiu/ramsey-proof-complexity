module
public import Ramsey.Grading
public import Ramsey.Pairing

@[expose] public section
noncomputable section
namespace Ramsey.Parity

variable {σ : Type} {X Y L : Set (Point σ)} {u v : Func σ}

/-- Over the two-element field, affine functions preserve sums of three points. -/
private theorem affine_triple (hu : u ∈ V σ 1) (a b c : Point σ) :
    u (triple a b c) = u a + u b + u c := by
  refine Submodule.span_induction (p := fun f _ => f (triple a b c) = f a + f b + f c)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨s, hs, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with hs | hs
    · rw [Finset.card_eq_zero.mp hs]
      simp only [bitMon, Finset.prod_empty]
      decide
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      simp only [bitMon, Finset.prod_singleton, triple]
      have bits : ∀ x y z : Bool, (if xor (xor x y) z then (1 : K) else 0) =
          (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by decide
      exact bits (a i) (b i) (c i)
  · simp
  · intro f g _ _ hf hg
    simp only [Pi.add_apply, hf, hg]
    abel
  · intro k f _ hf
    simp only [Pi.smul_apply, hf, smul_add]

theorem flat_zeros (A : Set (Func σ)) (ha : ∀ u ∈ A, u ∈ V σ 1) :
    Flat {x | ∀ u ∈ A, u x = 0} := by
  intro a h₁ b h₂ c h₃ u hu
  rw [affine_triple (ha u hu), h₁ u hu, h₂ u hu, h₃ u hu, add_zero, add_zero]

theorem forms_univ : forms (Set.univ : Set (Point σ)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  exact funext fun x => hu.2 x (Set.mem_univ x)

/-- If neither equation vanishes on the whole flat, the two equations must
take complementary values at every point of the flat. -/
theorem form_trichotomy (hl : Flat L) (cover : L ⊆ X ∪ Y) (hu : u ∈ forms X)
    (hv : v ∈ forms Y) : u ∈ forms L ∨ v ∈ forms L ∨ 1 + u + v ∈ forms L := by
  have pair (a : Point σ) (ha : a ∈ L) : u a = 0 ∨ v a = 0 :=
    (cover ha).imp (hu.2 a) (hv.2 a)
  by_cases hu0 : ∀ a ∈ L, u a = 0
  · exact .inl ⟨hu.1, hu0⟩
  by_cases hv0 : ∀ b ∈ L, v b = 0
  · exact .inr (.inl ⟨hv.1, hv0⟩)
  push Not at hu0 hv0
  obtain ⟨a, ha, hua⟩ := hu0
  obtain ⟨b, hb, hvb⟩ := hv0
  have hva := (pair a ha).resolve_left hua
  have hub := (pair b hb).resolve_right hvb
  refine .inr (.inr ⟨(V σ 1).add_mem ((V σ 1).add_mem (one_V σ 1) hu.1) hv.1, ?_⟩)
  intro c hc
  -- Adding a and b toggles both values, so they cannot both be zero at c.
  have ht := pair _ (hl a ha b hb c hc)
  rw [affine_triple hu.1, affine_triple hv.1, hub, hva, add_zero, zero_add] at ht
  have one : ∀ k : K, k ≠ 0 → k = 1 := by decide
  change (1 : K) + u c + v c = 0
  rcases pair c hc with h | h
  · rw [h, add_zero] at ht ⊢
    rw [← one _ hvb]
    exact ht.resolve_left hua
  · rw [h, add_zero] at ht ⊢
    rw [← one _ hua]
    exact ht.resolve_right hvb

end Ramsey.Parity
