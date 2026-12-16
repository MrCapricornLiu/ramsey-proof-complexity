module
public import Ramsey.Calculus

@[expose] public section

/-! # Substitution in polynomial calculus
The image of a proof line may be zero even when the target calculus has
no initial lines of the given degree. Such lines may be dropped throughout
the derivation.
-/

noncomputable section
open MvPolynomial
namespace Ramsey

variable {σ τ : Type}

/-- Substitution by polynomials of degree at most `d` increases total degree
by at most a factor `d`. No injectivity or finiteness of the variables is needed. -/
theorem totalDegree_bind₁_le_mul {R : Type} [CommSemiring R] {d : ℕ}
    (φ : σ → MvPolynomial τ R) (hφ : ∀ z, (φ z).totalDegree ≤ d)
    (p : MvPolynomial σ R) : (bind₁ φ p).totalDegree ≤ p.totalDegree * d := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ e.support, e i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hφ i))
    _ = (e.sum fun _ n => n) * d := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (le_totalDegree he)

/-- Substitution by affine linear polynomials does not increase total degree. -/
theorem totalDegree_bind₁_le {R : Type} [CommSemiring R]
    (φ : σ → MvPolynomial τ R) (hφ : ∀ z, (φ z).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ φ p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le_mul φ hφ p

variable {F : Type} [Field F] {D : ℕ}
    {A : Set (MvPolynomial σ F)} {B : Set (MvPolynomial τ F)}

/-- Under a Boolean restriction and renaming, the image of each line
is zero or has a derivation within the original degree bound. -/
theorem pc_substitution_line (φ : σ → MvPolynomial τ F)
    (hφ : ∀ z, φ z = 0 ∨ φ z = 1 ∨ ∃ w, φ z = X w)
    (hA : ∀ p ∈ A, bind₁ φ p = 0 ∨ bind₁ φ p ∈ B)
    {p : MvPolynomial σ F} (h : PC A D p) :
    bind₁ φ p = 0 ∨ PC B D (bind₁ φ p) := by
  have hdeg : ∀ z, (φ z).totalDegree ≤ 1 := by
    intro z
    rcases hφ z with hz | hz | ⟨w, hz⟩ <;> simp [hz]
  induction h with
  | input ha hd =>
    exact (hA _ ha).imp_right fun hb =>
      PC.input hb ((totalDegree_bind₁_le φ hdeg _).trans hd)
  | boolean z hd =>
    have hm := (totalDegree_bind₁_le φ hdeg _).trans hd
    rw [map_sub, map_pow, bind₁_X_right] at hm ⊢
    rcases hφ z with hz | hz | ⟨w, hz⟩
    · left
      simp [hz]
    · left
      simp [hz]
    · rw [hz] at hm ⊢
      exact Or.inr (PC.boolean w hm)
  | linear c d _ _ ihp ihq =>
    rw [map_add, map_smul, map_smul]
    rcases ihp with hp | hp <;> rcases ihq with hq | hq
    · left
      simp [hp, hq]
    · right
      simpa [hp] using PC.linear 0 d hq hq
    · right
      simpa [hq] using PC.linear c 0 hp hp
    · exact Or.inr (PC.linear c d hp hq)
  | times z _ hd ih =>
    have hm := (totalDegree_bind₁_le φ hdeg _).trans hd
    rw [map_mul, bind₁_X_right] at hm ⊢
    rcases ih with hp | hp
    · left
      rw [hp, mul_zero]
    rcases hφ z with hz | hz | ⟨w, hz⟩
    · left
      rw [hz, zero_mul]
    · right
      rwa [hz, one_mul]
    · rw [hz] at hm ⊢
      exact Or.inr (PC.times w hp hm)

/-- Boolean restrictions and renamings taking inputs to zero or target inputs
preserve the degree bound of a polynomial-calculus refutation. -/
theorem pc_substitution (φ : σ → MvPolynomial τ F)
    (hφ : ∀ z, φ z = 0 ∨ φ z = 1 ∨ ∃ w, φ z = X w)
    (hA : ∀ p ∈ A, bind₁ φ p = 0 ∨ bind₁ φ p ∈ B)
    (h : PC A D 1) : PC B D 1 := by
  simpa using pc_substitution_line φ hφ hA h

end Ramsey
