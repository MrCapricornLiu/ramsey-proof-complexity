module
public import Ramsey.Common
public import Ramsey.Flat

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {R A I N B : Space σ} {f g q P : Func σ} {a b k t D : ℕ}

theorem forms_le (L : Set (Point σ)) : forms L ≤ V σ 1 := inf_le_left

theorem Approx.empty (hp : Approx (⊥ : Space σ) a P) : P = 1 := by
  induction hp with
  | one => rfl
  | more _ hg ih => simp [ih, show _ = (0 : Func σ) from hg]

/-- Peel one factor at a time, via the bounded-degree absorption property. -/
theorem peel (hI : Stable I D) (hA : A ≤ V σ 1) (hP : Approx A b P)
    (hf : f ∈ V σ a) (hd : a+b ≤ D) (hfp : f*P ∈ I)
    (hfg : ∀ g ∈ A, f*g ∈ I) : f ∈ I := by
  induction hP with
  | one => simpa using hfp
  | @more j Q l hQ hl ih =>
    have h := hI.mul (mul_V hf (hA hl)) (hQ.deg hA) (hfg l hl) (by omega)
    apply ih (by omega)
    rw [show f*Q = f*(Q*(1+l)) - f*l*Q by ring]
    exact I.sub_mem hfp h

variable {X Y L : Set (Point σ)}

/-- The two-parent semantic rule, translated to products of two forms. -/
theorem pair_vanish (hI : Stable I D) (hl : Flat L) (hc : L ⊆ X ∪ Y)
    {u v H : Func σ} (hu : u ∈ forms X) (hv : v ∈ forms Y)
    (hh : H ∈ V σ a) (hd : a+2 ≤ D) (he : ∀ g ∈ forms L, H*g ∈ I) :
    H*u*v ∈ I := by
  rcases form_trichotomy hl hc hu hv with h | h | h
  · exact hI.mul (mul_V hh hu.1) hv.1 (he u h) hd
  · rw [mul_right_comm]
    exact hI.mul (mul_V hh hv.1) hu.1 (he v h) hd
  · have hh' := hI.mul (mul_V hh h.1) hu.1 (he _ h) hd
    rwa [mul_assoc, add_mul, complementary, zero_add, mul_comm v u, ← mul_assoc] at hh'

/-- Simulation of one inference. -/
theorem binary_step (hI : Stable I D) (hl : Flat L) (hc : L ⊆ X ∪ Y)
    {P₁ P₂ : Func σ} (hP : Approx (forms L) t P)
    (hx : Approx (forms X) t P₁) (hy : Approx (forms Y) t P₂)
    (hf : f ∈ V σ k) (hd : k+2*t+2 ≤ D)
    (h₁ : f*P₁ ∈ I) (h₂ : f*P₂ ∈ I)
    (he : ∀ g ∈ forms L, f*P*g ∈ I) : f*P ∈ I := by
  have hp := hP.deg (forms_le L)
  have hh := mul_V hf hp
  apply peel hI (forms_le X) hx hh (by omega)
  · rw [mul_right_comm]
    exact hI.mul (mul_V hf (hx.deg (forms_le X))) hp h₁ (by omega)
  · intro u hu
    apply peel hI (forms_le Y) hy (mul_V hh hu.1) (by omega)
    · rw [show f * P * u * P₂ = (f * P₂) * (P * u) by ring]
      exact hI.mul (mul_V hf (hy.deg (forms_le Y))) (mul_V hp hu.1) h₂ (by omega)
    · intro v hv
      exact pair_vanish hI hl hc hu hv hh (by omega) he

variable {Initial : Set (Point σ) → Prop} {n w : ℕ}

theorem simulate (π : Refutation Initial n) (hI : Stable I D) (hinit : Admissible Initial I w)
    (hw : w ≤ t) (P : Fin n → Func σ) (hP : ∀ i, Approx (forms (π.line i)) t (P i))
    (hf : f ∈ V σ k) (hd : k+2*t+2 ≤ D)
    (he : ∀ i, f ∈ errors I (forms (π.line i)) (P i)) : f ∈ I := by
  have hall : ∀ i, f * P i ∈ I := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hform : ∀ g ∈ forms (π.line i), f * P i * g ∈ I := by
        intro g hg
        rw [show f*P i*g = P i*g*f by ring]
        exact errors_mem.mp (he i) _ hg
      rcases π.rule i with h | ⟨j,l,hj,hl,hc⟩
      · obtain ⟨a,ha,Q,hq,hQ⟩ := hinit _ h
        have hh := mul_V hf ((hP i).deg (forms_le _))
        apply peel hI (forms_le _) hQ hh (by omega) _ hform
        rw [mul_comm]
        exact hI.mul (hQ.deg (forms_le _)) hh hq (by omega)
      · exact binary_step hI (π.flat i) hc (hP i) (hP j) (hP l) hf hd
          (ih j hj) (ih l hl) hform
  obtain ⟨i,hi⟩ := π.root
  have h := hP i
  rw [hi, forms_univ] at h
  simpa [h.empty] using hall i

/-- Size lower bound for unrestricted affine DAGs, counting nodes. -/
theorem affine_size [Fintype σ] [DecidableEq σ] {z : ℝ}
    (π : Refutation Initial n) (hI : Stable I D) (h1 : 1 ∉ I)
    (hinit : Admissible Initial I w) (hw : w ≤ t) (hd : 3*t+2 ≤ D)
    (hz : 0 < z) (hz' : z ≤ 1/4) (ht : 8 * z * (Fintype.card σ : ℝ) ≤ t) :
    Real.exp (z*t/2) ≤ 2*(n:ℝ) := by
  by_contra! hs
  obtain ⟨P, hp, k, hk, f, hf, hn, he⟩ := common_multiplier
    (fun i => forms (π.line i)) hI h1 (fun _ => forms_le _) (by omega : 2*t+1 ≤ D)
    hz hz' ht hs
  exact hn (simulate π hI hinit hw P hp hf (by omega) he)

end Ramsey.Parity
