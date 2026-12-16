module
public import Ramsey.ExactMultiplier
public import Ramsey.DepthFour

@[expose] public section
/-! # Exact simulation of binary semantic inferences on a restricted cube -/
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ τ : Type} {I A : Space σ} {w t n k s d D : ℕ}
  {P f g : Func σ} {e : τ → Point σ}

def zeroOn (e : τ → Point σ) : Space σ where
  carrier := {f | ∀ a, f (e a) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun ha hb x => by simp [ha x,hb x]
  smul_mem' := fun c _ ha x => by simp [ha x]

theorem on_ideal (e : τ → Point σ) : Multiplicative (zeroOn e) := by
  intro f hf g a
  simp [hf a]

theorem Approx.at_zero (hp : Approx A t P) {x : Point σ}
    (h : ∀ g ∈ A, g x = 0) : P x = 1 := by
  induction hp with
  | one => rfl
  | more _ hg ih => simp [ih,h _ hg]

theorem Approx.wide (hp : Approx A t P) (ha : A ≤ V σ w) : P ∈ V σ (t*w) := by
  induction hp with
  | one => exact one_V _ _
  | more _ hg ih =>
    rw [Nat.succ_mul]
    exact mul_V ih ((V σ w).add_mem (one_V _ _) (ha hg))

theorem term_agree (hp : Approx A t P) (he : f ∈ errors (zeroOn e) A P) (x : τ) :
    (f*P) (e x) = f (e x) * zeroTest A (e x) := by
  by_cases h : ∀ g ∈ A, g (e x) = 0
  · rw [zeroTest, ite_eq_left h, Pi.mul_apply, hp.at_zero h]
  unfold zeroTest
  rw [ite_eq_right h,mul_zero]
  push Not at h
  obtain ⟨g,hg,hne⟩ := h
  have hh := errors_mem.mp he _ hg x
  simp only [Pi.mul_apply] at hh ⊢
  exact (mul_eq_zero.mp hh).elim
    (fun u => mul_eq_zero.mpr (Or.inr ((mul_eq_zero.mp u).resolve_right hne)))
    (fun u => mul_eq_zero.mpr (Or.inl u))

theorem span_agree {B : Fin s → Space σ} {Q : Fin s → Func σ}
    (hb : ∀ a, B a ≤ V σ w) (hp : ∀ a, Approx (B a) t (Q a))
    (hf : f ∈ V σ (t*w)) (he : ∀ a, f ∈ errors (zeroOn e) (B a) (Q a))
    (hg : g ∈ Submodule.span K (Set.range fun a => zeroTest (B a))) :
    ∃ u ∈ V σ (2*(t*w)), ∀ x, u (e x) = f (e x) * g (e x) := by
  refine Submodule.span_induction (p := fun y _ =>
    ∃ u ∈ V σ (2*(t*w)), ∀ x, u (e x) = f (e x) * y (e x)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a,rfl⟩
    rw [two_mul]
    exact ⟨_,mul_V hf ((hp a).wide (hb a)),term_agree (hp a) (he a)⟩
  · exact ⟨0,Submodule.zero_mem _,by simp⟩
  · rintro a b _ _ ⟨u,hu,he₁⟩ ⟨v,hv,he₂⟩
    exact ⟨u+v,Submodule.add_mem _ hu hv,fun x => by simp [he₁ x,he₂ x,mul_add]⟩
  · rintro c a _ ⟨u,hu,he⟩
    exact ⟨c • u,Submodule.smul_mem _ c hu,fun x => by simp [he x,mul_left_comm]⟩

theorem in_of_agree (he : zeroOn e ≤ I) (hf : f ∈ I)
    (h : ∀ x, g (e x) = f (e x)) : g ∈ I := by
  have hg : g - f ∈ zeroOn e := fun x => by simp [h x]
  exact (Submodule.sub_mem_iff_left _ hf).mp (he hg)

theorem semantic_pair (hI : Stable I D) (he : zeroOn e ≤ I)
    {u v h : Func σ} (hu : u ∈ V σ k) (hv : v ∈ V σ k) (hh : h ∈ V σ k)
    (hi : u ∈ I) (hj : v ∈ I) (hk : 3*k ≤ D)
    (hc : ∀ x, h (e x) ≠ 0 → u (e x) ≠ 0 ∨ v (e x) ≠ 0) : h ∈ I := by
  have h₁ := hI.mul hu hh hi (by omega)
  have h₂ := hI.mul hv hh hj (by omega)
  have h₃ := hI.mul (mul_V hu hh) hv h₁ (by omega)
  apply in_of_agree he (I.add_mem (I.add_mem h₁ h₂) h₃)
  intro x
  simp only [Pi.add_apply,Pi.mul_apply]
  exact (show ∀ a b c : K, (c ≠ 0 → a ≠ 0 ∨ b ≠ 0) →
    c = a*c + b*c + a*c*b by decide) _ _ _ (hc x)

variable {Initial : Set (Point σ) → Prop}

theorem semantic_simulate (π : DepthFour Initial w s n)
    (hI : Stable I D) (hj : zeroOn e ≤ I)
    (hinit : Admissible Initial I d)
    (hw : d ≤ 2*(t*w)) (hd : 6*(t*w) ≤ D)
    (Q : Fin s → Func σ) (hp : ∀ i, Approx (π.atom i) t (Q i))
    (hf : f ∈ V σ (t*w)) (he : ∀ i, f ∈ errors (zeroOn e) (π.atom i) (Q i)) :
    f ∈ I := by
  choose u hu ha using fun i => span_agree π.bound hp hf he (π.shape i)
  have hall : ∀ i, u i ∈ I := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases π.rule i with h | ⟨j,l,hj',hl,hc⟩
      · obtain ⟨a,hb,q,hq,hq'⟩ := hinit _ h
        apply in_of_agree hj (hI.mul (hq'.deg (forms_le _)) (hu i) hq (by omega))
        intro x
        by_cases hx : π.line i (e x) = 0
        · simp [ha i x,hx]
        · have hh : q (e x) = 1 := hq'.at_zero (fun g hg => hg.2 _ hx)
          simp [hh]
      · apply semantic_pair hI hj (hu j) (hu l) (hu i) (ih j hj') (ih l hl) (by omega)
        intro x hx
        rw [ha i] at hx
        rw [ha j,ha l]
        have hx₁ := left_ne_zero_of_mul hx
        exact (hc _ (right_ne_zero_of_mul hx)).imp (mul_ne_zero hx₁) (mul_ne_zero hx₁)
  obtain ⟨i,hi⟩ := π.root
  exact in_of_agree hj (hall i) fun x => by simp [ha i x,hi]

theorem depth_four_size [Fintype σ] [DecidableEq σ] [Nonempty τ] {z : ℝ}
    (π : DepthFour Initial w s n) (hI : Stable I D) (hj : zeroOn e ≤ I)
    (hinit : Admissible Initial I d) (hw : d ≤ 2*(t*w)) (hd : 6*(t*w) ≤ D)
    (hw' : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card σ : ℝ) ≤ ↑(t*w))
    (hl : ∀ j ≤ t*w, qr (V σ j) (zeroOn e) / 2 ≤ qr (V σ j) I) :
    Real.exp (z^w*t/2) ≤ 4 * (s:ℝ) := by
  by_contra! hs
  have h1 : 1 ∉ zeroOn e := fun h => one_ne_zero (h (Classical.arbitrary τ))
  obtain ⟨P,hp,f,hf,hfi,he⟩ := exact_multiplier π.atom (on_ideal e) h1 π.bound hw' hz hz' ht hl hs
  exact hfi (semantic_simulate π hI hj hinit hw hd P hp hf he)

end Ramsey.Parity
