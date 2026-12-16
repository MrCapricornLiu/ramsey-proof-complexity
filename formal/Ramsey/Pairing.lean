module
public import Ramsey.Parity
public import Ramsey.Rank

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {R A I N B : Space σ} {f g q P : Func σ} {a b k t D : ℕ}

theorem bit_idem (g : Func σ) : g*g = g := by
  ext x
  have h : ∀ u : K, u*u = u := by decide
  exact h _

theorem plus_self (g : Func σ) : g + g = 0 := by
  ext x
  have h : ∀ u : K, u+u = 0 := by decide
  exact h _

theorem complementary (g : Func σ) : (1+g)*g = 0 := by
  rw [add_mul, one_mul, bit_idem, plus_self]

/-- Multiplication operator on Boolean functions. -/
def mulOp (q : Func σ) : Func σ →ₗ[K] Func σ := LinearMap.mul K _ q

@[simp] theorem mulOp_apply (q f : Func σ) : mulOp q f = q * f := rfl

def singleKer (I : Space σ) (P g : Func σ) : Space σ := I.comap (mulOp (P*g))

theorem single_mem : f ∈ singleKer I P g ↔ P*g*f ∈ I := Iff.rfl

def errors (I A : Space σ) (P : Func σ) : Space σ := ⨅ u : A, singleKer I P u.val

theorem errors_mem : f ∈ errors I A P ↔ ∀ g ∈ A, P*g*f ∈ I := by
  rw [errors, Submodule.mem_iInf]
  exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.property⟩

variable [Fintype σ]

omit [Fintype σ] in
theorem qr_split (R N B : Space σ) :
    qr R (N ⊓ B) = qr R N + qr (R ⊓ N) B := by
  unfold qr
  rw [inf_assoc]
  ring

/-- Two translates suffice for a single idempotent constraint. -/
theorem rank_pair (I R : Space σ) (P g q : Func σ) :
    qr R (singleKer I P g) ≤ qr R ((singleKer I P g).comap (mulOp q)) +
      qr R ((singleKer I P g).comap (mulOp (q+g))) := by
  apply le_trans _ (qr_inf_le _ _ _)
  apply qr_antitone
  intro f hf
  have h₁ : P*g*(q*f) ∈ I := hf.1
  have h₂ : P*g*((q+g)*f) ∈ I := hf.2
  have he : P*g*((q+g)*f) - P*g*(q*f) = P*g*f := by
    rw [show P*g*((q+g)*f) - P*g*(q*f) = P*(g*g)*f by ring, bit_idem]
  exact single_mem.mpr (he ▸ I.sub_mem h₂ h₁)

theorem average_pair (I R : Space σ) (P : Func σ) (u : A) :
    qr R (singleKer I P u.val) ≤
      2 * (𝔼 q : A, qr R ((singleKer I P u.val).comap (mulOp q.val))) := by
  let m := fun q : A => qr R ((singleKer I P u.val).comap (mulOp q.val))
  have h : qr R (singleKer I P u.val) ≤ (𝔼 q : A, (m q + m (q + u))) :=
    Finset.le_expect Finset.univ_nonempty (fun q _ => rank_pair I R P u.val q.val)
  have he : (𝔼 q : A, m (q + u)) = 𝔼 q : A, m q :=
    Fintype.expect_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
  rw [Finset.expect_add_distrib, he, ← two_mul] at h
  exact h

/-- Filter the domain successively by a list of constraints. Restriction to
the kernel of the first one remains valid after multiplication by q. -/
theorem rank_list (I A R : Space σ) (P : Func σ)
    (closed : ∀ u q : A, ∀ f ∈ R, P*u.val*f ∈ I → P*u.val*(q.val*f) ∈ I)
    (T : Finset A) :
    qr R (⨅ g ∈ T, singleKer I P g.val) ≤
      2 * (𝔼 q : A, qr R ((⨅ g ∈ T, singleKer I P g.val).comap (mulOp q.val))) := by
  induction T using Finset.induction_on generalizing R with
  | empty =>
    have he : (⨅ g ∈ (∅ : Finset A), singleKer I P g.val) = ⊤ := by simp
    rw [he, qr_eq_zero_of_le le_top]
    exact mul_nonneg (by norm_num) (Finset.expect_nonneg (fun _ _ => qr_nonneg _ _))
  | @insert u T _ ih =>
    let Z := singleKer I P u.val
    have h₁ := average_pair I R P u
    have h₂ := ih (R ⊓ Z) (fun g q f hf => closed g q f hf.1)
    rw [Finset.iInf_insert, qr_split]
    apply (add_le_add h₁ h₂).trans
    rw [← mul_add, ← Finset.expect_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.expect_le_expect
    intro q _
    rw [Submodule.comap_inf, qr_split]
    apply add_le_add le_rfl
    apply qr_mono
    exact fun f hf => ⟨hf.1, closed u q f hf.1 hf.2⟩

theorem rank_pairing (I A R : Space σ) (P : Func σ)
    (closed : ∀ u q : A, ∀ f ∈ R, P*u.val*f ∈ I → P*u.val*(q.val*f) ∈ I) :
    qr R (errors I A P) ≤
      2 * (𝔼 q : A, qr R ((errors I A P).comap (mulOp q.val))) := by
  simpa [errors] using rank_list I A R P closed Finset.univ

end Ramsey.Parity
