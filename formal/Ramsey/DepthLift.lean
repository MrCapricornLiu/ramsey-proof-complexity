module
public import Ramsey.CubeProjection
public import Ramsey.CountBlocks
public import Ramsey.Amplification

@[expose] public section
/-! # Partial clique descent gives the rank required by semantic depth four -/
noncomputable section
open scoped Classical BigOperators
open Function
namespace Ramsey.Parity

set_option synthInstance.maxSize 1024

theorem half_rank {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq β] {j r : ℕ}
    (e : γ ⊕ β ≃ α) (p : ι → γ → Bool)
    (hb : 512 ≤ Fintype.card β) (hk : Fintype.card ι ≤ Fintype.card β^2)
    (hj : 2^64*j ≤ Fintype.card ι * Fintype.card β)
    {G : Family ι (β → Bool)}
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm K (Fintype.card β/32)) G S) :
    qr (V (Var ι α) j) (zeroOn (extendPoint e p)) / 2 ≤
      qr (V (Var ι α) j) (obstruction e p G (Fintype.card β/32) r) := by
  have h₀ := zeroOn_qr e p (T:=smallSupports ι β j)
    (j:=j) (fun s h => by simp [smallSupports,h])
  have h₁ := obstruction_qr e p (j:=j) (T:=goodSupports ι β j) hg
    (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have h₂ : ((smallSupports ι β j).card : ℝ) ≤ 2 * (goodSupports ι β j).card := by
    exact_mod_cast good_at_least_half ι β hb hk hj
  linarith

variable {m a b n s t w : ℕ} {z : ℝ}

def WideBounds (m b : ℕ) (g : RG m) : Prop :=
  ∀ w t : ℕ, ∀ z : ℝ, 1 ≤ w → 2*m+1 ≤ 2*(t*w) → 6*(t*w) < threshold b →
    2^64*(t*w) ≤ 3*m*b → 0 < z → z ≤ 1/4 →
    8*z*(3*(m:ℝ)^2 + 1) ≤ ↑(t*w) →
    ∀ s n, DepthFour (leaf (Positions m) g) w s n → Real.exp (z^w*t/2) ≤ 4*(s:ℝ)

theorem wide_of_test (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (hp : Injective p) (g : RG m) (hb : 512 ≤ b) (hk : 3*m ≤ b^2)
    (hg : Tested K e p g) : WideBounds m b g := by
  intro w t z hw hw' hd hj hz hz' ht s n π
  have hr : 3 ≤ b/8 := by omega
  have stab := obstruction_stable e p hr hd hg
  have had := obstruction_admissible e p hp g hr (b/32)
  rw [Fintype.card_fin] at had
  apply depth_four_size (e:=extendPoint e p) π stab _ had hw' le_rfl hw hz hz'
  · simpa [Var,Positions,Fintype.card_option,sq,mul_assoc] using ht
  · intro j h
    have aux := half_rank (j:=j) (r:=b/8) (G:=sampled (alwaysOn (Positions m))
      (restrictRows (embedLabel e p) g)) e p (by simpa using hb)
      (by simpa [Positions] using hk)
      (by simpa [Positions] using ((Nat.mul_le_mul_left (2^64) h).trans hj))
    rw [Fintype.card_fin] at aux
    exact aux hg
  · intro f hf
    have h : pull e p f = 0 := funext hf
    rw [obstruction, Submodule.mem_comap, h]
    exact Submodule.zero_mem _

end Ramsey.Parity
