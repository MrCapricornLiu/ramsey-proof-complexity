module
public import Ramsey.Paper.Representation
public import Ramsey.Scale.Upper
public import Ramsey.PCComplete
public import Ramsey.Completeness

/-! # One graph, all numberings, all fields and two kinds of parity DAG -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace BinaryRamsey.Paper

set_option synthInstance.maxSize 1024
open Ramsey Ramsey.Simultaneous Filter Topology
open Ramsey.Parity (rb batches rz rt robust_params robust_size full_capacity full_union)
variable {m : ℕ}

theorem scale_half (b : ℕ) (hb : 512 ≤ b) : Real.exp (-Scale.exponent b) ≤ 1/2 := by
  have hc : 16*(b+1) ≤ Scale.scale b :=
    (Scale.padding hb).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 1 ≤ Scale.exponent b := by
    unfold Scale.exponent
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hc
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith) (Real.add_one_le_exp _))

theorem common_error {m : ℕ} (hm : 2^23 ≤ m)
    (e : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (∃ u, ¬Common e (reindex u G))) ≤ (1/2:ℝ)^m := by
  obtain ⟨hb,hk,_⟩ := robust_params hm
  have hc : 3*m*(3*m*batches m) ≤ 2^(m-rb m) := by
    refine le_trans ?_ (full_capacity hm)
    gcongr
    omega
  refine (Scale.prefix_solution _ _ _ _ e hb hk hc _ reindex).trans ?_
  simp only [Fintype.card_perm, Vert, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply le_trans _ (full_union hm)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (scale_half _ hb) _)
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem between {x y : ℝ} {n : ℕ} {S : Set ℕ} (lower : ∀ t ∈ S, x ≤ (t:ℝ))
    (mem : n ∈ S) (upper : (n:ℝ) ≤ y) : interval x y S := by
  have hn : S.Nonempty := ⟨n,mem⟩
  have h : IsLeast S (sInf S) := ⟨Nat.sInf_mem hn,fun _ ht => Nat.sInf_le ht⟩
  exact ⟨_,h,lower _ h.1,le_trans (Nat.cast_le.mpr (h.2 mem)) upper⟩

theorem sizes {n : ℕ} {S : Set ℕ}
    (hn : n+1 = 3*2^(3*m*m+1)) (mem : n ∈ S)
    (low : ∀ t ∈ S, Real.exp ((m:ℝ)^2 / 2^45) ≤ (t:ℝ)) : lengthBound m S := by
  apply between low mem
  exact_mod_cast (show n ≤ 3*2^(3*m*m+1)-1 by omega)

theorem of_common (hm : 2^23 ≤ m)
    {e : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m}
    {G : SimpleGraph (Vertex m)} (hu : Unsat G) (hc : Common e G) :
    event G := by
  obtain ⟨hb,_,_,hw,hd,ht⟩ := robust_params hm
  obtain ⟨p,hp,tested⟩ := hc
  have hs (g : RG m) (he : simple g = G) : Strong (rb m) (rt m) rz g := by
    have hwit : Witnesses e g := fun F _ => ⟨p,hp,tested g he F⟩
    exact hwit.strong hb hw hd (by unfold rz; positivity) (by unfold rz; norm_num) ht
  obtain ⟨n,hn,⟨hproof⟩⟩ := hu.exists_refutation_size
  refine ⟨hu,sizes hn ⟨hproof⟩ ?_,representative G,?_⟩
  · obtain ⟨g,rfl⟩ := representative G
    rintro t ⟨π⟩
    exact robust_size hm ((hs g rfl).2 t (affineProof g π))
  intro g he
  subst G
  refine ⟨sizes hn ⟨affineProof g hproof⟩ ?_,?_⟩
  · rintro t ⟨π⟩
    exact robust_size hm ((hs g rfl).2 _ π)
  intro F _
  exact between (fun d h => Nat.cast_le.mpr (le_of_not_gt fun h' =>
    (hs g rfl).1 F d h' h)) (hu.pc_complete F g) le_rfl

end BinaryRamsey.Paper
