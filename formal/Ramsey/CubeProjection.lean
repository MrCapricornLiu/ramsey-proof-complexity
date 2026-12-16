module
public import Ramsey.CubeBasis
public import Ramsey.ExactSimulation

@[expose] public section

/-! # Two ranks of the prefix restriction -/
noncomputable section
open Finset Function Module Ramsey.Blocks
open scoped Classical
namespace Ramsey.Parity

variable {ι α β γ : Type}
variable (e : γ ⊕ β ≃ α) (p : ι → γ → Bool)

def suffixVar : (ι × β) ↪ Var ι α where
  toFun z := some (z.1,e (.inr z.2))
  inj' := by intro x y h; simpa [Prod.ext_iff] using h

theorem mon_lift (s : Finset (ι × β)) :
    pull e p (bitMon K (s.map (suffixVar e))) = arrayMon K s := by
  funext a
  simp [pull, bitMon,arrayMon, prod_map,suffixVar,extendPoint,embedLabel,uncurry]
  rfl

theorem span_lift {T : Finset (Finset (ι × β))} {j : ℕ}
    (hT : ∀ s ∈ T, s.card ≤ j) :
    arraySpan K T ≤ (V (Var ι α) j).map (pull e p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact ⟨_,bitMon_V (by simpa using hT _ s.property : (s.val.map (suffixVar e)).card ≤ j),
    mon_lift e p s.val⟩

private theorem pull_coord (u : Var ι α) :
    pull e p (coord u) = 0 ∨ pull e p (coord u) = 1 ∨
      ∃ z : ι × β, pull e p (coord u) = arrayMon K {z} := by
  rcases u with _ | ⟨i,b⟩
  · right; left; ext; simp [pull,coord,extendPoint]
  obtain ⟨c,rfl⟩ := e.surjective b
  cases c with
  | inl c =>
    cases h : p i c
    · left; ext; simp [pull,coord,extendPoint,embedLabel,h]
    · right; left; ext; simp [pull,coord,extendPoint,embedLabel,h]
  | inr c =>
    exact Or.inr (Or.inr ⟨(i,c),by
      ext; simp [pull,coord,extendPoint,embedLabel,arrayMon,bitMon,uncurry]; rfl⟩)

private theorem mon_project (T : Finset (Var ι α)) :
    pull e p (bitMon K T) = 0 ∨
      ∃ s : Finset (ι × β), s.card ≤ T.card ∧ pull e p (bitMon K T) = arrayMon K s := by
  induction T using Finset.induction_on with
  | empty =>
    exact Or.inr ⟨∅,le_rfl,by ext; simp [pull,arrayMon,bitMon]⟩
  | @insert u T hu ih =>
    have h : pull e p (bitMon K (insert u T)) =
        pull e p (coord u) * pull e p (bitMon K T) := by
      ext; simp [pull,bitMon,coord,Finset.prod_insert hu]
    rw [h,card_insert_of_notMem hu]
    rcases ih with h0 | ⟨s,hs,he⟩
    · exact Or.inl (by rw [h0,mul_zero])
    rw [he]
    rcases pull_coord e p u with h₀ | h₁ | ⟨z,hz⟩
    · exact Or.inl (by rw [h₀,zero_mul])
    · exact Or.inr ⟨s,by omega,by rw [h₁,one_mul]⟩
    · right
      refine ⟨insert z s,(card_insert_le _ _).trans (by omega),?_⟩
      rw [hz]
      funext a
      have hm := congrFun (bitMon_mul ({z} : Finset (ι × β)) s) (uncurry a)
      rw [singleton_union] at hm
      exact hm

variable [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]

omit [DecidableEq ι] [DecidableEq β] in
theorem zeroOn_qr {j : ℕ} {T : Finset (Finset (ι × β))}
    (ht : ∀ s : Finset (ι × β), s.card ≤ j → s ∈ T) :
    qr (V (Var ι α) j) (zeroOn (extendPoint e p)) ≤ T.card := by
  have hzero : zeroOn (extendPoint e p) = LinearMap.ker (pull e p) := by
    apply Submodule.ext
    intro f
    exact ⟨fun h => funext h,fun h x => congrFun (show pull e p f = 0 from h) x⟩
  rw [hzero]
  rw [qr_ker,← array_dim K T]
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  change pull e p (bitMon K s) ∈ arraySpan K T
  rcases mon_project e p s with h0 | ⟨v,hv,he⟩
  · rw [h0]
    exact Submodule.zero_mem _
  rw [he]
  exact Submodule.subset_span ⟨⟨v,ht v (hv.trans hs)⟩,rfl⟩

theorem obstruction_qr {t r j : ℕ} {T : Finset (Finset (ι × β))}
    {G : Family ι (β → Bool)} (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm K t) G S)
    (ht : ∀ s ∈ T, s.card ≤ j)
    (hl : ∀ s ∈ T, ∀ i : ι, (s.filter (fun z => z.1 = i)).card ≤ t) :
    (T.card : ℝ) ≤ qr (V (Var ι α) j) (obstruction e p G t r) := by
  let M := idealSpace (rm K t) G (r-1)
  have hh : (∀ S : Finset ι, S.card ≤ r-1 → Regular (rm K t) G S) :=
    fun S h => hg _ (h.trans (Nat.sub_le _ _))
  rw [← array_qr K hh hl]
  apply le_trans (qr_mono M (span_lift e p ht))
  change qr _ M ≤ qr _ (M.comap (pull e p))
  rw [qr_eq_finrank_map_mkQ _ M, ← Submodule.map_comp _ M.mkQ,
    ← qr_ker, LinearMap.ker_comp,Submodule.ker_mkQ]

end Ramsey.Parity
