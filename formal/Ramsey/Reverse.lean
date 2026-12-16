module
public import Ramsey.Bridge

@[expose] public section

/-! # From affine proofs to resolution over parities

Every Boolean flat is the falsifying set of a linear clause. A pair of flats
covering a third flat gives a parity pivot, so each semantic node needs at
most two weakenings and one resolution. The construction keeps sharing by
allocating three consecutive entries to each semantic node.
-/

noncomputable section
open Ramsey
open scoped Classical
namespace BinaryRamsey

variable {m n : ℕ}

private def vector (a : Assignment m) : Variable m → Parity.K := fun z => bit (a z)

/-- Translate a flat by one of its points. Over the two-element field the
triple-sum condition supplies closure under addition. -/
private def directions {L : Set (Assignment m)} (hl : Parity.Flat L)
    (p : Assignment m) (hp : p ∈ L) : Submodule Parity.K (Variable m → Parity.K) where
  carrier := {x | ∃ a ∈ L, x = vector a - vector p}
  zero_mem' := ⟨p,hp,(sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨_,hl a ha p hp b hb,?_⟩
    funext z
    have h : ∀ x y w : Bool,
        bit x - bit y + (bit w - bit y) = bit (xor (xor x y) w) - bit y := by decide
    exact h (a z) (p z) (b z)
  smul_mem' := by
    rintro k _ ⟨a,ha,rfl⟩
    rcases (by decide : ∀ x : Parity.K, x = 0 ∨ x = 1) k with rfl | rfl
    · exact ⟨p,hp,by rw [zero_smul,sub_self]⟩
    · exact ⟨a,ha,one_smul _ _⟩

/-- Record exactly those basis vectors on which the functional is one. -/
private theorem dual_as_sum (f : Module.Dual Parity.K (Variable m → Parity.K)) :
    ∃ S : Finset (Variable m), ∀ a : Assignment m, (∑ z ∈ S, bit (a z)) = f (vector a) := by
  refine ⟨Finset.univ.filter (fun z => f (Pi.single z 1) = 1), fun a => ?_⟩
  rw [Finset.sum_filter]
  calc
    _ = ∑ z, bit (a z) * f (Pi.single z 1) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        exact (by decide : ∀ x y : Parity.K, (if y = 1 then x else 0) = x * y) _ _
    _ = f (∑ z, bit (a z) • Pi.single z 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = f (vector a) := by
        congr 1
        funext z
        simp [Finset.sum_apply, Pi.single_apply, vector]

/-- An assignment outside a flat satisfies some parity equation which
fails at every point of the flat. This includes the empty flat. -/
theorem separate_flat {L : Set (Assignment m)} (hl : Parity.Flat L)
    {a : Assignment m} (ha : a ∉ L) :
    ∃ e : Equation m, Holds a e ∧ ∀ b ∈ L, ¬Holds b e := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact ⟨(∅,false),by simp [Holds,bit],by simp⟩
  let W := directions hl p hp
  have h : vector a - vector p ∉ W := by
    rintro ⟨b,hb,he⟩
    have hab : a = b := funext fun z => (bit_inj _ _).mp (congrFun (sub_left_inj.mp he) z)
    exact ha (hab ▸ hb)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
  push Not at h
  obtain ⟨f,hf,hne⟩ := h
  obtain ⟨S,hS⟩ := dual_as_sum f
  obtain ⟨v,hv⟩ := (by decide : ∀ x : Parity.K, ∃ v, bit v = x) (f (vector a))
  refine ⟨(S,v),(hS a).trans hv.symm,fun b hb hbe => ?_⟩
  have hw : vector b - vector p ∈ W := ⟨b,hb,rfl⟩
  have he := (Submodule.mem_dualAnnihilator f).mp hf _ hw
  have hfba : f (vector b) = f (vector a) := (hS b).symm.trans (hbe.trans hv)
  rw [map_sub,hfba] at he
  exact hne ((map_sub f _ _).trans he)

/-- Triple-sum closure suffices for an exact linear-clause representation.
Use the empty disjunction when the flat is the entire Boolean cube. -/
theorem flat_clause {L : Set (Assignment m)} (hl : Parity.Flat L) :
    ∃ C : Clause m, falseSet C = L ∧ (L = Set.univ → C = ∅) := by
  by_cases hu : L = Set.univ
  · exact ⟨∅,by simp [hu,falseSet,Sat],fun _ => rfl⟩
  let C : Clause m := Finset.univ.filter fun e => ∀ a ∈ L, ¬Holds a e
  refine ⟨C,?_,fun h => (hu h).elim⟩
  ext a
  constructor
  · intro ha
    by_contra hn
    obtain ⟨e,he,hf⟩ := separate_flat hl hn
    exact ha ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,he⟩
  · rintro ha ⟨e,he,h⟩
    exact (Finset.mem_filter.mp he).2 _ ha h

private theorem distinguishing_form {L X : Set (Assignment m)} (hx : Parity.Flat X)
    (hn : ¬L ⊆ X) :
    ∃ e : Equation m, truth e ∈ Parity.forms X ∧ truth e ∉ Parity.forms L := by
  obtain ⟨a,ha,hax⟩ := Set.not_subset.mp hn
  obtain ⟨e,he,hX⟩ := separate_flat hx hax
  refine ⟨e,⟨?_,fun b hb => (truth_zero b e).mpr (hX b hb)⟩,
    fun h => (truth_zero a e).mp (h.2 a ha) he⟩
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => Parity.coord_V _)
    (Submodule.smul_mem _ _ (Parity.one_V _ 1))

/-- For a cover which needs both premises, a single parity test on the
conclusion chooses a premise containing the tested assignment. -/
theorem flat_cover_pivot {L X Y : Set (Assignment m)} (hl : Parity.Flat L)
    (hx : Parity.Flat X) (hy : Parity.Flat Y) (cover : L ⊆ X ∪ Y)
    (hnx : ¬L ⊆ X) (hny : ¬L ⊆ Y) :
    ∃ e : Equation m, (∀ a ∈ L, ¬Holds a e → a ∈ X) ∧ (∀ a ∈ L, Holds a e → a ∈ Y) := by
  obtain ⟨e,he,hen⟩ := distinguishing_form hx hnx
  obtain ⟨d,hd,hdn⟩ := distinguishing_form hy hny
  have hsum := ((Parity.form_trichotomy hl cover he hd).resolve_left hen).resolve_left hdn
  refine ⟨e,fun a ha h => ?_,fun a ha h => ?_⟩
  · apply (cover ha).resolve_right
    intro hay
    have ht : (1 : Parity.K) + truth e a + truth d a = 0 := hsum.2 _ ha
    rw [(truth_zero a e).mpr h,hd.2 _ hay,add_zero,add_zero] at ht
    exact one_ne_zero ht
  · exact (cover ha).resolve_left fun hax => (truth_zero a e).mp (he.2 a hax) h

private theorem input_of_leaf (g : RG m) {L : Set (Assignment m)}
    (h : Parity.leaf (Positions m) g L) :
    ∃ I, IsInput (simple g) I ∧ L ⊆ falseSet I := by
  obtain ⟨i,j,hij,x,y,h⟩ := h
  have hsub : L ⊆ falseSet (clause (simple g) i j x y) := by
    intro a ha
    apply (sat_clause g a i j x y).mpr
    have h' := h a ha
    rw [booleanEval_ramseyInput] at h'
    split at h'
    · assumption
    · exact (zero_ne_one h').elim
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨_,⟨i,j,hlt,x,y,rfl⟩,hsub⟩
  · refine ⟨_,⟨j,i,hgt,y,x,rfl⟩,fun a ha => (sat_clause g a j i y x).mpr ?_⟩
    have h' := (sat_clause g a i j x y).mp (hsub ha)
    exact ⟨h'.2.1,h'.1,h'.2.2.imp Eq.symm (by simp [edge, Bool.xor_comm])⟩

/-- The first two entries of a block are inputs or consequences of earlier
semantic nodes. The last entry follows by weakening or resolution. -/
private def Source (g : RG m) (π : Parity.Refutation (Parity.leaf (Positions m) g) n)
    (i : Fin n) (U : Clause m) : Prop :=
  IsInput (simple g) U ∨ ∃ j < i, falseSet U ⊆ π.line j

private theorem simulation_block (g : RG m)
    (π : Parity.Refutation (Parity.leaf (Positions m) g) n)
    (i : Fin n) (C : Clause m) (hc : falseSet C = π.line i) :
    ∃ U V, Source g π i U ∧ Source g π i V ∧
      (falseSet C ⊆ falseSet U ∨ ∃ f, U = insert (f,false) C ∧ V = insert (f,true) C) := by
  rcases π.rule i with h | ⟨j,k,hj,hk,hcov⟩
  · obtain ⟨I,hI,hsub⟩ := input_of_leaf g h
    exact ⟨I,I,.inl hI,.inl hI,.inl (hc ▸ hsub)⟩
  by_cases hx : π.line i ⊆ π.line j
  · have s : Source g π i C := .inr ⟨j,hj,hc ▸ hx⟩
    exact ⟨C,C,s,s,.inl Set.Subset.rfl⟩
  by_cases hy : π.line i ⊆ π.line k
  · have s : Source g π i C := .inr ⟨k,hk,hc ▸ hy⟩
    exact ⟨C,C,s,s,.inl Set.Subset.rfl⟩
  obtain ⟨⟨f,b⟩,h₀,h₁⟩ := flat_cover_pivot (π.flat i) (π.flat j) (π.flat k) hcov hx hy
  have u : Source g π i (insert (f,b) C) := by
    refine .inr ⟨j,hj,fun a ha => ?_⟩
    have h := not_or.mp ((not_congr (sat_insert a _ C)).mp ha)
    exact h₀ a (hc ▸ (show a ∈ falseSet C from h.2)) h.1
  have v : Source g π i (insert (f,!b) C) := by
    refine .inr ⟨k,hk,fun a ha => ?_⟩
    have h := not_or.mp ((not_congr (sat_insert a _ C)).mp ha)
    apply h₁ a (hc ▸ (show a ∈ falseSet C from h.2))
    exact (by decide : ∀ (x : Parity.K) (t : Bool), x ≠ bit (!t) → x = bit t) _ _ h.1
  cases b
  · exact ⟨_,_,u,v,.inr ⟨f,rfl,rfl⟩⟩
  · exact ⟨_,_,v,u,.inr ⟨f,rfl,rfl⟩⟩

private theorem weakening {A B : Clause m} (h : falseSet B ⊆ falseSet A) :
    ∀ a, Sat a A → Sat a B := by
  intro a ha
  by_contra hb
  exact h hb ha

/-- Reverse the semantic simulation with a factor of three in size.
Shorter blocks are padded by repeating inputs or weakenings. Node i is
available to all later blocks at the third entry of its own block. -/
theorem reverse_simulation_lines (g : RG m)
    (π : Parity.Refutation (Parity.leaf (Positions m) g) n) :
    ∃ R : Refutation (simple g) (3 * n), ∀ i : Fin n,
      falseSet (R.line ⟨3 * i.val + 2,by omega⟩) = π.line i := by
  choose C hc hroot using fun i => flat_clause (π.flat i)
  choose U V hu hv hstep using fun i => simulation_block g π i (C i) (hc i)
  let e : Fin n × Fin 3 ≃ Fin (3 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3))
  let idx (i : Fin n) (r : Fin 3) := e (i,r)
  let line (t : Fin (3 * n)) : Clause m :=
    let i := (e.symm t).1
    ![U i,V i,C i] (e.symm t).2
  have first (i : Fin n) : line (idx i 0) = U i := by simp [line,idx]
  have second (i : Fin n) : line (idx i 1) = V i := by simp [line,idx]
  have third (i : Fin n) : line (idx i 2) = C i := by simp [line,idx]
  have prev {j i : Fin n} (hj : j < i) (r : Fin 3) : idx j 2 < idx i r := by
    change 2 + 3 * j.val < r.val + 3 * i.val
    omega
  have within (i : Fin n) (r : Fin 3) (hr : r < 2) : idx i r < idx i 2 := by
    change r.val + 3 * i.val < 2 + 3 * i.val
    omega
  refine ⟨⟨line,?_,?_⟩,?_⟩
  · intro t
    obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective t
    have source (s : Fin 3) (D : Clause m) (hs : Source g π i D) (he : line (idx i s) = D) :
        IsInput (simple g) (line (idx i s)) ∨
          ∃ j < idx i s, ∀ a, Sat a (line j) → Sat a (line (idx i s)) := by
      rw [he]
      rcases hs with h | ⟨j,hj,h⟩
      · exact .inl h
      · refine .inr ⟨idx j 2,prev hj s,weakening ?_⟩
        rw [third,hc]
        exact h
    fin_cases r
    · exact (source 0 _ (hu i) (first i)).imp_right Or.inl
    · exact (source 1 _ (hv i) (second i)).imp_right Or.inl
    · rcases hstep i with hw | ⟨f,hf₀,hf₁⟩
      · refine .inr (.inl ⟨idx i 0,within i 0 (by decide),weakening ?_⟩)
        change falseSet (line (idx i 2)) ⊆ falseSet (line (idx i 0))
        rw [first,third]
        exact hw
      · exact .inr (.inr ⟨idx i 0,idx i 1,within i 0 (by decide),within i 1 (by decide),
          C i,C i,f,(first i).trans hf₀,(second i).trans hf₁,
          (third i).trans (Finset.union_self (C i)).symm⟩)
  · obtain ⟨i,hi⟩ := π.root
    exact ⟨idx i 2,(third i).trans (hroot i hi)⟩
  · intro i
    have hi : (⟨3 * i.val + 2,by omega⟩ : Fin (3 * n)) = idx i 2 :=
      Fin.ext (Nat.add_comm _ 2)
    change falseSet (line _) = π.line i
    rw [hi,third,hc]

/-- The original two syntactic rules simulate an affine DAG with three
syntactic entries per semantic node. -/
theorem reverse_simulation (g : RG m)
    (π : Parity.Refutation (Parity.leaf (Positions m) g) n) :
    Nonempty (Refutation (simple g) (3 * n)) := by
  obtain ⟨R,_⟩ := reverse_simulation_lines g π
  exact ⟨R⟩

end BinaryRamsey
