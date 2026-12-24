import Arche.Lessons.IntegerMatrices.Components
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.SetTheory.Cardinal.ENat

/-! The number of ends of a group (`grp.geometric.ends-values`). -/

namespace Arche.Lessons.IntegerMatrices.Ends

open Components Pointwise
open scoped Classical

variable (G : Type*) [Group G]

/-- The almost invariant sets `A`: for each `g` the sets `A` and `A g` differ in finitely many
elements. A set is given by its indicator function with values in `𝔽₂`, so that addition is the
symmetric difference. -/
def almostInvariant : Submodule (ZMod 2) (G → ZMod 2) where
  carrier := {f | ∀ g, {x | f x ≠ f (x * g⁻¹)}.Finite}
  zero_mem' := fun g => by simp
  add_mem' {a b} ha hb := fun g => ((ha g).union (hb g)).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (by simp only [Pi.add_apply]; rw [h.1, h.2])
  smul_mem' c a ha := fun g => (ha g).subset fun x hx h => hx (by
    simp only [Pi.smul_apply]; rw [h])

/-- The finite sets. -/
def finiteSets : Submodule (ZMod 2) (G → ZMod 2) where
  carrier := {f | {x | f x ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (Set.Finite.union ha hb).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (by simp only [Pi.add_apply]; rw [h.1, h.2, add_zero])
  smul_mem' c a ha := Set.Finite.subset ha fun x hx h => hx (by
    simp only [Pi.smul_apply]; rw [h, smul_zero])

/-- Almost invariant sets modulo finite sets. -/
abbrev EndSpace := almostInvariant G ⧸ (finiteSets G).submoduleOf (almostInvariant G)

/-- The number of ends `e(G)`, one of `0, 1, 2, …, ∞`. -/
noncomputable def ends : ℕ∞ := Cardinal.toENat (Module.rank (ZMod 2) (EndSpace G))

variable {G}

/-- The Cayley graph: `g` and `g s` are joined for `g ∈ G` and `s ∈ S`. -/
def cayley (S : Finset G) : SimpleGraph G := SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = x * s

/-- `c(K)`: the number of infinite components of the Cayley graph without `K`. -/
noncomputable def c (S K : Finset G) : ℕ∞ :=
  {C : (cayley S).ComponentCompl (K : Set G) | (C : Set G).Infinite}.encard

/-! ### The Cayley graph -/

section Cayley
variable {S : Finset G}

lemma adj_iff {x y : G} : (cayley S).Adj x y ↔
    x ≠ y ∧ ((∃ s ∈ S, y = x * s) ∨ ∃ s ∈ S, x = y * s) := SimpleGraph.fromRel_adj _ _ _

/-- `G` acts on the Cayley graph by multiplication from the left. -/
lemma adj_left (g : G) {x y : G} (h : (cayley S).Adj x y) : (cayley S).Adj (g * x) (g * y) := by
  rw [adj_iff] at h ⊢
  refine ⟨fun e => h.1 (mul_left_cancel e), h.2.imp ?_ ?_⟩ <;>
    (rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, (mul_assoc _ _ _).symm⟩)

lemma locally_finite (v : G) : {w | (cayley S).Adj v w}.Finite := by
  refine ((S.image (v * ·)).finite_toSet.union (S.image (v * ·⁻¹)).finite_toSet).subset ?_
  intro w hw
  rcases (adj_iff.mp hw).2 with ⟨s, hs, rfl⟩ | ⟨s, hs, h⟩
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, by rw [h]; simp⟩))

lemma connected (hS : Subgroup.closure (S : Set G) = ⊤) : (cayley S).Preconnected := by
  have key : ∀ g x : G, (cayley S).Reachable x (x * g) := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      intro x
      by_cases h : x = x * s
      · rw [← h]
      · exact (adj_iff.mpr ⟨h, Or.inl ⟨s, hs, rfl⟩⟩).reachable
    | one => intro x; rw [mul_one]
    | mul a b _ _ iha ihb => intro x; rw [← mul_assoc]; exact (iha x).trans (ihb _)
    | inv a _ iha => intro x; simpa using (iha (x * a⁻¹)).symm
  intro x y
  simpa using key (x⁻¹ * y) x

lemma c_eq (K : Finset G) : c S K = (Inf (cayley S) (K : Set G)).encard := by
  rw [c, ← SimpleGraph.ComponentCompl.supp_injective.encard_image]
  congr 1
  ext C
  constructor
  · rintro ⟨C, hC, rfl⟩; exact ⟨isComp_supp C, hC⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨C, rfl⟩ := isComp_iff.mp h1
    exact ⟨C, h2, rfl⟩

end Cayley

/-! ### Almost invariant sets -/

/-- The indicator function of a set. -/
noncomputable def ind (A : Set G) : G → ZMod 2 := fun x => if x ∈ A then 1 else 0

omit [Group G] in
lemma ind_ne {A : Set G} {x y : G} (h : ind A x ≠ ind A y) : (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all [ind]

/-- It is enough to consider generators and their inverses. -/
lemma invariant_of_generators {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {f : G → ZMod 2} (h : ∀ s ∈ S, {x | f x ≠ f (x * s)}.Finite) : f ∈ almostInvariant G := by
  have key : ∀ g : G, {x | f x ≠ f (x * g)}.Finite := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact h s hs
    | one => simp
    | mul a b _ _ iha ihb =>
      refine (iha.union (ihb.preimage (mul_left_injective a).injOn)).subset fun x hx => ?_
      by_contra hc
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hx (by rw [hc.1, hc.2, mul_assoc])
    | inv a _ iha =>
      refine (iha.preimage (mul_left_injective a⁻¹).injOn).subset fun x hx => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, inv_mul_cancel_right] at hx ⊢
      exact hx.symm
  exact fun g => key g⁻¹

/-- **Step 1**, first half: a component of the graph without a finite set `K` is almost
invariant, because all edges that leave it end in `K`. -/
lemma comp_invariant {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {K C : Set G}
    (hK : K.Finite) (hC : IsComp (cayley S) K C) : ind C ∈ almostInvariant G := by
  refine invariant_of_generators hS fun s hs => ?_
  refine (hK.union (hK.preimage (mul_left_injective s).injOn)).subset fun x hx => ?_
  have hne : x ≠ x * s := fun e => hx (by rw [← e])
  have ha : (cayley S).Adj x (x * s) := adj_iff.mpr ⟨hne, Or.inl ⟨s, hs, rfl⟩⟩
  rcases ind_ne hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (hC.edge x h1 _ ha h2)
  · exact Or.inl (hC.edge _ h2 _ ha.symm h1)

/-- The class of an almost invariant set modulo finite sets. -/
def cls (f : almostInvariant G) : EndSpace G := Submodule.Quotient.mk f

lemma cls_zero {f : almostInvariant G} : cls f = 0 ↔ {x | f.1 x ≠ 0}.Finite :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

/-- The class of an infinite component. -/
noncomputable def compClass {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {K : Set G}
    (hK : K.Finite) (C : Inf (cayley S) K) : EndSpace G :=
  cls ⟨ind C.1, comp_invariant hS hK C.2.1⟩

/-- **Step 1**, second half: the infinite components are independent modulo finite sets. -/
lemma independent {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {K : Set G}
    (hK : K.Finite) : LinearIndependent (ZMod 2) (compClass hS hK) := by
  rw [linearIndependent_iff']
  intro s a hsum D hD
  by_contra ha
  have h0 : cls (∑ C ∈ s, a C • (⟨ind C.1, comp_invariant hS hK C.2.1⟩ : almostInvariant G)) = 0 := by
    rw [← hsum]
    exact map_sum ((finiteSets G).submoduleOf (almostInvariant G)).mkQ _ _
  -- the sum is not zero on the infinite set `D`
  refine D.2.2 ((cls_zero.mp h0).subset fun x hx => ?_)
  simp only [Set.mem_ofPred_eq, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply]
  rw [Finset.sum_eq_single D]
  · simpa [ind, hx] using ha
  · intro C _ hCD
    have : x ∉ C.1 := fun h => hCD (Subtype.ext (C.2.1.eq D.2.1 ⟨x, h, hx⟩))
    simp [ind, this]
  · exact fun h => absurd hD h

/-- **Step 1.** `c(K) ≤ e(G)`. -/
lemma le_ends {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {K : Set G}
    (hK : K.Finite) : (Inf (cayley S) K).encard ≤ ends G := by
  rw [← Set.toENat_cardinalMk]
  exact Cardinal.toENat.monotone' (independent hS hK).cardinal_le_rank

/-- **Step 2.** If `m ≤ e(G)`, there is a finite set `K ≠ ∅` with `m ≤ c(K)`. -/
lemma exists_comps {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {m : ℕ}
    (hm : (m : ℕ∞) ≤ ends G) :
    ∃ K : Set G, K.Finite ∧ K.Nonempty ∧ (m : ℕ∞) ≤ (Inf (cayley S) K).encard := by
  -- independent almost invariant sets
  rw [ends, Cardinal.natCast_le_toENat, le_rank_iff_exists_linearIndependent_finset] at hm
  obtain ⟨t, rfl, ht⟩ := hm
  choose f hf using fun q : EndSpace G => Submodule.Quotient.mk_surjective _ q
  -- the ends of all edges that lead from one of the sets to its complement
  let B : Set G := ⋃ q ∈ t, ⋃ s ∈ S, {x | (f q).1 x ≠ (f q).1 (x * s)}
  let K : Set G := {1} ∪ (B ∪ ⋃ s ∈ S, (· * s) '' B)
  have hB : B.Finite := t.finite_toSet.biUnion fun q _ => S.finite_toSet.biUnion fun s _ => by
    simpa using (f q).2 s⁻¹
  have hK : K.Finite := (Set.finite_singleton _).union
    (hB.union (S.finite_toSet.biUnion fun s _ => hB.image _))
  have hne : K.Nonempty := ⟨1, Or.inl rfl⟩
  have hX := connected hS
  -- each component is contained in the set or disjoint from it
  have const : ∀ q ∈ t, ∀ C, IsComp (cayley S) K C → ∀ x ∈ C, ∀ y ∈ C, (f q).1 x = (f q).1 y := by
    intro q hq C hC x hx y hy
    refine hC.conn {y | (f q).1 x = (f q).1 y} ⟨x, hx, rfl⟩ ?_ hy
    intro u hu v hv huv hxu
    refine Eq.trans hxu ?_
    by_contra h
    rcases (adj_iff.mp huv).2 with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hC.disj u hu (Or.inr (Or.inl
        (Set.mem_biUnion hq (Set.mem_biUnion (Finset.mem_coe.mpr hs) h))))
    · exact hC.disj v hv (Or.inr (Or.inl
        (Set.mem_biUnion hq (Set.mem_biUnion (Finset.mem_coe.mpr hs) (Ne.symm h)))))
  have hfin := finite_comps hX locally_finite hK hne
  have : Finite (Inf (cayley S) K) := (hfin.subset fun C (hC : C ∈ Inf (cayley S) K) => hC.1).to_subtype
  let _ := Fintype.ofFinite (Inf (cayley S) K)
  refine ⟨K, hK, hne, ?_⟩
  -- so each set is a sum of infinite components, up to a finite set
  have span : ∀ q ∈ t, q ∈ Submodule.span (ZMod 2) (Set.range (compClass hS hK)) := by
    intro q hq
    choose p hp using fun C : Inf (cayley S) K => C.2.1.nonempty
    have : q = ∑ C, (f q).1 (p C) • compClass hS hK C := by
      rw [← hf q, ← sub_eq_zero]
      have h0 : cls (f q - ∑ C : Inf (cayley S) K, (f q).1 (p C) •
          (⟨ind C.1, comp_invariant hS hK C.2.1⟩ : almostInvariant G)) = 0 := by
        rw [cls_zero]
        have hF : {C | IsComp (cayley S) K C ∧ C.Finite}.Finite := hfin.subset fun C hC => hC.1
        refine (hK.union (hF.sUnion fun C hC => hC.2)).subset fun x hx => ?_
        by_contra hxn
        rw [Set.mem_union, not_or] at hxn
        obtain ⟨C, hC, hxC⟩ := cover (X := cayley S) hxn.1
        have hCi : C.Infinite := fun h => hxn.2 ⟨C, ⟨hC, h⟩, hxC⟩
        refine hx ?_
        rw [Submodule.coe_sub, Pi.sub_apply, sub_eq_zero]
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single ⟨C, hC, hCi⟩]
        · simp only [ind, hxC, ite_true, smul_eq_mul, mul_one]
          exact const q hq C hC _ hxC _ (hp ⟨C, hC, hCi⟩)
        · intro D _ hD
          have : x ∉ D.1 := fun h => hD (Subtype.ext (D.2.1.eq hC ⟨x, h, hxC⟩))
          simp [ind, this]
        · simp
      refine Eq.trans ?_ h0
      rw [hf q]
      change _ = ((finiteSets G).submoduleOf (almostInvariant G)).mkQ _
      rw [map_sub, map_sum]
      congr 1
      exact (hf q).symm
    rw [this]
    exact Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  have hle := linearIndependent_le_span_aux' _ ht (Set.range (compClass hS hK)) (by
    rintro _ ⟨q, rfl⟩; exact span q.1 q.2)
  have h1 : t.card ≤ Fintype.card (Inf (cayley S) K) := by
    refine le_trans ?_ (Fintype.card_range_le (compClass hS hK))
    simpa using hle
  calc (t.card : ℕ∞) ≤ (Fintype.card (Inf (cayley S) K) : ℕ∞) := by exact_mod_cast h1
    _ = (Inf (cayley S) K).encard := (Set.encard_eq_coe_toFinset_card _).trans (by simp) |>.symm

/-- **Step 2.** Part (a): `e(G)` is the supremum of the numbers `c(K)`. -/
theorem ends_eq_iSup {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    ends G = ⨆ K : Finset G, c S K := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.mp fun m hm => ?_) (iSup_le fun K => ?_)
  · obtain ⟨K, hK, -, h⟩ := exists_comps hS hm
    refine h.trans (le_trans ?_ (le_iSup _ hK.toFinset))
    rw [c_eq, hK.coe_toFinset]
  · rw [c_eq]; exact le_ends hS K.finite_toSet

/-- **Step 3**, also Step 1 of `grp.geometric.two-ends.proof`. If `e(G) = k` is finite and not `0`,
there is a finite connected set `K ≠ ∅` such that the graph without `K` has exactly `k` components,
all infinite. -/
lemma good_set {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {k : ℕ}
    (hk : ends G = k) :
    ∃ K : Set G, K.Finite ∧ K.Nonempty ∧ Conn (cayley S) K ∧
      (∀ C, IsComp (cayley S) K C → C.Infinite) ∧ (Inf (cayley S) K).encard = k := by
  obtain ⟨K₀, h1, h2, h3⟩ := exists_comps hS hk.ge
  obtain ⟨K, hK, hne, hc, hi, hle⟩ := fill (connected hS) locally_finite h1 h2
  exact ⟨K, hK, hne, hc, hi, le_antisymm (hk ▸ le_ends hS hK) (h3.trans hle)⟩

/-! ### Translation -/

lemma infinite_smul (g : G) {C : Set G} (h : C.Infinite) : (g • C).Infinite :=
  h.image (mul_right_injective g).injOn

lemma conn_smul {S : Finset G} (g : G) {C : Set G} (h : Conn (cayley S) C) :
    Conn (cayley S) (g • C) := by
  rintro P ⟨x, ⟨x, hx, rfl⟩, hxP⟩ hP _ ⟨y, hy, rfl⟩
  exact h {z | g * z ∈ P} ⟨x, hx, hxP⟩ (fun a ha b hb hab haP =>
    hP _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ (adj_left g hab) haP) hy

/-- The components of the graph without `gK` are the sets `gC`. -/
lemma comp_smul {S : Finset G} (g : G) {K C : Set G} (h : IsComp (cayley S) K C) :
    IsComp (cayley S) (g • K) (g • C) where
  nonempty := h.nonempty.smul_set
  conn := conn_smul g h.conn
  disj := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact h.disj x hx (mul_left_cancel e ▸ hy)
  edge := by
    rintro _ ⟨x, hx, rfl⟩ y hxy hy
    refine ⟨g⁻¹ * y, h.edge x hx _ (by simpa using adj_left g⁻¹ hxy) fun hc => hy ?_,
      mul_inv_cancel_left g y⟩
    exact ⟨_, hc, mul_inv_cancel_left g y⟩

lemma inf_smul {S : Finset G} (g : G) (K : Set G) :
    (Inf (cayley S) (g • K)).encard = (Inf (cayley S) K).encard := by
  have : Inf (cayley S) (g • K) = (g • ·) '' Inf (cayley S) K := by
    ext C
    constructor
    · intro hC
      refine ⟨g⁻¹ • C, ⟨by simpa using comp_smul g⁻¹ hC.1, ?_⟩, smul_inv_smul g C⟩
      exact infinite_smul _ hC.2
    · rintro ⟨C, hC, rfl⟩
      exact ⟨comp_smul g hC.1, infinite_smul _ hC.2⟩
  rw [this, (MulAction.injective g).encard_image]

/-- A finite set can be moved away from itself by an element of any given infinite set. -/
lemma move {K H : Set G} (hK : K.Finite) (hH : H.Infinite) :
    ∃ h ∈ H, ∀ x ∈ K, h * x ∉ K := by
  obtain ⟨h, hh, hn⟩ := hH.exists_notMem_finite (hK.mul hK.inv)
  refine ⟨h, hh, fun x hx hc => hn ⟨h * x, hc, x⁻¹, Set.inv_mem_inv.mpr hx, ?_⟩⟩
  simp

/-- **Step 4.** `e(G)` is not a natural number `k ≥ 3`. -/
lemma not_three {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {k : ℕ} (hk3 : 3 ≤ k) :
    ends G ≠ k := by
  intro hk
  obtain ⟨K, hK, hne, hc, hi, hcard⟩ := good_set hS hk
  have hX := connected hS
  have hG : (Set.univ : Set G).Infinite := by
    have h0 : (Inf (cayley S) K).Nonempty := by
      rw [← Set.encard_pos, hcard]; exact_mod_cast (by omega : 0 < k)
    obtain ⟨C, hC⟩ := h0
    exact hC.2.mono (Set.subset_univ _)
  obtain ⟨g, -, hg⟩ := move hK hG
  have hg1 : ∀ x ∈ g • K, x ∉ K := by rintro _ ⟨x, hx, rfl⟩; exact hg x hx
  -- `gK` lies in `C₁`, and `K` lies in `D₁`
  obtain ⟨C₁, hC₁, hgC⟩ := inside (conn_smul g hc) hne.smul_set hg1
  obtain ⟨D₁, hD₁, hKD⟩ := inside hc hne fun x hx h => hg1 x h hx
  have hD₁i : D₁.Infinite := by
    have := hi _ (by simpa using comp_smul g⁻¹ hD₁)
    simpa using infinite_smul g this
  set P := Inf (cayley S) K \ {C₁}
  set Q := Inf (cayley S) (g • K) \ {D₁}
  have hP : P ⊆ Inf (cayley S) (K ∪ g • K) := by
    rintro C ⟨hC, hne⟩
    refine ⟨⟨hC.1.nonempty, hC.1.conn, ?_, fun x hx y h h' => Or.inl (hC.1.edge x hx y h h')⟩, hC.2⟩
    rintro x hx (h | h)
    · exact hC.1.disj x hx h
    · exact hne (hC.1.eq hC₁ ⟨x, hx, hgC h⟩)
  have hQ : Q ⊆ Inf (cayley S) (K ∪ g • K) := by
    rintro D ⟨hD, hne⟩
    refine ⟨⟨hD.1.nonempty, hD.1.conn, ?_, fun x hx y h h' => Or.inr (hD.1.edge x hx y h h')⟩, hD.2⟩
    rintro x hx (h | h)
    · exact hne (hD.1.eq hD₁ ⟨x, hx, hKD h⟩)
    · exact hD.1.disj x hx h
  -- `C ≠ D`: some edge leads from `C` to `K`, but all edges that leave `D` end in `gK`
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro C hC hD
    obtain ⟨x, hx, y, hy, hxy⟩ := hC.1.1.neighbour hX hne
    exact hg1 y (hD.1.1.edge x hx y hxy fun h => hC.1.1.disj y h hy) hy
  have hPc : P.encard + 1 = k := by
    rw [Set.encard_sdiff_singleton_add_one (show C₁ ∈ Inf (cayley S) K from ⟨hC₁, hi _ hC₁⟩), hcard]
  have hQc : Q.encard + 1 = k := by
    rw [Set.encard_sdiff_singleton_add_one (show D₁ ∈ Inf (cayley S) (g • K) from ⟨hD₁, hD₁i⟩),
      inf_smul, hcard]
  have hle : P.encard + Q.encard ≤ k := by
    rw [← Set.encard_union_eq hPQ, ← hk]
    exact (Set.encard_le_encard (Set.union_subset hP hQ)).trans
      (le_ends hS (hK.union hK.smul_set))
  have hPt : P.encard ≠ ⊤ := fun h => by rw [h] at hPc; exact absurd hPc (by simp)
  have hQt : Q.encard ≠ ⊤ := fun h => by rw [h] at hQc; exact absurd hQc (by simp)
  lift P.encard to ℕ using hPt with p
  lift Q.encard to ℕ using hQt with q
  norm_cast at hPc hQc hle
  omega

/-- `e(G) = 0` holds exactly for finite groups. -/
theorem ends_zero_iff : ends G = 0 ↔ Finite G := by
  rw [ends, Cardinal.toENat_eq_zero, rank_zero_iff]
  constructor
  · intro h
    have h1 : ind (Set.univ : Set G) ∈ almostInvariant G := fun g => by simp [ind]
    have := cls_zero.mp (Subsingleton.elim (cls ⟨_, h1⟩) 0)
    rw [← Set.finite_univ_iff]
    simpa [ind] using this
  · intro h
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ a : EndSpace G, a = 0 := fun a => by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact cls_zero.mpr (Set.toFinite _)
    rw [h0 a, h0 b]

/-- **`grp.geometric.ends-values.proof`.** Let `S` be a finite generating set of `G`. (a) The number of
ends is the supremum of the numbers `c(K)` of infinite components of the Cayley graph without `K`, for
all finite sets `K`. (b) It is `0`, `1`, `2` or `∞`. -/
theorem endsValues (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    (ends G = ⨆ K : Finset G, c S K) ∧
    (ends G = 0 ∨ ends G = 1 ∨ ends G = 2 ∨ ends G = ⊤) := by
  refine ⟨ends_eq_iSup hS, ?_⟩
  by_cases ht : ends G = ⊤
  · exact Or.inr (Or.inr (Or.inr ht))
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ht
  have h3 : ¬ 3 ≤ k := fun h => not_three hS h hk.symm
  rw [← hk]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

end Arche.Lessons.IntegerMatrices.Ends
