import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

/-!
# Bases of vector spaces, and maximal subgroups of abelian groups

Two proofs that a basis can be found between an independent set and a spanning set: by a maximal
independent set, and by going through a well-ordering. Then the maximal subgroups of an abelian
group, which are its subgroups of prime index; a basis of `G / pG` finds one when `pG ≠ G`.
-/

namespace Arche.Lessons.GroupProofs.Order.BasesAndMaximalSubgroups

open Submodule

section Bases

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `B` is linearly independent and spans `V`. -/
def IsBasisSet (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] (B : Set V) :
    Prop := LinearIndepOn F id B ∧ span F B = ⊤

/-- Extension and thinning: a basis between any independent `I` and any spanning `S ⊇ I`. -/
def BetweenClaim (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Prop :=
  ∀ I S : Set V, I ⊆ S → LinearIndepOn F id I → span F S = ⊤ →
    ∃ B, I ⊆ B ∧ B ⊆ S ∧ IsBasisSet F B

/-- The whole statement: the main claim, its three special cases, and the unique expression of a
vector as a finite linear combination of a basis. -/
def BasisClaim (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Prop :=
  BetweenClaim F V ∧
  (∃ B : Set V, IsBasisSet F B) ∧
  (∀ I : Set V, LinearIndepOn F id I → ∃ B, I ⊆ B ∧ IsBasisSet F B) ∧
  (∀ S : Set V, span F S = ⊤ → ∃ B ⊆ S, IsBasisSet F B) ∧
  ∀ B : Set V, IsBasisSet F B → ∀ v : V,
    ∃! c : V →₀ F, (c.support : Set V) ⊆ B ∧ (c.sum fun b r => r • b) = v

/-- Independence in elementary terms: a finite combination of elements of `J` that is zero has only
zero coefficients. -/
theorem indep_iff {J : Set V} : LinearIndepOn F id J ↔
    ∀ c : V →₀ F, (c.support : Set V) ⊆ J → (c.sum fun b r => r • b) = 0 → c = 0 :=
  linearIndepOn_iff

/-- The span in elementary terms: the finite combinations. -/
theorem mem_span_iff {J : Set V} {v : V} : v ∈ span F J ↔
    ∃ c : V →₀ F, (c.support : Set V) ⊆ J ∧ (c.sum fun b r => r • b) = v := by
  have h := Finsupp.mem_span_image_iff_linearCombination F (v := (id : V → V)) (s := J) (x := v)
  rw [Set.image_id] at h
  exact h

/-- The special cases and the unique expression follow from the main claim. -/
theorem basisClaim_of_between (h : BetweenClaim F V) : BasisClaim F V := by
  refine ⟨h, ?_, fun I hI => ?_, fun S hS => ?_, fun B hB v => ?_⟩
  · obtain ⟨B, -, -, hB⟩ := h ∅ Set.univ (Set.empty_subset _) (linearIndepOn_empty F id) span_univ
    exact ⟨B, hB⟩
  · obtain ⟨B, hIB, -, hB⟩ := h I Set.univ (Set.subset_univ _) hI span_univ
    exact ⟨B, hIB, hB⟩
  · obtain ⟨B, -, hBS, hB⟩ := h ∅ S (Set.empty_subset _) (linearIndepOn_empty F id) hS
    exact ⟨B, hBS, hB⟩
  · obtain ⟨c, hc, hcv⟩ := mem_span_iff.mp (hB.2 ▸ mem_top : v ∈ span F B)
    refine ⟨c, ⟨hc, hcv⟩, fun d ⟨hd, hdv⟩ => ?_⟩
    classical
    -- two expressions differ by a linear relation
    refine sub_eq_zero.mp (indep_iff.mp hB.1 (d - c) ?_ ?_)
    · intro b hb
      rcases Finset.mem_union.mp (Finsupp.support_sub hb) with h | h
      exacts [hd h, hc h]
    · rw [Finsupp.sum_sub_index fun b r s => sub_smul r s b, hcv, hdv, sub_self]

/-- The step of proof A: a vector outside the span of `J` can be adjoined. -/
theorem indep_insert {J : Set V} (hJ : LinearIndepOn F id J) {v : V} (hv : v ∉ span F J) :
    LinearIndepOn F id (insert v J) := by
  classical
  rw [indep_iff] at hJ ⊢
  intro c hc hsum
  -- the relation is `c v • v + (the terms in J) = 0`
  have hsupp : ((c.erase v).support : Set V) ⊆ J := by
    intro b hb
    rw [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase] at hb
    exact (hc hb.2).resolve_left hb.1
  have hsplit : c v • v + ((c.erase v).sum fun b r => r • b) = 0 := by
    rw [← hsum]
    by_cases h : v ∈ c.support
    · exact Finsupp.add_sum_erase c v (fun b r => r • b) h
    · rw [Finsupp.notMem_support_iff.mp h, zero_smul, zero_add, Finsupp.erase_of_notMem_support h]
  have hc0 : c v = 0 := by
    by_contra hne
    refine hv ?_
    have hmem : ((c.erase v).sum fun b r => r • b) ∈ span F J := mem_span_iff.mpr ⟨_, hsupp, rfl⟩
    have : v = -((c v)⁻¹ • ((c.erase v).sum fun b r => r • b)) := by
      rw [eq_neg_of_add_eq_zero_right hsplit, smul_neg, neg_neg, inv_smul_smul₀ hne]
    rw [this]
    exact neg_mem (smul_mem _ _ hmem)
  rw [hc0, zero_smul, zero_add] at hsplit
  have := hJ _ hsupp hsplit
  rwa [Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hc0)] at this

/-- Atom `grp.order.basis-exists.proof-maximal-independent-set`.
Zorn's lemma for the independent sets between `I` and `S`: a relation in the union of a chain has
finitely many terms, which lie in one member. A maximal member spans, since a vector of `S` outside
its span could be adjoined. -/
theorem basis_by_zorn (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : BasisClaim F V := by
  refine basisClaim_of_between fun I S hIS hI hS => ?_
  obtain ⟨B, hIB, ⟨⟨-, hBS, hB⟩, hmax⟩⟩ := zorn_subset_nonempty
    {J : Set V | I ⊆ J ∧ J ⊆ S ∧ LinearIndepOn F id J} (by
      intro C hC hch hne
      refine ⟨⋃₀ C, ⟨?_, Set.sUnion_subset fun J hJ => (hC hJ).2.1, ?_⟩,
        fun J hJ => Set.subset_sUnion_of_mem hJ⟩
      · obtain ⟨J, hJ⟩ := hne
        exact (hC hJ).1.trans (Set.subset_sUnion_of_mem hJ)
      · rw [indep_iff]
        intro c hc hsum
        obtain ⟨J, hJ, hcJ⟩ := hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
          c.support.finite_toSet hc
        exact indep_iff.mp (hC hJ).2.2 c hcJ hsum)
    I ⟨subset_rfl, hIS, hI⟩
  refine ⟨B, hIB, hBS, hB, ?_⟩
  have hSB : S ⊆ span F B := by
    intro s hs
    by_contra hsB
    have hle : insert s B ⊆ B := hmax
      ⟨hIB.trans (Set.subset_insert _ _), Set.insert_subset hs hBS, indep_insert hB hsB⟩
      (Set.subset_insert _ _)
    exact hsB (subset_span (hle (Set.mem_insert _ _)))
  exact top_le_iff.mp (hS ▸ span_le.mpr hSB)

omit [AddCommGroup V] in
/-- A well-ordering in which every element of `I` comes before every element outside `I`: the
ordinal sum of well-orderings of `I` and of its complement. -/
theorem exists_order_with_first (I : Set V) :
    ∃ o : LinearOrder V, @WellFoundedLT V o.toLT ∧ ∀ s ∈ I, ∀ t ∉ I, o.lt s t := by
  classical
  let r : I ⊕ (Iᶜ : Set V) → I ⊕ (Iᶜ : Set V) → Prop :=
    Sum.Lex WellOrderingRel WellOrderingRel
  let e : V ≃ I ⊕ (Iᶜ : Set V) := (Equiv.Set.sumCompl I).symm
  have hwo : IsWellOrder V (e ⁻¹'o r) := (RelIso.preimage e r).toRelEmbedding.isWellOrder
  refine ⟨linearOrderOfSTO (e ⁻¹'o r), ⟨hwo.wf.apply⟩, fun s hs t ht => ?_⟩
  change r (e s) (e t)
  rw [show e s = Sum.inl ⟨s, hs⟩ from Equiv.Set.sumCompl_symm_apply_of_mem hs,
    show e t = Sum.inr ⟨t, ht⟩ from Equiv.Set.sumCompl_symm_apply_of_notMem ht]
  exact Sum.Lex.sep _ _

/-- Atom `grp.order.basis-exists.proof-well-order-and-keep-what-is-new`.
Well-order with the elements of `I` first and keep each `s ∈ S` that is not in the span of the
elements of `S` before it. The greatest vector of a relation would lie in the span of earlier ones,
and a least vector of `S` outside the span of the kept ones cannot exist. -/
theorem basis_by_well_order (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    BasisClaim F V := by
  refine basisClaim_of_between fun I S hIS hI hS => ?_
  obtain ⟨o, hwf, hfirst⟩ := exists_order_with_first I
  let _ := o
  have := hwf
  let B : Set V := {s | s ∈ S ∧ s ∉ span F {t | t ∈ S ∧ t < s}}
  refine ⟨B, fun s hs => ⟨hIS hs, fun hmem => ?_⟩, fun s hs => hs.1, ?_, ?_⟩
  · -- everything before `s ∈ I` lies in `I` and is not `s`
    obtain ⟨c, hc, hsum⟩ := mem_span_iff.mp hmem
    have hsub : (c.support : Set V) ⊆ I := fun t ht => by
      by_contra htI
      exact absurd (hc ht).2 (hfirst s hs t htI).not_gt
    have hcs : c s = 0 := Finsupp.notMem_support_iff.mp fun h => lt_irrefl _ (hc h).2
    classical
    have h0 := indep_iff.mp hI (c - Finsupp.single s 1) (by
      intro b hb
      rcases Finset.mem_union.mp (Finsupp.support_sub hb) with h | h
      · exact hsub h
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
        exact hs) (by
      rw [Finsupp.sum_sub_index fun b r s => sub_smul r s b, hsum,
        Finsupp.sum_single_index (zero_smul F s), one_smul, sub_self])
    have := DFunLike.congr_fun h0 s
    simp [hcs] at this
  · rw [indep_iff]
    intro c hc hsum
    by_contra hne
    -- the greatest vector `b` with a non-zero coefficient
    have hnon : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let b := c.support.max' hnon
    have hb : b ∈ c.support := c.support.max'_mem hnon
    have hcb : c b ≠ 0 := Finsupp.mem_support_iff.mp hb
    refine (hc hb).2 ?_
    have hsplit : c b • b + ((c.erase b).sum fun b r => r • b) = 0 :=
      (Finsupp.add_sum_erase c b (fun b r => r • b) hb).trans hsum
    have hmem : ((c.erase b).sum fun b r => r • b) ∈ span F {t | t ∈ S ∧ t < b} := by
      refine mem_span_iff.mpr ⟨_, fun t ht => ?_, rfl⟩
      rw [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase] at ht
      exact ⟨(hc ht.2).1, lt_of_le_of_ne (c.support.le_max' t ht.2) ht.1⟩
    have : b = -((c b)⁻¹ • ((c.erase b).sum fun b r => r • b)) := by
      rw [eq_neg_of_add_eq_zero_right hsplit, smul_neg, neg_neg, inv_smul_smul₀ hcb]
    rw [this]
    exact neg_mem (smul_mem _ _ (this ▸ hmem))
  · refine top_le_iff.mp (hS ▸ span_le.mpr fun s => ?_)
    -- induction along the well-ordering, that is, a least counterexample
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro hs
      by_cases hsB : s ∈ B
      · exact subset_span hsB
      · have hmem : s ∈ span F {t | t ∈ S ∧ t < s} := by
          by_contra h
          exact hsB ⟨hs, h⟩
        exact (span_le.mpr fun t ht => ih t ht.2 ht.1 : span F {t | t ∈ S ∧ t < s} ≤ span F B) hmem

end Bases

section Maximal

/-- The lemma: a non-trivial group whose only subgroups are the trivial one and itself has prime
order, and it is cyclic. -/
theorem prime_order_of_no_subgroups {Q : Type*} [AddGroup Q] [Nontrivial Q]
    (h : ∀ H : AddSubgroup Q, H = ⊥ ∨ H = ⊤) : IsAddCyclic Q ∧ (Nat.card Q).Prime := by
  obtain ⟨a, ha⟩ := exists_ne (0 : Q)
  have hgen : ∀ b : Q, b ≠ 0 → AddSubgroup.zmultiples b = ⊤ := fun b hb =>
    (h _).resolve_left fun h0 => hb (AddSubgroup.zmultiples_eq_bot.mp h0)
  have htop := hgen a ha
  have hcard : addOrderOf a = Nat.card Q := by
    rw [← Nat.card_zmultiples, htop, AddSubgroup.card_top]
  have hcyc : IsAddCyclic Q := ⟨a, fun x => (htop.symm ▸ AddSubgroup.mem_top x : x ∈ AddSubgroup.zmultiples a)⟩
  refine ⟨hcyc, hcard ▸ ?_⟩
  -- the order is finite: otherwise `2a` generates neither the trivial group nor `Q`
  have hfin : addOrderOf a ≠ 0 := by
    intro h0
    have hzero : ∀ k : ℤ, k • a = 0 → k = 0 := fun k hk => by
      have := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
      rwa [h0, Nat.cast_zero, zero_dvd_iff] at this
    have h2 : (2 : ℤ) • a ≠ 0 := fun h => absurd (hzero 2 h) (by decide)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (hgen _ h2 ▸ AddSubgroup.mem_top a : a ∈ AddSubgroup.zmultiples ((2 : ℤ) • a))
    have := hzero (k * 2 - 1) (by rw [sub_zsmul, mul_zsmul, hk, one_zsmul, add_neg_cancel])
    omega
  have hone : addOrderOf a ≠ 1 := fun h1 => ha (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  -- a proper factor `r` of the order would give the subgroup generated by `ra`
  refine Nat.prime_def.mpr ⟨by omega, fun r hr => ?_⟩
  by_cases hr0 : r • a = 0
  · exact Or.inr (Nat.dvd_antisymm hr (addOrderOf_dvd_of_nsmul_eq_zero hr0))
  · left
    have hr' : addOrderOf (r • a) = addOrderOf a := by
      rw [← Nat.card_zmultiples, hgen _ hr0, AddSubgroup.card_top, hcard]
    have hrpos : r ≠ 0 := by
      rintro rfl
      exact hfin (zero_dvd_iff.mp hr)
    rw [addOrderOf_nsmul_of_dvd hrpos hr] at hr'
    have := Nat.div_mul_cancel hr
    rw [hr'] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfin) (this.trans (mul_one _).symm)

variable {G : Type*} [AddCommGroup G]

/-- Statement 1, "only if", with `pG ⊆ M`. The subgroups of `G / M` correspond to those between `M`
and `G`. -/
theorem prime_index_of_maximal {M : AddSubgroup G} (hM : IsCoatom M) : M.index.Prime := by
  have : Nontrivial (G ⧸ M) := QuotientAddGroup.nontrivial_iff.mpr hM.1
  refine (prime_order_of_no_subgroups fun H => ?_).2
  have hle : M ≤ H.comap (QuotientAddGroup.mk' M) := by
    intro m hm
    have h0 : QuotientAddGroup.mk' M m = 0 := (QuotientAddGroup.eq_zero_iff m).mpr hm
    rw [AddSubgroup.mem_comap, h0]
    exact H.zero_mem
  have hsurj := QuotientAddGroup.mk'_surjective M
  rcases hM.le_iff.mp hle with h | h
  · right
    rw [← AddSubgroup.map_comap_eq_self_of_surjective hsurj H, h,
      AddSubgroup.map_top_of_surjective _ hsurj]
  · left
    rw [← AddSubgroup.map_comap_eq_self_of_surjective hsurj H, h, QuotientAddGroup.map_mk'_self]

/-- The order of `g + M` divides `[G : M]`. -/
theorem index_smul_mem (M : AddSubgroup G) (g : G) : M.index • g ∈ M := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

/-- Statement 1, "if": the index is multiplicative and a prime has no proper factors. -/
theorem maximal_of_prime_index {M : AddSubgroup G} (hM : M.index.Prime) : IsCoatom M := by
  refine ⟨fun h => hM.ne_one (h ▸ AddSubgroup.index_top), fun L hL => ?_⟩
  have h := AddSubgroup.relIndex_mul_index hL.le
  rcases (Nat.dvd_prime hM).mp (Dvd.intro_left _ h) with h1 | h1
  · exact AddSubgroup.index_eq_one.mp h1
  · rw [h1] at h
    have h2 : M.relIndex L = 1 := 
      Nat.eq_of_mul_eq_mul_right hM.pos (h.trans (one_mul _).symm)
    exact absurd (AddSubgroup.relIndex_eq_one.mp h2) hL.not_ge

/-- A non-zero vector `v` lies in a basis, and the coefficient on `v` is a homomorphism from the
additive group of the space onto that of the field, since it sends `c v` to `c`. -/
theorem exists_coordinate {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {v : W}
    (hv : v ≠ 0) : ∃ χ : W →+ F, Function.Surjective χ := by
  obtain ⟨B, hvB, hB, hspan⟩ := (basis_by_zorn F W).2.2.1 {v} (by
    rw [indep_iff]
    -- a relation `c v = 0` with `c ≠ 0` would give `v = 0`
    intro c hc hsum
    have hc' : c = Finsupp.single v (c v) :=
      Finsupp.support_subset_singleton.mp fun b hb => Finset.mem_singleton.mpr (hc hb)
    rw [hc', Finsupp.sum_single_index (zero_smul _ v)] at hsum
    have h0 : c v = 0 := by
      by_contra hne
      exact hv (by rw [← inv_smul_smul₀ hne v, hsum, smul_zero])
    rw [hc', h0, Finsupp.single_zero])
  let b : Module.Basis B F W := Module.Basis.mk hB (by simpa using hspan.ge)
  let v' : B := ⟨v, hvB rfl⟩
  have hbv : b v' = v := by simp [b, v']
  refine ⟨(b.coord v').toAddMonoidHom, fun c => ⟨c • v, ?_⟩⟩
  change b.coord v' (c • v) = c
  rw [map_smul, ← hbv, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- Statement 2, "if": `V = G / pG` is a vector space over the field with `p` elements; a non-zero
vector lies in a basis, its coordinate is a homomorphism onto a group of order `p`, and the kernel
in `G` has index `p`. -/
theorem exists_maximal {p : ℕ} (hp : p.Prime) (h : (nsmulAddMonoidHom p : G →+ G).range ≠ ⊤) :
    ∃ M : AddSubgroup G, IsCoatom M ∧ M.index = p := by
  have := Fact.mk hp
  let R : AddSubgroup G := (nsmulAddMonoidHom p : G →+ G).range
  let _ : Module (ZMod p) (G ⧸ R) := QuotientAddGroup.zmodModule fun g => ⟨g, rfl⟩
  have : Nontrivial (G ⧸ R) := QuotientAddGroup.nontrivial_iff.mpr h
  obtain ⟨v, hv⟩ := exists_ne (0 : G ⧸ R)
  obtain ⟨χ, hχ⟩ := exists_coordinate (F := ZMod p) hv
  let φ : G →+ ZMod p := χ.comp (QuotientAddGroup.mk' R)
  have hφ : Function.Surjective φ := hχ.comp (QuotientAddGroup.mk'_surjective R)
  have hidx : φ.ker.index = p := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hφ, AddSubgroup.card_top, Nat.card_zmod]
  exact ⟨φ.ker, maximal_of_prime_index (hidx.symm ▸ hp), hidx⟩

/-- Atom `grp.order.abelian-maximal-subgroup-criterion.proof-simple-abelian-quotient`.
A subgroup of an abelian group is maximal exactly when its index is a prime `p`, and then it
contains `pG`; there is a maximal subgroup exactly when `pG ≠ G` for a prime `p`; a divisible group
has none. `pG` is the set of the `p g`. The proof goes through the quotient `G / M`, which has no
subgroups but two, and through a basis of `G / pG`. -/
theorem maximal_subgroups (G : Type*) [AddCommGroup G] :
    (∀ M : AddSubgroup G, (IsCoatom M ↔ M.index.Prime) ∧
      (IsCoatom M → Set.range (fun g : G => M.index • g) ⊆ M)) ∧
    ((∃ M : AddSubgroup G, IsCoatom M) ↔
      ∃ p : ℕ, p.Prime ∧ Set.range (fun g : G => p • g) ≠ Set.univ) ∧
    ((∀ n : ℕ, 0 < n → Set.range (fun g : G => n • g) = Set.univ) →
      ¬ ∃ M : AddSubgroup G, IsCoatom M) := by
  have h1 : ∀ M : AddSubgroup G, Set.range (fun g : G => M.index • g) ⊆ M := by
    rintro M _ ⟨g, rfl⟩
    exact index_smul_mem M g
  have h2 : (∃ M : AddSubgroup G, IsCoatom M) ↔
      ∃ p : ℕ, p.Prime ∧ Set.range (fun g : G => p • g) ≠ Set.univ := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M.index, prime_index_of_maximal hM, fun h => hM.1 ?_⟩
      exact (AddSubgroup.eq_top_iff' M).mpr fun x => h1 M (h ▸ Set.mem_univ x)
    · rintro ⟨p, hp, h⟩
      obtain ⟨M, hM, -⟩ := exists_maximal hp fun ht => h (Set.eq_univ_of_forall fun x => by
        have hx : x ∈ (nsmulAddMonoidHom p : G →+ G).range := ht ▸ AddSubgroup.mem_top x
        exact hx)
      exact ⟨M, hM⟩
  refine ⟨fun M => ⟨⟨prime_index_of_maximal, maximal_of_prime_index⟩, fun _ => h1 M⟩, h2, ?_⟩
  intro hdiv hM
  obtain ⟨p, hp, h⟩ := h2.mp hM
  exact h (hdiv p hp.pos)

end Maximal

end Arche.Lessons.GroupProofs.Order.BasesAndMaximalSubgroups
