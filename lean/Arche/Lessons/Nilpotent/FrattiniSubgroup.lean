import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Frattini
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! The Frattini subgroup of an arbitrary group: it is characteristic, it is the set of
non-generators, it has no proper supplement under finiteness conditions, and it behaves well under
quotients. Mathlib's `frattini G` is the intersection of the maximal subgroups (`IsCoatom`) of `G`;
it is `⊤` if there are none. -/

set_option autoImplicit false

namespace Arche.Lessons.Nilpotent.FrattiniSubgroup

open Subgroup

variable {G : Type*} [Group G]

theorem mem_frattini {x : G} : x ∈ frattini G ↔ ∀ M : Subgroup G, IsCoatom M → x ∈ M := by
  simp [frattini, Order.radical, mem_iInf]

/-! ### Automorphisms -/

/-- An automorphism carries maximal subgroups to maximal subgroups. -/
theorem isCoatom_map (α : G ≃* G) {M : Subgroup G} (hM : IsCoatom M) :
    IsCoatom (M.map α.toMonoidHom) := by
  have back : (M.map α.toMonoidHom).map α.symm.toMonoidHom = M := by
    ext x; simp [mem_map]
  refine ⟨fun h => hM.1 ?_, fun L hL => ?_⟩
  · rw [← back, h, map_top_of_surjective _ α.symm.surjective]
  · -- apply `α⁻¹` to `α(M) < L`
    have forth : (L.map α.symm.toMonoidHom).map α.toMonoidHom = L := by
      ext x; simp [mem_map]
    have lt : M < L.map α.symm.toMonoidHom := by
      refine lt_of_le_of_ne (back ▸ map_mono hL.le) fun e => hL.ne ?_
      rw [e, forth]
    rw [← forth, hM.2 _ lt, map_top_of_surjective _ α.surjective]

/-- grp.nilpotent.frattini-subgroup-definition.proof-automorphisms-permute-maximal-subgroups.
`M ↦ α(M)` is a bijection of the set of maximal subgroups, `α(Φ(G)) = Φ(G)` for every automorphism
`α`, and so `Φ(G)` is characteristic and normal. -/
theorem automorphismsPermuteMaximalSubgroups (G : Type*) [Group G] :
    (∀ α : G ≃* G,
      Set.BijOn (fun M : Subgroup G => M.map α.toMonoidHom) {M | IsCoatom M} {M | IsCoatom M} ∧
      (frattini G).map α.toMonoidHom = frattini G) ∧
    (frattini G).Characteristic ∧ (frattini G).Normal := by
  have bij (α : G ≃* G) :
      Set.BijOn (fun M : Subgroup G => M.map α.toMonoidHom) {M | IsCoatom M} {M | IsCoatom M} := by
    refine ⟨fun M hM => isCoatom_map α hM, (map_injective α.injective).injOn, fun M hM => ?_⟩
    refine ⟨M.map α.symm.toMonoidHom, isCoatom_map α.symm hM, ?_⟩
    ext x; simp [mem_map]
  have fixed (α : G ≃* G) : (frattini G).map α.toMonoidHom = frattini G := by
    -- the image of the intersection is the intersection of the images, the same family reordered
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine mem_frattini.2 fun M hM => ?_
      obtain ⟨M', hM', rfl⟩ := (bij α).surjOn hM
      exact mem_map_of_mem _ (mem_frattini.1 hy M' hM')
    · intro hx
      refine ⟨α.symm x, mem_frattini.2 fun M hM => ?_, α.apply_symm_apply x⟩
      obtain ⟨y, hy, e⟩ := mem_frattini.1 hx _ (isCoatom_map α hM)
      rw [← e]
      simpa using hy
  have char : (frattini G).Characteristic := characteristic_iff_map_eq.2 fixed
  exact ⟨fun α => ⟨bij α, fixed α⟩, char, normal_of_characteristic _⟩

/-! ### Non-generators -/

/-- `x` can be removed from every generating set. -/
def NonGenerator (x : G) : Prop := ∀ X : Set G, closure (X ∪ {x}) = ⊤ → closure X = ⊤

/-- grp.nilpotent.frattini-subgroup.proof-maximal-subgroup-avoiding-x.
In every group `Φ(G)` is the set of non-generators. -/
theorem maximalSubgroupAvoidingX (G : Type*) [Group G] :
    (frattini G : Set G) = {x | NonGenerator x} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · -- if `x` is needed by `X`, some maximal subgroup avoids `x`
    by_contra h
    obtain ⟨X, gen, proper⟩ : ∃ X : Set G, closure (X ∪ {x}) = ⊤ ∧ closure X ≠ ⊤ := by
      by_contra H
      push Not at H
      exact h H
    have absorbs {K : Subgroup G} (hK : closure X ≤ K) (hxK : x ∈ K) : K = ⊤ := by
      refine top_unique (gen ▸ (closure_le K).2 ?_)
      rintro y (hy | rfl)
      · exact hK (subset_closure hy)
      · exact hxK
    have hxH : x ∉ closure X := fun hxH => proper (absorbs le_rfl hxH)
    -- Zorn's lemma for the subgroups that contain `⟨X⟩` and avoid `x`
    obtain ⟨M, hHM, hM⟩ := zorn_le_nonempty₀ {K : Subgroup G | closure X ≤ K ∧ x ∉ K}
      (fun c hc chain K₀ hK₀ => by
        have mem {y : G} : y ∈ sSup c ↔ ∃ K ∈ c, y ∈ K :=
          mem_sSup_of_directedOn ⟨K₀, hK₀⟩ chain.directedOn
        refine ⟨sSup c, ⟨(hc hK₀).1.trans (le_sSup hK₀), fun h => ?_⟩, fun K hK => le_sSup hK⟩
        obtain ⟨K, hK, hxK⟩ := mem.1 h
        exact (hc hK).2 hxK)
      (closure X) ⟨le_rfl, hxH⟩
    have coatom : IsCoatom M := by
      refine ⟨fun h => hM.prop.2 (h ▸ mem_top x), fun L hL => ?_⟩
      have hxL : x ∈ L := by
        by_contra hxL
        exact hL.not_ge (hM.le_of_ge ⟨hHM.trans hL.le, hxL⟩ hL.le)
      exact absorbs (hHM.trans hL.le) hxL
    exact hM.prop.2 (mem_frattini.1 hx M coatom)
  · -- if `x ∉ Φ(G)`, then `x` cannot be removed from `M ∪ {x}`
    by_contra h
    have : ∃ M : Subgroup G, IsCoatom M ∧ x ∉ M := by
      by_contra H
      push Not at H
      exact h (mem_frattini.2 H)
    obtain ⟨M, hM, hxM⟩ := this
    have lt : M < closure ((M : Set G) ∪ {x}) := by
      refine lt_of_le_of_ne (fun y hy => subset_closure (Or.inl hy)) fun e => hxM ?_
      rw [e]
      exact subset_closure (Or.inr rfl)
    have := hx M (hM.2 _ lt)
    rw [closure_eq] at this
    exact hM.1 this

/-! ### Supplements -/

/-- `G = NH`: every element of `G` is a product `nh`. -/
def Supplements (N H : Subgroup G) : Prop := ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g

/-- Every proper subgroup lies in a maximal subgroup. -/
def ProperInMaximal (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M

theorem properInMaximal_of_isCoatomic [IsCoatomic (Subgroup G)] : ProperInMaximal G :=
  fun H hH => (eq_top_or_exists_le_coatom H).resolve_left hH

/-- In a finitely generated group every proper subgroup lies in a maximal subgroup. -/
theorem properInMaximal_of_fg [IsMulFG G] : ProperInMaximal G := by
  intro H hH
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  obtain ⟨M, hHM, hM⟩ := zorn_le_nonempty₀ {K : Subgroup G | K ≠ ⊤}
    (fun c hc chain K₀ hK₀ => by
      refine ⟨sSup c, fun h => ?_, fun K hK => le_sSup hK⟩
      have sub : (S : Set G) ⊆ ⋃ K ∈ c, (K : Set G) := fun y _ => by
        have hy : y ∈ sSup c := h ▸ mem_top y
        obtain ⟨K, hK, hyK⟩ := (mem_sSup_of_directedOn ⟨K₀, hK₀⟩ chain.directedOn).1 hy
        exact Set.mem_biUnion hK hyK
      obtain ⟨K, hK, hSK⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion ⟨K₀, hK₀⟩
        (f := fun K : Subgroup G => (K : Set G)) chain.directedOn sub
      exact hc hK (top_unique (hS ▸ (closure_le K).2 hSK))) H hH
  refine ⟨M, ⟨hM.prop, fun L hL => ?_⟩, hHM⟩
  by_contra h
  exact hL.not_ge (hM.le_of_ge h hL.le)

/-- Part 1 when every proper subgroup lies in a maximal one. -/
theorem eq_top_of_supplements (hG : ProperInMaximal G) {H : Subgroup G}
    (h : Supplements (frattini G) H) : H = ⊤ := by
  by_contra hH
  obtain ⟨M, hM, hHM⟩ := hG H hH
  refine hM.1 (eq_top_iff.2 fun g _ => ?_)
  obtain ⟨f, hf, k, hk, rfl⟩ := h g
  exact M.mul_mem (mem_frattini.1 hf M hM) (hHM hk)

/-- Part 2, "if", in every group. -/
theorem le_frattini_of_no_supplement {N : Subgroup G} (hN : N.Normal)
    (h : ∀ H : Subgroup G, Supplements N H → H = ⊤) : N ≤ frattini G := by
  by_contra hle
  have : ∃ M : Subgroup G, IsCoatom M ∧ ¬N ≤ M := by
    by_contra H
    push Not at H
    exact hle fun x hx => mem_frattini.2 fun M hM => H M hM hx
  obtain ⟨M, hM, hNM⟩ := this
  have full : N ⊔ M = ⊤ := hM.2 _ (right_lt_sup.2 hNM)
  exact hM.1 (h M fun g => mem_sup_of_normal_left.1 (full ▸ mem_top g : g ∈ N ⊔ M))

/-- Part 2, "only if". -/
theorem no_supplement_of_le_frattini (hG : ProperInMaximal G) {N : Subgroup G}
    (hN : N ≤ frattini G) (H : Subgroup G) (h : Supplements N H) : H = ⊤ :=
  eq_top_of_supplements hG fun g =>
    let ⟨n, hn, k, hk, e⟩ := h g
    ⟨n, hN hn, k, hk, e⟩

/-- Parts 1 and 2 when every proper subgroup lies in a maximal one. -/
theorem supplement_parts (G : Type*) [Group G] (hG : ProperInMaximal G) :
    (∀ H : Subgroup G, Supplements (frattini G) H → H = ⊤) ∧
    ∀ N : Subgroup G, N.Normal →
      (N ≤ frattini G ↔ ∀ H : Subgroup G, Supplements N H ↔ H = ⊤) := by
  refine ⟨fun H => eq_top_of_supplements hG, fun N hN => ⟨fun h H => ?_, fun h => ?_⟩⟩
  · refine ⟨no_supplement_of_le_frattini hG h H, ?_⟩
    rintro rfl g
    exact ⟨1, N.one_mem, g, mem_top g, one_mul g⟩
  · exact le_frattini_of_no_supplement hN fun H => (h H).1

/-- grp.nilpotent.frattini-supplement.proof-put-h-inside-a-maximal-subgroup.
Parts 1 and 2 for a finite group; the same for every group in which each proper subgroup lies in a
maximal one, among them the finitely generated groups and those with the maximal condition; and the
half of part 2 that holds in every group. -/
theorem putHInsideAMaximalSubgroup :
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ H : Subgroup G, Supplements (frattini G) H → H = ⊤) ∧
      ∀ N : Subgroup G, N.Normal →
        (N ≤ frattini G ↔ ∀ H : Subgroup G, Supplements N H ↔ H = ⊤)) ∧
    (∀ (G : Type*) [Group G], ProperInMaximal G →
      (∀ H : Subgroup G, Supplements (frattini G) H → H = ⊤) ∧
      ∀ N : Subgroup G, N.Normal →
        (N ≤ frattini G ↔ ∀ H : Subgroup G, Supplements N H ↔ H = ⊤)) ∧
    (∀ (G : Type*) [Group G], IsMulFG G ∨ WellFoundedGT (Subgroup G) → ProperInMaximal G) ∧
    ∀ (G : Type*) [Group G] (N : Subgroup G), N.Normal → ¬N ≤ frattini G →
      ∃ H : Subgroup G, H ≠ ⊤ ∧ Supplements N H := by
  refine ⟨fun G _ _ => supplement_parts G properInMaximal_of_isCoatomic,
    fun G _ hG => supplement_parts G hG, fun G _ h => ?_, fun G _ N hN h => ?_⟩
  · rcases h with h | h
    · exact properInMaximal_of_fg
    · exact properInMaximal_of_isCoatomic
  · by_contra H
    push Not at H
    exact h (le_frattini_of_no_supplement hN fun K hK => by_contra fun e => H K e hK)

/-- grp.nilpotent.frattini-supplement.proof-discard-the-generators-of-phi.
If `Φ(G)` is finitely generated, in particular if `G` is finite, and `G = Φ(G)H`, then `H = G`. -/
theorem discardTheGeneratorsOfPhi (G : Type*) [Group G] :
    (IsMulFG (frattini G) → ∀ H : Subgroup G, Supplements (frattini G) H → H = ⊤) ∧
    (Finite G → IsMulFG (frattini G)) := by
  refine ⟨?_, fun _ => inferInstance⟩
  intro fg H h
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.1 fg
  -- `H` and the generators of `Φ(G)` together generate `G`
  have start : closure ((H : Set G) ∪ S) = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨f, hf, k, hk, rfl⟩ := h g
    refine mul_mem ?_ (subset_closure (Or.inl hk))
    rw [← hS] at hf
    exact closure_mono Set.subset_union_right hf
  have inside : (S : Set G) ⊆ frattini G := hS ▸ subset_closure
  -- remove them one after another
  have discard : ∀ F : Finset G, (F : Set G) ⊆ frattini G →
      closure ((H : Set G) ∪ F) = ⊤ → closure (H : Set G) = ⊤ := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => intro _ e; simpa using e
    | insert x F _ ih =>
      intro hF e
      rw [Finset.coe_insert] at hF e
      have non : NonGenerator x := by
        have hx : x ∈ (frattini G : Set G) := hF (Set.mem_insert _ _)
        rwa [maximalSubgroupAvoidingX] at hx
      refine ih ((Set.subset_insert _ _).trans hF) (non _ ?_)
      rwa [Set.union_assoc, Set.union_singleton]
  rw [← closure_eq H]
  exact discard S inside start

/-! ### Quotients -/

section Quotient

variable (N : Subgroup G) [N.Normal]

/-- The maximal subgroups of `G/N` are the `M/N` for the maximal subgroups `M` of `G` that
contain `N`. -/
theorem isCoatom_map_mk {M : Subgroup G} (hNM : N ≤ M) :
    IsCoatom (M.map (QuotientGroup.mk' N)) ↔ IsCoatom M := by
  have onto := QuotientGroup.mk'_surjective N
  have pull {L : Subgroup G} (hL : N ≤ L) :
      (L.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = L := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hL]
  constructor
  · intro h
    refine ⟨fun e => h.1 (by rw [e, map_top_of_surjective _ onto]), fun L hL => ?_⟩
    have hNL := hNM.trans hL.le
    have : M.map (QuotientGroup.mk' N) < L.map (QuotientGroup.mk' N) := by
      refine lt_of_le_of_ne (map_mono hL.le) fun e => hL.ne ?_
      rw [← pull hNM, e, pull hNL]
    rw [← pull hNL, h.2 _ this, comap_top]
  · intro h
    refine ⟨fun e => h.1 (by rw [← pull hNM, e, comap_top]), fun L hL => ?_⟩
    have : M < L.comap (QuotientGroup.mk' N) := by
      refine lt_of_le_of_ne (map_le_iff_le_comap.1 hL.le) fun e => hL.ne ?_
      rw [e, map_comap_eq_self_of_surjective onto]
    rw [← map_comap_eq_self_of_surjective onto L, h.2 _ this, map_top_of_surjective _ onto]

/-- `gN` lies in `Φ(G/N)` exactly if `g` lies in every maximal subgroup that contains `N`. -/
theorem mk_mem_frattini {g : G} : (g : G ⧸ N) ∈ frattini (G ⧸ N) ↔
    ∀ M : Subgroup G, IsCoatom M → N ≤ M → g ∈ M := by
  have onto := QuotientGroup.mk'_surjective N
  rw [mem_frattini]
  constructor
  · intro h M hM hNM
    obtain ⟨m, hm, e⟩ := h _ ((isCoatom_map_mk N hNM).2 hM)
    have : m⁻¹ * g ∈ N := QuotientGroup.eq.1 e
    simpa using M.mul_mem hm (hNM this)
  · intro h L hL
    have hNL : N ≤ L.comap (QuotientGroup.mk' N) := fun n hn => by
      rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 hn]
      exact L.one_mem
    refine h _ ((isCoatom_map_mk N hNL).1 ?_) hNL
    rwa [map_comap_eq_self_of_surjective onto]

end Quotient

/-- grp.nilpotent.frattini-of-quotient.proof-correspondence-of-maximal-subgroups.
`Φ(G)N/N ≤ Φ(G/N)`, with equality `Φ(G/N) = Φ(G)/N` if `N ≤ Φ(G)`; and `Φ(G/Φ(G)) = 1`. -/
theorem correspondenceOfMaximalSubgroups (G : Type*) [Group G] :
    (∀ (N : Subgroup G) [N.Normal],
      (frattini G ⊔ N).map (QuotientGroup.mk' N) ≤ frattini (G ⧸ N) ∧
      (N ≤ frattini G → frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N))) ∧
    frattini (G ⧸ frattini G) = ⊥ := by
  have two (N : Subgroup G) [N.Normal] (hN : N ≤ frattini G) :
      frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N) := by
    ext c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N c
    constructor
    · intro h
      -- every maximal subgroup contains `N`
      refine mem_map_of_mem _ (mem_frattini.2 fun M hM => (mk_mem_frattini N).1 h M hM ?_)
      exact fun n hn => mem_frattini.1 (hN hn) M hM
    · rintro ⟨f, hf, e⟩
      rw [← e]
      exact (mk_mem_frattini N).2 fun M hM _ => mem_frattini.1 hf M hM
  refine ⟨fun N _ => ⟨?_, two N⟩, ?_⟩
  · rw [map_le_iff_le_comap]
    intro g hg
    refine (mk_mem_frattini N).2 fun M hM hNM => ?_
    exact (sup_le (fun f hf => mem_frattini.1 hf M hM) hNM : frattini G ⊔ N ≤ M) hg
  · rw [two (frattini G) le_rfl, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

end Arche.Lessons.Nilpotent.FrattiniSubgroup
