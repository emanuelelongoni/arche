import Arche.Lessons.PGroups.FrattiniQuotient
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Set.Card

/-!
# Burnside's basis theorem by hyperplanes
-/

namespace Arche.Lessons.PGroups.BurnsideBasis

open Subgroup Module

section Abstract

/-! `V` is a vector space over the field with `p` elements and `π` maps `G` onto it with kernel
`Φ(G)`. -/

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {π : G →* Multiplicative V}

/-- The image of a subgroup in `V`, which is a subspace. -/
def image (p : ℕ) [Module (ZMod p) V] (π : G →* Multiplicative V) (H : Subgroup G) :
    Submodule (ZMod p) V :=
  AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup' (H.map π))

set_option linter.unusedSectionVars false in
omit [Finite G] in
theorem mem_image {H : Subgroup G} {v : V} : v ∈ image p π H ↔ ∃ h ∈ H, (π h).toAdd = v := Iff.rfl

omit [Finite G] in
/-- The span of `π(S)` is `π(⟨S⟩)`. -/
theorem span_eq (S : Set G) :
    Submodule.span (ZMod p) ((fun g => (π g).toAdd) '' S) = image p π (closure S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_image.2 ⟨s, subset_closure hs, rfl⟩
  · intro v hv
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hv
    induction hg using closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | one => rw [map_one]; exact Submodule.zero_mem _
    | mul x y hx hy h1 h2 =>
      rw [map_mul]
      exact Submodule.add_mem _ (h1 (mem_image.2 ⟨x, hx, rfl⟩)) (h2 (mem_image.2 ⟨y, hy, rfl⟩))
    | inv x hx h1 =>
      rw [map_inv]; exact Submodule.neg_mem _ (h1 (mem_image.2 ⟨x, hx, rfl⟩))

/-- The image of a maximal subgroup is a hyperplane: a subspace of index `p`. -/
theorem hyperplane (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    {M : Subgroup G} (hM : IsCoatom M) : (image p π M).toAddSubgroup.index = p := by
  have hn : Group.IsNilpotent G := hG.isNilpotent
  have h : (M.map π).index = M.index := index_map_eq M hs (hk ▸ frattini_le_coatom hM)
  exact h.trans (hG.isCoatom_iff_index_eq_prime.1 hM)

/-- Part 1. -/
theorem generates_iff (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    (S : Set G) :
    closure S = ⊤ ↔ Submodule.span (ZMod p) ((fun g => (π g).toAdd) '' S) = ⊤ := by
  rw [span_eq]
  constructor
  · intro h
    refine top_unique fun v _ => ?_
    obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd v)
    exact mem_image.2 ⟨g, h ▸ mem_top g, by rw [hg]; rfl⟩
  · intro h
    by_contra hne
    obtain ⟨M, hM, hSM⟩ := (eq_top_or_exists_le_coatom (closure S)).resolve_left hne
    have hW := hyperplane hG hs hk hM
    have : image p π M = ⊤ := top_unique (h ▸ fun v hv => by
      obtain ⟨g, hg, e⟩ := mem_image.1 hv
      exact mem_image.2 ⟨g, hSM hg, e⟩)
    rw [this, Submodule.top_toAddSubgroup, AddSubgroup.index_top] at hW
    exact hp.out.one_lt.ne hW

omit hp in
theorem finite_space (hs : Function.Surjective π) : Finite V :=
  Finite.of_surjective (fun g => (π g).toAdd) hs

/-- A generating set has at least `dim V` elements. -/
theorem le_ncard (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    {T : Set G} (h : closure T = ⊤) : finrank (ZMod p) V ≤ T.ncard := by
  have := finite_space hs
  have := Fintype.ofFinite ((fun g => (π g).toAdd) '' T)
  have h1 := (generates_iff hG hs hk T).1 h
  have h2 := finrank_span_le_card (R := ZMod p) ((fun g => (π g).toAdd) '' T)
  rw [h1, finrank_top, Set.toFinset_card, ← Nat.card_eq_fintype_card] at h2
  exact h2.trans (Set.ncard_image_le (Set.toFinite T))

/-- Part 2, first sentence. -/
theorem exists_subset (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    {S : Set G} (h : closure S = ⊤) :
    ∃ T ⊆ S, closure T = ⊤ ∧ T.ncard = finrank (ZMod p) V := by
  have := finite_space hs
  obtain ⟨b, hb, h1, h2⟩ := exists_linearIndependent (ZMod p) ((fun g => (π g).toAdd) '' S)
  rw [(generates_iff hG hs hk S).1 h] at h1
  obtain ⟨T, hT, hTb⟩ := Set.SurjOn.exists_bijOn_subset (show Set.SurjOn _ S b from hb)
  have e : (fun g => (π g).toAdd) '' T = b := hTb.image_eq
  refine ⟨T, hT, (generates_iff hG hs hk T).2 (by rw [e, h1]), ?_⟩
  rw [← hTb.injOn.ncard_image, e, finrank_eq_nat_card_basis
    (Basis.mk h2 (by rw [Subtype.range_coe, h1]))]
  rfl

/-- Part 2, second sentence. -/
theorem minimal_basis (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    {S : Set G} (h : Minimal (fun T : Set G => closure T = ⊤) S) :
    S.ncard = finrank (ZMod p) V ∧ ∃ b : Basis S (ZMod p) V, ∀ s : S, b s = (π s).toAdd := by
  have hspan := (generates_iff hG hs hk S).1 h.prop
  have li : LinearIndependent (ZMod p) (fun s : S => (π s).toAdd) := by
    by_contra hd
    -- some `π(s)` lies in the span of the others, and `s` can be dropped
    rw [linearIndependent_iff_notMem_span] at hd
    push Not at hd
    obtain ⟨s, hsp⟩ := hd
    have sub : (fun s : S => (π s).toAdd) '' (Set.univ \ {s}) ⊆
        (fun g => (π g).toAdd) '' (S \ {(s : G)}) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2, fun e => ht.2 (Subtype.ext e)⟩, rfl⟩
    have hgen : closure (S \ {(s : G)}) = ⊤ := by
      refine (generates_iff hG hs hk _).2 (top_unique (hspan ▸ Submodule.span_le.2 ?_))
      rintro _ ⟨t, ht, rfl⟩
      by_cases e : t = s
      · exact Submodule.span_mono sub (e ▸ hsp)
      · exact Submodule.subset_span ⟨t, ⟨ht, e⟩, rfl⟩
    exact (h.le_of_le hgen Set.sdiff_subset s.2).2 rfl
  have hr : ⊤ ≤ Submodule.span (ZMod p) (Set.range fun s : S => (π s).toAdd) := by
    rw [← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨?_, Basis.mk li hr, fun s => Basis.mk_apply li hr s⟩
  rw [finrank_eq_nat_card_basis (Basis.mk li hr)]
  rfl

/-- Part 3. -/
theorem mem_minimal_iff (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    (x : G) : (∃ S, Minimal (fun T : Set G => closure T = ⊤) S ∧ x ∈ S) ↔ x ∉ frattini G := by
  constructor
  · rintro ⟨S, hS, hx⟩ hxΦ
    obtain ⟨-, b, hb⟩ := minimal_basis hG hs hk hS
    refine b.ne_zero ⟨x, hx⟩ ?_
    rw [hb]
    exact hk.ge hxΦ
  · intro hx
    have := finite_space hs
    have hx0 : (π x).toAdd ≠ 0 := fun h => hx (hk.le h)
    -- extend `π(x)` to a basis and lift it, `π(x)` to `x`
    obtain ⟨b, -, hxb, hb, li⟩ := exists_linearIndepOn_id_extension
      (K := ZMod p) (s := {(π x).toAdd}) (t := Set.univ)
      (LinearIndepOn.singleton (v := id) hx0) (Set.subset_univ _)
    classical
    choose σ hσ using fun v : V => hs (Multiplicative.ofAdd v)
    let τ : V → G := fun v => if v = (π x).toAdd then x else σ v
    have hτ : ∀ v, (π (τ v)).toAdd = v := by
      intro v
      by_cases h : v = (π x).toAdd
      · simp only [τ, ite_eq_left h]; exact h.symm
      · simp only [τ, ite_eq_right h, hσ]; rfl
    have hτi : Function.Injective τ := Function.LeftInverse.injective hτ
    have im : (fun g => (π g).toAdd) '' (τ '' b) = b := by
      rw [Set.image_image]; simp only [hτ, Set.image_id']
    have sp : Submodule.span (ZMod p) b = ⊤ := top_unique fun v _ => hb (Set.mem_univ v)
    have card : (τ '' b).ncard = finrank (ZMod p) V := by
      rw [hτi.injOn.ncard_image, finrank_eq_nat_card_basis
        (Basis.mk (LinearIndepOn.linearIndependent li) (by
          rw [show Set.range (fun i : b => id (i : V)) = b from Subtype.range_coe, sp]))]
      rfl
    refine ⟨τ '' b, ⟨(generates_iff hG hs hk _).2 (by rw [im, sp]), fun T hT hTb => ?_⟩,
      (π x).toAdd, hxb rfl, by simp [τ]⟩
    -- a proper subset has too few elements
    exact (Set.eq_of_subset_of_ncard_le hTb (card ▸ le_ncard hG hs hk hT)).ge

/-- Part 4. -/
theorem nongenerators (hG : IsPGroup p G) (hs : Function.Surjective π) (hk : π.ker = frattini G)
    (x : G) : x ∈ frattini G ↔ ∀ X : Set G, closure (X ∪ {x}) = ⊤ → closure X = ⊤ := by
  constructor
  · intro hx X h
    have h0 : (π x).toAdd = 0 := hk.ge hx
    rw [generates_iff hG hs hk, Set.image_union, Set.image_singleton, h0, Submodule.span_union,
      Submodule.span_zero_singleton, sup_bot_eq] at h
    exact (generates_iff hG hs hk X).2 h
  · intro h
    by_contra hx
    obtain ⟨S, hS, hxS⟩ := (mem_minimal_iff hG hs hk x).2 hx
    have := h (S \ {x}) (by rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 hxS)]; exact hS.prop)
    exact (hS.le_of_le this Set.sdiff_subset hxS).2 rfl

end Abstract

/-- `grp.pgroups.burnside-basis.proof-maximal-subgroups-are-hyperplanes`. Burnside's basis theorem.
Here `V = G/Φ(G)` with the structures of `FrattiniQuotient`, `d` is its dimension, and a minimal
generating set is a generating set of which no proper subset generates. -/
theorem burnside_basis {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    letI := FrattiniQuotient.commGroup hG
    letI := FrattiniQuotient.module hG
    let V := Additive (G ⧸ frattini G)
    let π : G → V := fun g => Additive.ofMul (g : G ⧸ frattini G)
    let d := finrank (ZMod p) V
    let MinimalGenerating := Minimal (fun S : Set G => closure S = ⊤)
    (∀ S : Set G, closure S = ⊤ ↔ Submodule.span (ZMod p) (π '' S) = ⊤) ∧
    ((∀ S : Set G, closure S = ⊤ → ∃ T ⊆ S, closure T = ⊤ ∧ T.ncard = d) ∧
      (∀ S : Set G, MinimalGenerating S →
        S.ncard = d ∧ ∃ b : Basis S (ZMod p) V, ∀ s : S, b s = π s) ∧
      IsLeast {n | ∃ S : Set G, closure S = ⊤ ∧ S.ncard = n} d) ∧
    (∀ x : G, (∃ S, MinimalGenerating S ∧ x ∈ S) ↔ x ∉ frattini G) ∧
    ∀ x : G, x ∈ frattini G ↔ ∀ X : Set G, closure (X ∪ {x}) = ⊤ → closure X = ⊤ := by
  let _ := FrattiniQuotient.commGroup hG
  let _ := FrattiniQuotient.module hG
  let π : G →* Multiplicative (Additive (G ⧸ frattini G)) := QuotientGroup.mk' (frattini G)
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = frattini G := QuotientGroup.ker_mk' _
  refine ⟨generates_iff hG hs hk, ⟨fun S h => exists_subset hG hs hk h,
    fun S h => minimal_basis hG hs hk h, ?_, ?_⟩, mem_minimal_iff hG hs hk, nongenerators hG hs hk⟩
  · obtain ⟨T, -, h1, h2⟩ := exists_subset hG hs hk (S := Set.univ) closure_univ
    exact ⟨T, h1, h2⟩
  · rintro _ ⟨S, h, rfl⟩
    exact le_ncard hG hs hk h

end Arche.Lessons.PGroups.BurnsideBasis
