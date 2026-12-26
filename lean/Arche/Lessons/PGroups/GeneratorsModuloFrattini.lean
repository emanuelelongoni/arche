import Mathlib.GroupTheory.Frattini
import Mathlib.Tactic

/-!
# Generation modulo the Frattini subgroup, and the non-generators

For every finite group. Mathlib's `frattini G` is the intersection of the maximal subgroups.
-/

namespace Arche.Lessons.PGroups.GeneratorsModuloFrattini

open Subgroup

variable {G : Type*} [Group G]

/-- Step 1. Every element of `Φ(G)` can be dropped from a generating set. -/
theorem drop [Finite G] {x : G} (hx : x ∈ frattini G) (X : Set G)
    (h : closure (X ∪ {x}) = ⊤) : closure X = ⊤ := by
  by_contra hne
  -- a proper subgroup of a finite group lies in a maximal one
  obtain ⟨M, hM, hXM⟩ := (eq_top_or_exists_le_coatom (closure X)).resolve_left hne
  refine hM.1 (top_unique (h ▸ (closure_le M).2 ?_))
  rintro y (hy | rfl)
  · exact hXM (subset_closure hy)
  · exact frattini_le_coatom hM hx

/-- Step 2. `S` generates `G` exactly when `⟨S⟩Φ(G) = G`; the elements of `Φ(G)` are dropped
one after the other. -/
theorem sup_iff [Finite G] (S : Set G) : closure S ⊔ frattini G = ⊤ ↔ closure S = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, top_sup_eq]⟩
  have key : ∀ F : Set G, F.Finite → F ⊆ frattini G → closure (S ∪ F) = ⊤ → closure S = ⊤ := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => intro _ h; simpa using h
    | @insert f F _ _ ih =>
      intro hs h
      refine ih (fun y hy => hs (Or.inr hy)) (drop (hs (Or.inl rfl)) _ ?_)
      rwa [Set.union_assoc, Set.union_singleton]
  refine key _ (Set.toFinite (frattini G : Set G)) subset_rfl ?_
  rw [Subgroup.closure_union, closure_eq, h]

/-- Step 3. `⟨S⟩Φ(G) = G` exactly when the image of `S` generates `G/Φ(G)`. -/
theorem image_iff (S : Set G) : closure S ⊔ frattini G = ⊤ ↔
    closure ((fun g : G => (g : G ⧸ frattini G)) '' S) = ⊤ := by
  have e : closure ((fun g : G => (g : G ⧸ frattini G)) '' S) =
      (closure S).map (QuotientGroup.mk' (frattini G)) := 
      (MonoidHom.map_closure (QuotientGroup.mk' (frattini G)) S).symm
  have c : ((closure S).map (QuotientGroup.mk' (frattini G))).comap (QuotientGroup.mk' (frattini G)) =
      closure S ⊔ frattini G := by rw [comap_map_eq, QuotientGroup.ker_mk']
  rw [e]
  constructor
  · intro h
    have q := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (frattini G))
      ((closure S).map (QuotientGroup.mk' (frattini G)))
    rw [c, h, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at q
    exact q.symm
  · intro h; rw [← c, h, comap_top]

/-- `grp.pgroups.burnside-basis.proof-phi-consists-of-non-generators`, which proves
`grp.pgroups.frattini-generators-and-nongenerators`. -/
theorem generators_and_nongenerators (G : Type*) [Group G] [Finite G] :
    (∀ S : Set G, closure S = ⊤ ↔
      closure ((fun g : G => (g : G ⧸ frattini G)) '' S) = ⊤) ∧
    ∀ x : G, x ∈ frattini G ↔ ∀ X : Set G, closure (X ∪ {x}) = ⊤ → closure X = ⊤ := by
  refine ⟨fun S => (sup_iff S).symm.trans (image_iff S), fun x => ⟨fun hx X => drop hx X, ?_⟩⟩
  intro h
  by_contra hx
  -- a maximal subgroup that misses `x`
  obtain ⟨M, hM, hxM⟩ : ∃ M : Subgroup G, IsCoatom M ∧ x ∉ M := by
    by_contra H; push Not at H
    exact hx (by simpa [frattini, Order.radical, mem_iInf] using H)
  have lt : M < closure ((M : Set G) ∪ {x}) := by
    refine lt_of_le_of_ne (fun y hy => subset_closure (Or.inl hy)) fun e => hxM ?_
    rw [e]; exact subset_closure (Or.inr rfl)
  have := h M (hM.2 _ lt)
  rw [closure_eq] at this
  exact hM.1 this

end Arche.Lessons.PGroups.GeneratorsModuloFrattini
