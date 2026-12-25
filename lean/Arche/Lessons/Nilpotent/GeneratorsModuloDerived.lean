import Arche.Lessons.Nilpotent.CyclicAbelianisation
import Mathlib.Tactic

/-! A subset of a nilpotent group generates it as soon as it generates it modulo `G'`. -/

set_option autoImplicit false

namespace Arche.Lessons.Nilpotent.GeneratorsModuloDerived

open Subgroup

/-- grp.nilpotent.generators-modulo-derived.proof-apply-to-the-generated-subgroup.
`G` is nilpotent, finite or infinite, and `X` is any subset. -/
theorem applyToTheGeneratedSubgroup (G : Type*) [Group G] [Group.IsNilpotent G] :
    (∀ X : Set G, closure X = ⊤ ↔
      closure ((fun x : G => (x : G ⧸ _root_.commutator G)) '' X) = ⊤) ∧
    (∀ d : ℕ, (∃ c : Fin d → G ⧸ _root_.commutator G, closure (Set.range c) = ⊤) →
      ∃ x : Fin d → G, closure (Set.range x) = ⊤) ∧
    (IsCyclic (G ⧸ _root_.commutator G) → IsCyclic G) := by
  have onto := QuotientGroup.mk'_surjective (_root_.commutator G)
  have image (X : Set G) : closure ((fun x : G => (x : G ⧸ _root_.commutator G)) '' X) =
      (closure X).map (QuotientGroup.mk' (_root_.commutator G)) :=
    (MonoidHom.map_closure (QuotientGroup.mk' (_root_.commutator G)) X).symm
  have main (X : Set G) : closure X = ⊤ ↔
      closure ((fun x : G => (x : G ⧸ _root_.commutator G)) '' X) = ⊤ := by
    rw [image]
    refine ⟨fun h => by rw [h, map_top_of_surjective _ onto], fun h => ?_⟩
    -- the image of `H = ⟨X⟩` is everything, so `H G' = G`
    apply CyclicAbelianisation.eq_top_of_sup_commutator
    have := comap_map_eq (QuotientGroup.mk' (_root_.commutator G)) (closure X)
    rw [h, comap_top, QuotientGroup.ker_mk'] at this
    exact this.symm
  have lift (d : ℕ) (h : ∃ c : Fin d → G ⧸ _root_.commutator G, closure (Set.range c) = ⊤) :
      ∃ x : Fin d → G, closure (Set.range x) = ⊤ := by
    obtain ⟨c, hc⟩ := h
    choose x hx using fun i => onto (c i)
    refine ⟨x, (main _).2 ?_⟩
    rw [← Set.range_comp]
    exact (congrArg (fun f => Subgroup.closure (Set.range f)) (funext hx)).trans hc
  refine ⟨main, lift, fun h => ?_⟩
  -- the case `d = 1`
  obtain ⟨c, hc⟩ := h.exists_generator
  obtain ⟨x, hx⟩ := lift 1 ⟨fun _ => c, by
    rw [Set.range_const, ← zpowers_eq_closure]
    exact eq_top_iff.2 fun g _ => hc g⟩
  refine ⟨x 0, fun g => ?_⟩
  have top : zpowers (x 0) = ⊤ := by
    rw [zpowers_eq_closure, ← hx, Set.range_unique, Fin.default_eq_zero]
  exact (top ▸ mem_top g : g ∈ zpowers (x 0))

end Arche.Lessons.Nilpotent.GeneratorsModuloDerived
