import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-! The inverses of the elements of a conjugacy class form a conjugacy class. -/

namespace Arche.Lessons.Catalogue.Actions.InverseOfAClass

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The conjugacy class of `a`. -/
def cl (a : G) : Set G := {x | ∃ g, g * a * g⁻¹ = x}

lemma invert (a g : G) : (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

lemma inv_cl (a : G) : (cl a)⁻¹ = cl a⁻¹ := by
  ext x
  rw [Set.mem_inv]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [← invert, hg, inv_inv]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [← hg, invert, inv_inv]⟩

/-- Two classes that meet are equal. -/
lemma eq_of_mem {a b x : G} (ha : x ∈ cl a) (hb : x ∈ cl b) : cl a = cl b := by
  have sub {a b x : G} (ha : x ∈ cl a) (hb : x ∈ cl b) : cl a ⊆ cl b := by
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, hh⟩ := hb
    rintro _ ⟨k, rfl⟩
    refine ⟨k * g⁻¹ * h, ?_⟩
    calc k * g⁻¹ * h * b * (k * g⁻¹ * h)⁻¹ = k * g⁻¹ * (h * b * h⁻¹) * g * k⁻¹ := by group
      _ = k * a * k⁻¹ := by rw [hh]; group
  exact (sub ha hb).antisymm (sub hb ha)

/-- Atom: `grp.actions.inverse-of-class-is-class.proof-invert-a-conjugate`.
The sizes are compared as cardinal numbers, so the group may be infinite. -/
theorem inverse_of_class (G : Type*) [Group G] :
    (∀ K : Set G, (∃ a, K = cl a) → ∃ b, K⁻¹ = cl b) ∧
    (∀ a : G, (cl a)⁻¹ = cl a⁻¹) ∧
    (∀ a : G, Cardinal.mk (cl a⁻¹) = Cardinal.mk (cl a)) ∧
    (∀ K : Set G, (∃ a, K = cl a) → K⁻¹ = K ∨ Disjoint K⁻¹ K) := by
  refine ⟨?_, inv_cl, fun a => ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, inv_cl a⟩
  · rw [← inv_cl, ← Set.image_inv_eq_inv]
    exact Cardinal.mk_image_eq inv_injective
  · rintro _ ⟨a, rfl⟩
    rw [inv_cl]
    by_cases h : Disjoint (cl a⁻¹) (cl a)
    · exact Or.inr h
    · obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp h
      exact Or.inl (eq_of_mem hx hx')

end Arche.Lessons.Catalogue.Actions.InverseOfAClass
