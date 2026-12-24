import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Group.Basic

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check08

-- One assignment separates all six choices, even for the universal relation.
def options {G : Type*} [Group G] (x g a : G) := [x, x⁻¹, g, g⁻¹, a, a⁻¹]

theorem certificate {G : Type*} [Group G] (r : G → G → Prop) (er : Equivalence r)
    (mul : ∀ a b c d, r a b → r c d → r (a*c) (b*d))
    (x g a b : G) (hx : r x 1) (hab : r a b) :
    r 1 x⁻¹ ∧ r (g*x) g ∧ r (g*x*g⁻¹) 1 ∧ r 1 (a⁻¹*b) ∧
    (options (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 2)
      (Multiplicative.ofAdd 3)).Nodup ∧
    ∀ t : G, (t*x = 1 ↔ t = x⁻¹) ∧ (t*x = g*x ↔ t = g) ∧
      (g*t = 1 ↔ t = g⁻¹) ∧ (t*a = 1 ↔ t = a⁻¹) := by
  have hg : r (g*x) g := by simpa using mul _ _ _ _ (er.refl g) hx
  refine ⟨?_, hg, ?_, ?_, by decide, fun t => ?_⟩
  · simpa using mul _ _ _ _ (er.refl x⁻¹) hx
  · simpa using mul _ _ _ _ hg (er.refl g⁻¹)
  · simpa using mul _ _ _ _ (er.refl a⁻¹) hab
  · exact ⟨mul_eq_one_iff_eq_inv, mul_right_cancel_iff, mul_eq_one_iff_eq_inv', mul_eq_one_iff_eq_inv⟩

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check08
