import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check04

open scoped Pointwise
open MulOpposite

theorem certificate {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (∀ a x, f x = f a ↔ a⁻¹*x ∈ f.ker) ∧
    (∀ a x, f x = f a ↔ x*a⁻¹ ∈ f.ker) ∧
    (∀ a : G, a • (f.ker : Set G) = op a • (f.ker : Set G)) ∧ f.ker.Normal := by
  have l (a x : G) : f x = f a ↔ a⁻¹*x ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  have r (a x : G) : f x = f a ↔ x*a⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  have c (a : G) : a • (f.ker : Set G) = op a • (f.ker : Set G) := by
    ext x
    rw [mem_leftCoset_iff, mem_rightCoset_iff]
    exact (l a x).symm.trans (r a x)
  exact ⟨l, r, c, (normal_iff_eq_cosets _).mpr c⟩

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check04
