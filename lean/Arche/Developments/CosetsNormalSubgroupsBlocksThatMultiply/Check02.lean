import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check02

open scoped Pointwise
open MulOpposite

abbrev P := Equiv.Perm (Fin 3)
def s : P := Equiv.swap 0 1
def u : P := Equiv.swap 0 2

def K : Subgroup P where
  carrier := {x | x = 1 ∨ x = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x*y = 1 ∨ x*y = s
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    change x⁻¹ = 1 ∨ x⁻¹ = s
    rcases hx with rfl | rfl <;> decide

theorem certificate {G : Type*} [Group G] (H : Subgroup G) :
    (∀ a a' b b' : G, a • (H : Set G) = a' • (H : Set G) →
      b • (H : Set G) = b' • (H : Set G) →
      (a*b') • (H : Set G) = (a*b) • (H : Set G) ∧ (∃ h ∈ H, a'*b = a*h*b)) ∧
    (1 : P) • (K : Set P) = s • (K : Set P) ∧ s*u = (finRotate 3)⁻¹ ∧
    (s*u) • (K : Set P) ≠ (1*u) • (K : Set P) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro a a' b b' ha hb
    refine ⟨?_, a⁻¹*a', (leftCoset_eq_iff H).1 ha, by simp⟩
    rw [mul_smul, mul_smul, hb]
  · rw [one_smul, leftCoset_mem_leftCoset K (show s ∈ K from Or.inr rfl)]
  · intro h
    have e := (leftCoset_eq_iff K).1 h.symm
    exact (by decide : ¬ ((1*u)⁻¹*(s*u) = 1 ∨ (1*u)⁻¹*(s*u) = s)) e

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check02
