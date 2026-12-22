import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check05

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
    (H.Normal ↔ ∀ g h : G, h ∈ H → g*h*g⁻¹ ∈ H) ∧
    (H.Normal ↔ ∀ g : G, ∃ a : G, op g • (H : Set G) = a • (H : Set G)) ∧
    (H.Normal ↔ ∀ a b : G, a*b ∈ H ↔ b*a ∈ H) ∧
    ¬ K.Normal ∧ (∀ g ∈ K, g • (K : Set P) = op g • (K : Set P)) ∧
    (∀ a ∈ K, ∀ b ∈ K, a*b = b*a) ∧ (∃ g : P, ∀ h ∈ K, g*h*g⁻¹ ∈ K) := by
  refine ⟨⟨fun n g h hh => n.conj_mem h hh g, fun f => ⟨fun h hh g => f g h hh⟩⟩,
    ⟨fun n g => ⟨g, ((normal_iff_eq_cosets H).1 n g).symm⟩, ?_⟩,
    ⟨fun n _ _ => n.mem_comm_iff, ?_⟩, ?_, ?_, ?_, 1, ?_⟩
  · intro f
    apply (normal_iff_eq_cosets H).2
    intro g
    obtain ⟨a, ha⟩ := f g
    have m : g ∈ a • (H : Set G) := by rw [← ha]; exact mem_own_rightCoset H.toSubmonoid g
    exact (((leftCoset_eq_iff H).2 ((mem_leftCoset_iff a).1 m)).symm.trans ha.symm)
  · intro f
    constructor
    intro h hh g
    apply (f (g*h) g⁻¹).2
    simpa using hh
  · intro n
    exact (by decide : ¬ (u*s*u⁻¹ = 1 ∨ u*s*u⁻¹ = s)) (n.conj_mem s (Or.inr rfl) u)
  · intro g hg
    rw [leftCoset_mem_leftCoset K hg, rightCoset_mem_rightCoset K hg]
  · intro a ha b hb
    change a = 1 ∨ a = s at ha
    change b = 1 ∨ b = s at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · intro h hh
    simpa using hh

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check05
