import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Coset.Basic
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check09
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 3)
def t : S := c[0,1]
def u : S := c[0,2]
def v : S := c[1,2]
def r : S := c[0,1,2]
def H : Finset S := {1,t}
open scoped Pointwise
open MulOpposite
def R {G : Type*} [Group G] (H : Subgroup G) (a : G) := op a • (H : Set G)
def L : Subgroup S where
  carrier := {g | g ∈ H}
  one_mem' := by change (1:S) ∈ H; decide
  mul_mem' := by exact fun {a b} => (by decide : ∀ a b : S, a ∈ H → b ∈ H → a*b ∈ H) a b
  inv_mem' := by exact fun {a} => (by decide : ∀ a : S, a ∈ H → a⁻¹ ∈ H) a

lemma memL (g : S) : g ∈ L ↔ g ∈ H := Iff.rfl

theorem certificate {G : Type*} [Group G] (A : Subgroup G) :
    (∀ g a b : G, R A a = R A b → R A (a*g⁻¹) = R A (b*g⁻¹)) ∧
    (∀ a : G, R A (a*1⁻¹) = R A a) ∧
    (∀ g k a : G, R A (a*k⁻¹*g⁻¹) = R A (a*(g*k)⁻¹)) ∧
    (∀ g a b : G, R A a = R A b → R A (a*g) = R A (b*g)) ∧
    R L t = R L 1 ∧ R L (u*t) ≠ R L (u*1) ∧ R L (u⁻¹*t) ≠ R L (u⁻¹*1) ∧
    R ⊥ ((1:S)*u*t) ≠ R ⊥ (1*(t*u)) := by
  refine ⟨?_,by simp,by simp [mul_assoc],?_,?_,?_,?_,?_⟩
  all_goals try
    intro g a b
    unfold R
    rw [rightCoset_eq_iff, rightCoset_eq_iff]
    simp [← mul_assoc]
  all_goals
    simp only [R, ne_eq, rightCoset_eq_iff, Subgroup.mem_bot]
    try rw [memL]
    decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check09
