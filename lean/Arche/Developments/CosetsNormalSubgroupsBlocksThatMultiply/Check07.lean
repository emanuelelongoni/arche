import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check07

open DihedralGroup QuaternionGroup
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- Choose the diagonal reflection as the distinguished reflection sr 0.
def reflection : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x*y = 1 ∨ x*y = sr 0
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    change x⁻¹ = 1 ∨ x⁻¹ = sr 0
    rcases hx with rfl | rfl <;> decide

-- In Q₈, a 2 is the square of the order-four generator, i.e. −1.
def signs : Subgroup (QuaternionGroup 2) where
  carrier := {x | x = 1 ∨ x = a 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x*y = 1 ∨ x*y = a 2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    change x⁻¹ = 1 ∨ x⁻¹ = a 2
    rcases hx with rfl | rfl <;> decide

def tr (b q : ℚ) := q + b
def aff (u v q : ℚ) := u*q + v

-- f ∘ t = t' ∘ f expresses conjugation without dividing by the slope.
theorem certificate :
    (alternatingGroup (Fin 3)).Normal ∧ ¬ reflection.Normal ∧
    (¬ ∃ m : ℤ, aff (1/2) 0 ∘ tr 1 = tr m ∘ aff (1/2) 0) ∧
    (∀ u v b : ℚ, u ≠ 0 → aff u v ∘ tr b = tr (u*b) ∘ aff u v) ∧
    signs.Normal := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hn
    have h := hn.conj_mem (sr 0) (Or.inr rfl) (r 1)
    exact (by decide : ¬ ((r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = 1 ∨
      (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 0)) h
  · rintro ⟨m, hm⟩
    have e := congrFun hm 0
    simp [aff, tr] at e
    have h : (2 : ℚ)*m = 1 := by linarith
    have : 2*m = 1 := by exact_mod_cast h
    omega
  · intro u v b _
    funext q
    simp only [Function.comp_apply, tr, aff]
    ring
  · have central : ∀ g : QuaternionGroup 2, g * a 2 = a 2 * g := by decide
    constructor
    intro h hh g
    change h = 1 ∨ h = a 2 at hh
    rcases hh with rfl | rfl
    · simp
    · rw [central, mul_inv_cancel_right]
      exact Or.inr rfl

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check07
