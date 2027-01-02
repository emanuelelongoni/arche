import Mathlib
namespace Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Shorten
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [(center G).FiniteIndex]

theorem shorten (x y : G) :
    let n := (center G).index
    let c := ⁅x,y⁆
    c^n ∈ center G ∧ c^(n+1) = ⁅x,y^2⁆ * ⁅y*x*y⁻¹,y⁆^(n-1) := by
  intro n c
  have hn : 0 < n := index_pos
  have hc : c^n ∈ center G := pow_index_mem (center G) c
  have h : (y*c*y⁻¹)^n = c^n := by
    rw [conj_pow,(mem_center_iff.mp hc y),mul_inv_cancel_right]
  have prod : c*(y*c*y⁻¹) = ⁅x,y^2⁆ := by
    rw [pow_two,commutatorElement_mul_right_eq_mul_conj]
    simp [c,mul_assoc]
  have e : y*c*y⁻¹ = ⁅y*x*y⁻¹,y⁆ := by
    rw [show c = ⁅x,y⁆ from rfl,conjugate_commutatorElement,mul_inv_cancel_right]
  refine ⟨hc,?_⟩
  calc
    _ = c*(y*c*y⁻¹)^n := by rw [h,pow_succ']
    _ = c*((y*c*y⁻¹)*(y*c*y⁻¹)^(n-1)) := by rw [← pow_succ',Nat.sub_add_cancel hn]
    _ = _ := by rw [← mul_assoc,prod,e]


end Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Shorten
