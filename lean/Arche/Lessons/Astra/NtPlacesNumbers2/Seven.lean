import Arche.Lessons.Astra.NtPlacesNumbers2.Shared
import Arche.Lessons.Places.OnePlace
import Arche.Lessons.Places.Selmer

/-! The obstruction at seven, including the local assertion in the remarks. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Seven

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open PadicInt Arche.Lessons.Places.OnePlace

local instance seven_prime : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem local_seven (x y z : ℚ_[7]) (h : x^3 + 2*y^3 + 7*z^3 = 0) :
    (x,y,z) = (0,0,0) := by
  by_contra ne
  obtain ⟨t,w,hw,i,hi⟩ := primitiveMultiple (v := ![x,y,z]) (fun k => ne (by
    rw [show x = 0 from congrFun k 0,show y = 0 from congrFun k 1,show z = 0 from congrFun k 2]))
  have e : (w 0)^3 + 2*(w 1)^3 + 7*(w 2)^3 = 0 := by
    apply PadicInt.coe_inj.mp
    push_cast
    rw [hw 0,hw 1,hw 2]
    change (t*x)^3+2*(t*y)^3+7*(t*z)^3 = 0
    linear_combination t^3*h
  have r := congrArg toZMod e
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero,
    show (7:ZMod 7) = 0 by decide,zero_mul,add_zero] at r
  obtain ⟨x0,y0⟩ := (by decide : ∀ a b : ZMod 7, a^3+2*b^3=0 → a=0 ∧ b=0) _ _ r
  obtain ⟨u,eu⟩ := divisible x0
  obtain ⟨v,ev⟩ := divisible y0
  rw [eu,ev] at e
  push_cast at e
  have d : (w 2)^3 = 7 * (-7*(u^3+2*v^3)) := by
    apply mul_left_cancel₀ (show (7 : ℤ_[7]) ≠ 0 by norm_num)
    linear_combination e
  have z0 := congrArg toZMod d
  simp only [map_pow,map_mul,map_ofNat,show (7:ZMod 7) = 0 by decide,zero_mul] at z0
  have z : toZMod (w 2) = 0 := eq_zero_of_pow_eq_zero z0
  fin_cases i
  · exact hi x0
  · exact hi y0
  · exact hi z

theorem integers (x y z : ℤ) (h : x^3+2*y^3+7*z^3=0) : (x,y,z) = (0,0,0) := by
  have e := local_seven x y z (by exact_mod_cast h)
  simpa using e

end Arche.Lessons.Astra.NtPlacesNumbers2.Seven
