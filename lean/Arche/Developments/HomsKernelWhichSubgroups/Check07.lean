import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check07

def times (n : ZMod 12) : ZMod 12 →+ ZMod 12 where
  toFun x := n*x
  map_zero' := mul_zero _
  map_add' := mul_add _

def power (n : ℕ) : ℝˣ →* ℝˣ where
  toFun x := x^n
  map_one' := one_pow _
  map_mul' x y := mul_pow x y n

theorem certificate :
    Function.Injective (fun x : ZMod 12 => 5*x) ∧
    ¬ Function.Injective (fun x : ZMod 12 => 4*x) ∧
    ¬ Function.Injective (fun x : ℝˣ => x^2) ∧
    Function.Injective (fun x : ℝˣ => x^3) := by
  change Function.Injective (times 5) ∧ ¬ Function.Injective (times 4) ∧
    ¬ Function.Injective (power 2) ∧ Function.Injective (power 3)
  simp only [injective_iff_map_eq_zero, injective_iff_map_eq_one]
  refine ⟨by decide, fun h => ?_, fun h => ?_, ?_⟩
  · exact (by decide : (3 : ZMod 12) ≠ 0) (h 3 (by decide))
  · have e : (-1 : ℝˣ) = 1 := h (-1) (by change (-1 : ℝˣ)^2 = 1; simp)
    have := congrArg (fun x : ℝˣ => (x : ℝ)) e
    norm_num at this
  · intro x he
    change x^3 = 1 at he
    apply Units.ext
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    simpa using congrArg (fun z : ℝˣ => (z : ℝ)) he

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check07
