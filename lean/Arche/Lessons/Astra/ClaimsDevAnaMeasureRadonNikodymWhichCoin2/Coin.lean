import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Coin

def mass (p : ℚ) (x : Bool × Bool) : ℚ :=
  (if x.1 then p else 1-p) * (if x.2 then p else 1-p)

def density (x : Bool × Bool) := mass (3/5) x / mass (1/2) x

theorem weigh :
    (∀ S : Finset (Bool × Bool),
      ∑ x ∈ S, density x * mass (1/2) x = ∑ x ∈ S, mass (3/5) x) ∧
    (∑ x, density x * mass (1/2) x) = 1 ∧
    100 * density (true,true) = 144 ∧ 100 * density (true,false) = 96 ∧
    100 * density (false,true) = 96 ∧ 100 * density (false,false) = 64 := by
  refine ⟨fun S => Finset.sum_congr rfl fun x _ => ?_, ?_⟩
  · rcases x with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [density,mass]
  · norm_num [density,mass,Fintype.sum_prod_type,Fintype.sum_bool]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Coin
