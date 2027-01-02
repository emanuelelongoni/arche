import Arche.Lessons.Places.OnePlace

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime2.Candidate
open PadicInt Arche.Lessons.Places.OnePlace

def HasPoint (K : Type) [Field K] : Prop :=
  ∃ x y z w : K, (x,y,z,w) ≠ (0,0,0,0) ∧ x^2+y^2 = 3*z^2+11*w^2

private lemma obstruction : ¬ HasPoint ℚ_[2] := by
  rintro ⟨x,y,z,w,ne,e⟩
  obtain ⟨t,v,hv,i,hi⟩ := primitiveMultiple (v := ![x,y,z,w]) (fun k => ne
    (by rw [show x = 0 from congrFun k 0, show y = 0 from congrFun k 1,
      show z = 0 from congrFun k 2, show w = 0 from congrFun k 3]))
  have integral : v 0^2+v 1^2 = 3*v 2^2+11*v 3^2 := by
    apply PadicInt.coe_inj.mp
    push_cast
    rw [hv 0,hv 1,hv 2,hv 3]
    change (t*x)^2+(t*y)^2 = 3*(t*z)^2+11*(t*w)^2
    linear_combination t^2*e
  let r := toZModPow (p := 2) 3
  let o := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 2)) (ZMod 2)
  let f : Fin 3 → ZMod (2^3) := ![0,1,4]
  have sq : ∀ a : ZMod (2^3), ∃ j, a^2 = f j ∧ (o a ≠ 0 → j = 1) := by
    unfold f o
    decide
  choose j hj odd using fun k => sq (r (v k))
  have eq : f (j 0) + f (j 1) = 3*f (j 2) + 11*f (j 3) := by
    rw [← hj, ← hj, ← hj, ← hj]
    simpa only [map_add,map_mul,map_ofNat,map_pow] using congrArg r integral
  have check : ∀ a b c d : Fin 3, f a + f b = 3*f c + 11*f d →
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 := by unfold f; decide
  obtain ⟨a,b,c,d⟩ := check _ _ _ _ eq
  have u := odd i (fun h => hi (evenOf h))
  fin_cases i
  · exact a u
  · exact b u
  · exact c u
  · exact d u

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem certificate :
    HasPoint ℝ ∧ ¬ HasPoint ℚ_[2] ∧ HasPoint ℚ_[3] ∧ HasPoint ℚ_[11] := by
  refine ⟨⟨Real.sqrt 3,0,1,0,by simp,by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩,
    obstruction, ?_, ?_⟩
  · obtain ⟨x,y,e⟩ := sumTwoSquares (p := 3) (by decide) 11 (by rw [map_ofNat]; decide)
    refine ⟨x,y,0,1,by simp,?_⟩
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, one_pow, mul_one]
    exact_mod_cast congrArg ((↑) : ℤ_[3] → ℚ_[3]) e
  · obtain ⟨x,y,z,ne,h⟩ := firstOther (p := 11) (by decide) (by decide)
    exact ⟨x,y,z,0,by simpa using ne,by simpa using h⟩

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime2.Candidate
