import Arche.Lessons.Next.N1Gaussian.Power

namespace Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven2.Mirror

open Arche.Lessons.Next.N1Gaussian.Worlds Arche.Lessons.Next.N1Gaussian.Power

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem power_as_coordinates :
    cl 7 ((⟨2,1⟩ : G) ^ 50) = el 3 4 ∧
    cl 5 ((⟨1,1⟩ : G) ^ 50) = el 0 2 := by
  constructor
  · rw [map_pow, cl_mk, show 50 = 8 * 6 + 2 by decide, pow_add, pow_mul,
        pow_succ_mod (p := 7) (by decide), ← map_pow,
        show (((2 : ℤ) : ZMod 7) ^ 2 + ((1 : ℤ) : ZMod 7) ^ 2) ^ 6 = 1 by decide,
        map_one, one_mul, sq, el_mul, el_inj]
    decide
  · rw [map_pow, cl_mk, show 50 = 4 * 12 + 2 by decide, pow_add, pow_mul]
    have h : (el ((1 : ℤ) : ZMod 5) ((1 : ℤ) : ZMod 5)) ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, sq, sq, el_mul, el_mul, ← el_one, el_inj]
      decide
    rw [h, one_pow, one_mul, sq, el_mul, el_inj]
    decide

end Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven2.Mirror
