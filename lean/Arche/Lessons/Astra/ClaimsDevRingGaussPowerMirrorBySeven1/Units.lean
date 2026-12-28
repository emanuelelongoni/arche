import Arche.Lessons.Next.N1Gaussian.Power

namespace Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven1.Units
open Arche.Lessons.Next.N1Gaussian.Worlds Arche.Lessons.Next.N1Gaussian.Power

/-- The inverse is required only modulo p. In particular no cancellation
by arbitrary nonzero elements of the quotient ring is used. -/
theorem units (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) (z : GaussianInt)
    (hz : ∃ w : GaussianInt, (p : GaussianInt) ∣ z * w - 1) :
    (p : GaussianInt) ∣ z ^ (p - 1) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := hz
  rw [← cl_eq, map_mul, map_one] at hw
  rw [← cl_eq, map_pow, map_one]
  calc
    cl p z ^ (p - 1) = cl p z ^ (p - 1) * (cl p z * cl p w) := by rw [hw, mul_one]
    _ = cl p z ^ p * cl p w := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le]
    _ = 1 := by rw [pow_one_mod h, hw]

end Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven1.Units
