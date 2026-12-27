import Arche.Lessons.Next.N1Gaussian.Power

namespace Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven1.Powers

open Arche.Lessons.Next.N1Gaussian.Worlds
open Arche.Lessons.Next.N1Gaussian.Power

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem twice (r : R 7) : r ^ 49 = r := by
  obtain ⟨x,y,rfl⟩ := exists_el r
  rw [show 49 = 7 * 7 by decide, pow_mul, pow_three_mod (by decide),
    pow_three_mod (by decide), neg_neg]

theorem examples :
    (⟨2,1⟩ : G) ^ 7 = ⟨-278,-29⟩ ∧
    (7 : G) ∣ (⟨2,1⟩ : G) ^ 7 - ⟨2,-1⟩ ∧
    (7 : G) ∣ (⟨1,3⟩ : G) ^ 7 - ⟨1,-3⟩ ∧
    (7 : G) ∣ (⟨3,2⟩ : G) ^ 100 - ⟨0,1⟩ ∧
    (∀ z : G, (7 : G) ∣ z ^ 49 - z) ∧
    (5 : G) ∣ (⟨2,1⟩ : G) ^ 5 - ⟨2,1⟩ := by
  refine ⟨power.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [power.2.2.1]
    exact power.2.2.2
  · exact ((power.1 7).2 (by decide) ⟨1,3⟩).1
  · have h : cl 7 ((⟨3,2⟩ : G)^4) = cl 7 ⟨0,1⟩ :=
      (cl_eq _ _).mpr ⟨⟨-17,17⟩,by decide⟩
    rw [map_pow] at h
    have eq : cl 7 ((⟨3,2⟩ : G)^100) = cl 7 ⟨0,1⟩ := by
      rw [map_pow, show 100 = 49 * 2 + 2 by decide, pow_add, pow_mul, twice, ← pow_add]
      exact h
    exact (cl_eq _ _).mp eq
  · intro z
    exact (cl_eq (p := 7) _ _).mp (by rw [map_pow, twice])
  · rw [power.2.1.1]
    exact power.2.1.2

end Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven1.Powers
