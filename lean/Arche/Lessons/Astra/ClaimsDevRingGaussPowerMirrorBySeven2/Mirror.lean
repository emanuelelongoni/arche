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

def Stays (z : G) := (7 : G) ∣ z ^ 7 - z

theorem fixed_iff (z : G) : Stays z ↔ (7 : ℤ) ∣ z.im := by
  obtain ⟨x,y⟩ := z
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd y 7
  change ((y : ZMod 7) = 0 ↔ (7 : ℤ) ∣ y) at h
  unfold Stays
  change (↑(7 : ℕ) : G) ∣ _ ↔ (7 : ℤ) ∣ y
  rw [← cl_eq, map_pow, cl_mk, pow_three_mod (p := 7) (by decide), el_inj, ← h]
  exact and_iff_right rfl |>.trans ((by decide : ∀ t : ZMod 7, -t = t ↔ t = 0) _)

theorem who_stays :
    Stays ⟨4,0⟩ ∧ ¬ Stays ⟨0,3⟩ ∧ ¬ Stays ⟨2,5⟩ ∧ Stays ⟨6,7⟩ ∧ Stays ⟨0,14⟩ := by
  simp only [fixed_iff]
  decide

theorem where_fermat_stops :
    (∀ z : G, (7 : G) ∣ (z + 1)^7 - (z^7 + 1)) ∧
    (∀ z : G, Stays z → Stays (z + 1)) ∧
    (∀ n : ℕ, Stays n) ∧
    (∀ n : ℕ, (n : G) ≠ ⟨0,1⟩ ∧ (n : G) ≠ ⟨2,1⟩) ∧
    (⟨0,1⟩ : G)^7 = -⟨0,1⟩ ∧ ¬ Stays ⟨0,1⟩ ∧ ¬ (∀ z, Stays z) := by
  have bad : ¬ Stays ⟨0,1⟩ := by rw [fixed_iff]; decide
  refine ⟨?_, ?_, ?_, ?_, by decide, bad, fun h => bad (h _)⟩
  · intro z
    change (↑(7 : ℕ) : G) ∣ _
    rw [← cl_eq, map_pow, map_add, map_add, map_pow, map_one, add_pow_char, one_pow]
  · intro z
    simp [fixed_iff]
  · intro n
    simp [fixed_iff]
  · intro n
    constructor <;> intro h <;> have e := congrArg (fun x : G => x.im) h <;> simp at e

end Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven2.Mirror
