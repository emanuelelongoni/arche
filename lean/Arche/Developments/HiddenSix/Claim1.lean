import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.content.descend.hidden-six`, stated in the opening.
-/

open Polynomial

/-- All coefficients of the rational polynomial `h` are whole numbers. -/
def Whole (h : ℚ[X]) : Prop := ∀ n, ∃ z : ℤ, h.coeff n = z

/-- A rational polynomial has whole coefficients exactly when it comes from an integer polynomial. -/
theorem whole_iff (h : ℚ[X]) : Whole h ↔ h ∈ lifts (algebraMap ℤ ℚ) := by
  rw [lifts_iff_coeff_lifts]
  exact forall_congr' fun n => ⟨fun ⟨z, e⟩ => ⟨z, e.symm⟩, fun ⟨z, e⟩ => ⟨z, e.symm⟩⟩

/-- A primitive factor hides no fractions. -/
theorem descend {g : ℤ[X]} (hg : g.IsPrimitive) {h : ℚ[X]}
    (w : Whole (g.map (algebraMap ℤ ℚ) * h)) : Whole h := by
  rw [whole_iff] at w ⊢
  exact hg.map_mul_mem_lifts_iff.1 w

/-- The polynomial `3X + 2` is primitive. -/
theorem primitive_three_two : (C 3 * X + C 2 : ℤ[X]).IsPrimitive := by
  intro r hr
  have h := (C_dvd_iff_dvd_coeff _ _).1 hr
  have h0 : r ∣ 2 := by simpa using h 0
  have h1 : r ∣ 3 := by simpa [coeff_C] using h 1
  exact isUnit_of_dvd_one (by simpa using dvd_sub h1 h0)

/-- Let `h` be a polynomial with rational coefficients, of any degree. If `h (X/2 + 1/3)` has whole
coefficients, then every coefficient of `h` is a whole multiple of `6`. The converse holds too. -/
theorem certificate (h : ℚ[X]) :
    Whole (h * (C (1 / 2) * X + C (1 / 3))) ↔ ∀ n, ∃ z : ℤ, h.coeff n = 6 * z := by
  have e : h * (C (1 / 2) * X + C (1 / 3)) =
      (C 3 * X + C 2 : ℤ[X]).map (algebraMap ℤ ℚ) * (C (1 / 6) * h) := by
    have e1 : (C (1 / 2) : ℚ[X]) = C 3 * C (1 / 6) := by rw [← C_mul]; norm_num
    have e2 : (C (1 / 3) : ℚ[X]) = C 2 * C (1 / 6) := by rw [← C_mul]; norm_num
    have e3 : (C 3 * X + C 2 : ℤ[X]).map (algebraMap ℤ ℚ) = C 3 * X + C 2 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, map_X, Polynomial.map_ofNat, map_ofNat]
    rw [e1, e2, e3]
    ring
  rw [e]
  constructor
  · intro w n
    obtain ⟨z, hz⟩ := descend primitive_three_two w n
    rw [coeff_C_mul] at hz
    exact ⟨z, by linarith⟩
  · intro w
    rw [whole_iff]
    refine mul_mem ⟨_, rfl⟩ ((whole_iff _).1 fun n => ?_)
    obtain ⟨z, hz⟩ := w n
    exact ⟨z, by rw [coeff_C_mul, hz]; ring⟩

end Arche.Developments.HiddenSix.Claim1
