import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Ratio

/-- With g = gcd(u,v), the quadratic relation gives ug ∣ v².
Bézout then gives ug ∣ vg, proving integrality of the ratio. -/
theorem ratio (u v t n : ℤ) (hu : u ≠ 0) (_hv : v ≠ 0)
    (h : v^2 - t*u*v + n*u^2 = 0) : ∃ r : ℤ, v = r*u := by
  let g := (Int.gcd u v : ℤ)
  have gu : g ∣ u := Int.gcd_dvd_left u v
  have gv : g ∣ v := Int.gcd_dvd_right u v
  have gn : g ≠ 0 := by
    rintro e
    exact hu (zero_dvd_iff.mp (e ▸ gu))
  have sqv : u*g ∣ v^2 := by
    rw [show v^2 = u*(t*v-n*u) by linarith]
    exact mul_dvd_mul_left u (dvd_sub (dvd_mul_of_dvd_right gv t) (dvd_mul_of_dvd_right gu n))
  have prod : u*g ∣ v*g := by
    have eq : g = u * Int.gcdA u v + v * Int.gcdB u v := Int.gcd_eq_gcd_ab u v
    rw [show v*g = u*v*Int.gcdA u v + v^2*Int.gcdB u v by rw [eq]; ring]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul_left u gv) _)
      (dvd_mul_of_dvd_left sqv _)
  obtain ⟨r,hr⟩ := Int.dvd_of_mul_dvd_mul_right gn prod
  exact ⟨r,hr.trans (mul_comm _ _)⟩

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Ratio
