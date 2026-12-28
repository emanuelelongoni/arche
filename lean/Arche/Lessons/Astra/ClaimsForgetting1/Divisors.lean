import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Divisors
noncomputable section

theorem certificate {n a b : ℕ} (hn : 1 ≤ n) (ha : a ∣ n) (hb : b ∣ n) :
    n / Nat.gcd a b = Nat.lcm (n/a) (n/b) := by
  let l := Nat.lcm (n/a) (n/b)
  have hl : l ∣ n := Nat.lcm_dvd (Nat.div_dvd_of_dvd ha) (Nat.div_dvd_of_dvd hb)
  have e : n / (n / l) = l := Nat.div_div_self hl (by omega)
  have al : n / l ∣ a := (Nat.div_dvd_div_iff_left hn ha (Nat.div_dvd_of_dvd hl)).mp
    (by rw [e]; exact Nat.dvd_lcm_left _ _)
  have bl : n / l ∣ b := (Nat.div_dvd_div_iff_left hn hb (Nat.div_dvd_of_dvd hl)).mp
    (by rw [e]; exact Nat.dvd_lcm_right _ _)
  apply Nat.dvd_antisymm
  · have t := Nat.div_dvd_div_left ((Nat.gcd_dvd_left a b).trans ha) (Nat.dvd_gcd al bl)
    rwa [e] at t
  exact Nat.lcm_dvd (Nat.div_dvd_div_left ha (Nat.gcd_dvd_left _ _))
    (Nat.div_dvd_div_left hb (Nat.gcd_dvd_right _ _))

end
end Arche.Lessons.Astra.ClaimsForgetting1.Divisors
