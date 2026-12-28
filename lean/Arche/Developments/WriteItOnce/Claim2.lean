import Mathlib.Data.Int.GCD
import Mathlib.Data.PNat.Prime
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Developments.WriteItOnce.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.universal.initial.write-it-once`, stated in the section "The
last one". `ℕ+` are the positive integers. `IsGreatest S d` says that `d` lies in `S` and that no
element of `S` is larger, for the order by size.
-/

/-- The claim `m2`. The first part says that there is a greatest common divisor, the second that the
one that is the greatest by size is a common divisor that all the others divide, and that it is
`m x + n y` for some integers `m` and `n`. -/
theorem certificate (x y : ℕ+) :
    (∃ d, IsGreatest {c : ℕ+ | c ∣ x ∧ c ∣ y} d) ∧
    ∀ d, IsGreatest {c : ℕ+ | c ∣ x ∧ c ∣ y} d →
      (d ∣ x ∧ d ∣ y) ∧ (∀ c : ℕ+, c ∣ x → c ∣ y → c ∣ d) ∧
      ∃ m n : ℤ, (d : ℤ) = m * x + n * y := by
  have gcd : IsGreatest {c : ℕ+ | c ∣ x ∧ c ∣ y} (PNat.gcd x y) :=
    ⟨⟨PNat.gcd_dvd_left x y, PNat.gcd_dvd_right x y⟩,
      fun _ hc => PNat.le_of_dvd (PNat.dvd_gcd hc.1 hc.2)⟩
  refine ⟨⟨_, gcd⟩, fun d hd => ⟨hd.1, fun c hx hy => ?_, ?_⟩⟩
  · rw [hd.unique gcd]
    exact PNat.dvd_gcd hx hy
  · refine ⟨Nat.gcdA x y, Nat.gcdB x y, ?_⟩
    rw [hd.unique gcd, mul_comm _ (x : ℤ), mul_comm _ (y : ℤ)]
    exact Nat.gcd_eq_gcd_ab x y

end Arche.Developments.WriteItOnce.Claim2
