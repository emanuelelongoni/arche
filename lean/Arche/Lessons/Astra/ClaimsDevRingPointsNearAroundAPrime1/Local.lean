import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingPointsNearAroundAPrime1.Local
open Localization

private theorem multiples (a b : ℤ) (ha : 0 < a) (r : ℤ) :
    a ∣ r * b ↔ a / (Int.gcd a b : ℤ) ∣ r := by
  let g : ℤ := Int.gcd a b
  have hg := Int.gcd_pos_of_ne_zero_left b ha.ne'
  have hn : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have h : a ∣ r * b ↔ a / g ∣ r * (b / g) := by
    conv_rhs => rw [← mul_dvd_mul_iff_right hn, mul_assoc]
    rw [
        show a / g * g = a from Int.ediv_mul_cancel (Int.gcd_dvd_left a b),
        show b / g * g = b from Int.ediv_mul_cancel (Int.gcd_dvd_right a b)]
  exact h.trans ⟨fun hd => Int.dvd_of_dvd_mul_left_of_gcd_one hd
    (Int.gcd_ediv_gcd_ediv_gcd hg), fun hd => dvd_mul_of_dvd_left hd _⟩

private theorem criterion (a b : ℤ) (ha : 0 < a) (p : ℕ)
    (P : Ideal ℤ) [P.IsPrime] (hP : P = Ideal.span {(p : ℤ)}) :
    (mk a 1 : Localization P.primeCompl) ∣ mk b 1 ↔ ¬ (p : ℤ) ∣ a / (Int.gcd a b : ℤ) := by
  have outside (z : ℤ) : z ∈ P.primeCompl ↔ ¬ (p : ℤ) ∣ z := by
    rw [Ideal.mem_primeCompl_iff, hP, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    induction y using Localization.induction_on with | _ y
    obtain ⟨c, s⟩ := y
    rw [mk_mul, one_mul, mk_eq_mk_iff, r_iff_exists] at hy
    obtain ⟨u, hu⟩ := hy
    have hd : a ∣ (u.val * s.val) * b := by
      refine ⟨u.val * c, ?_⟩
      change u.val * (s.val * b) = u.val * ((1 : P.primeCompl).val * (a * c)) at hu
      rw [Submonoid.coe_one, one_mul] at hu
      linear_combination hu
    exact fun h => (outside _).mp (P.primeCompl.mul_mem u.property s.property)
      (h.trans ((multiples a b ha _).mp hd))
  · intro h
    let s : P.primeCompl := ⟨_, (outside _).mpr h⟩
    obtain ⟨c, hc⟩ := (multiples a b ha s.val).mpr (dvd_refl _)
    refine ⟨mk c s, ?_⟩
    rw [mk_mul, one_mul, mk_eq_mk_iff, r_iff_exists]
    exact ⟨1, by simpa using hc⟩

theorem certificate (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (∀ r : ℤ, a ∣ r * b ↔ a / (Int.gcd a b : ℤ) ∣ r) ∧
    ∀ p : ℕ, p.Prime → (Ideal.span {(p : ℤ)}).IsPrime ∧
      ∀ (P : Ideal ℤ) [P.IsPrime], P = Ideal.span {(p : ℤ)} →
        ((mk a 1 : Localization P.primeCompl) ∣ mk b 1 ∨
          (mk b 1 : Localization P.primeCompl) ∣ mk a 1) ∧
        ((mk a 1 : Localization P.primeCompl) ∣ mk b 1 ↔
          ¬ (p : ℤ) ∣ a / (Int.gcd a b : ℤ)) := by
  refine ⟨multiples a b ha, fun p hp => ⟨?_, fun P _ hP => ⟨?_, criterion a b ha p P hP⟩⟩⟩
  · exact (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  · rw [criterion a b ha p P hP, criterion b a hb p P hP, Int.gcd_comm b a]
    by_contra! h
    have hd := Int.dvd_coe_gcd h.1 h.2
    rw [Int.gcd_ediv_gcd_ediv_gcd (Int.gcd_pos_of_ne_zero_left b ha.ne')] at hd
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hd)

end Arche.Lessons.Astra.ClaimsDevRingPointsNearAroundAPrime1.Local
