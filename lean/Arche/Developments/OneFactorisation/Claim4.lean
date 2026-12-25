import Arche.Lessons.First.W8Division.Exponents

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim4

open Arche.Lessons.First.W8Division.Exponents (v v_isGreatest dvd_iff v_eq_zero v_add_aux)

/-!
Certificate for the claim `m4` of `dev.nt.division.exponents.one-factorisation`, stated in the
sections "A number is a list" and "Sums are harder".

`v p n` is the exponent of `p` in the integer `n`, the greatest `e` with `p ^ e ∣ n`.
-/

/-- The divisors of 360 between 2 and 180, by exponents. -/
theorem small_box (d : ℕ) : (2 ∣ d ∧ d ∣ 180) ↔
    d ∣ 360 ∧ ∀ p ∈ ({2, 3, 5} : Finset ℕ), v p 2 ≤ v p d ∧ v p d ≤ v p 180 := by
  have cast2 : 2 ∣ d ↔ (2 : ℤ) ∣ (d : ℤ) := by omega
  have cast180 : d ∣ 180 ↔ (d : ℤ) ∣ 180 := by exact_mod_cast Int.natCast_dvd_natCast.symm
  have cast360 : d ∣ 360 ↔ (d : ℤ) ∣ 360 := by exact_mod_cast Int.natCast_dvd_natCast.symm
  have hprime : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p.Prime := by decide
  constructor
  · rintro ⟨h1, h2⟩
    have hd : (d : ℤ) ≠ 0 := by rintro h; obtain rfl : d = 0 := by omega
                                simp at h2
    exact ⟨h2.trans (by norm_num), fun p hp =>
      ⟨(dvd_iff (by norm_num) hd).mp (cast2.mp h1) p (hprime p hp),
        (dvd_iff hd (by norm_num)).mp (cast180.mp h2) p (hprime p hp)⟩⟩
  · rintro ⟨h, hv⟩
    have hd : (d : ℤ) ≠ 0 := by rintro h0; obtain rfl : d = 0 := by omega
                                simp at h
    -- a prime other than 2, 3, 5 does not divide 360
    have hq : ∀ q : ℕ, q.Prime → q ∉ ({2, 3, 5} : Finset ℕ) → ¬ q ∣ 360 := fun q hq hn hdiv => by
      have : q ∈ Nat.primeFactorsList 360 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hq, hdiv⟩
      rw [show Nat.primeFactorsList 360 = [2, 2, 2, 3, 3, 5] by simp] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    rw [cast2, cast180, dvd_iff (by norm_num) hd, dvd_iff hd (by norm_num)]
    refine ⟨fun q hq' => ?_, fun q hq' => ?_⟩ <;> by_cases hmem : q ∈ ({2, 3, 5} : Finset ℕ)
    · exact (hv q hmem).1
    · rw [v_eq_zero hq'.one_lt fun h2 => hq q hq' hmem ?_]
      · exact Nat.zero_le _
      · exact (Int.natCast_dvd_natCast.mp (by exact_mod_cast h2 : (q : ℤ) ∣ (2 : ℕ))).trans
          (by norm_num)
    · exact (hv q hmem).2
    · rw [v_eq_zero hq'.one_lt fun h2 => hq q hq' hmem ((Int.natCast_dvd_natCast.mp h2).trans h)]
      exact Nat.zero_le _

/-- The claim `m4`. -/
theorem certificate :
    -- `v p n` is the largest `e` for which `p ^ e` divides `n`
    (∀ (p : ℕ) (n : ℤ), p.Prime → n ≠ 0 → IsGreatest {e : ℕ | (p : ℤ) ^ e ∣ n} (v p n)) ∧
    -- 360 has exactly 24 = 4 * 3 * 2 positive divisors, one for each choice of an exponent of 2
    -- from 0 to 3, of 3 from 0 to 2 and of 5 from 0 to 1
    ((Nat.divisors 360).card = 24 ∧ 24 = 4 * 3 * 2 ∧
      Nat.divisors 360 = (Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).image
        (fun e => 2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2)) ∧
    -- the greatest common divisor and the least common multiple of 18 and 20
    (Nat.gcd 18 20 = 2 ∧ Nat.lcm 18 20 = 180) ∧
    -- the numbers d with 2 | d | 180 are exactly the divisors of 360 whose exponents of 2, 3, 5 lie
    -- between those of 2 and of 180
    (∀ d : ℕ, (2 ∣ d ∧ d ∣ 180) ↔
      d ∣ 360 ∧ ∀ p ∈ ({2, 3, 5} : Finset ℕ), v p 2 ≤ v p d ∧ v p d ≤ v p 180) ∧
    -- if v_p(m) < v_p(n), then m + n ≠ 0 and v_p(m + n) = v_p(m)
    (∀ (p : ℕ) (m n : ℤ), p.Prime → m ≠ 0 → n ≠ 0 → v p m < v p n →
      m + n ≠ 0 ∧ v p (m + n) = v p m) ∧
    -- if v_p(m) = v_p(n), then m + n = 0 or v_p(m + n) >= v_p(m)
    (∀ (p : ℕ) (m n : ℤ), p.Prime → m ≠ 0 → n ≠ 0 → v p m = v p n →
      m + n = 0 ∨ v p m ≤ v p (m + n)) :=
  ⟨fun _ _ hp hn => v_isGreatest hp.one_lt hn,
    ⟨by decide +kernel, by norm_num, by decide +kernel⟩, ⟨by norm_num, by norm_num⟩, small_box,
    fun _ _ _ hp hm hn h => (v_add_aux hp.one_lt hm hn h.le).2 h,
    fun _ _ _ hp hm hn h => or_iff_not_imp_left.mpr (v_add_aux hp.one_lt hm hn h.le).1⟩

end Arche.Developments.OneFactorisation.Claim4
