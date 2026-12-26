import Mathlib

/-! The integer weights and rational corrections in "Many sheets". -/
namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Sheets

variable {m : ℕ}

/-- The powers have no common prime divisor, so Bézout supplies the weights. -/
private theorem weights (n : Fin m → ℕ) (h : ¬∃ p : ℕ, p.Prime ∧ ∀ k, p ∣ n k) (N : ℕ) :
    ∃ w : Fin m → ℤ, ∑ k, (n k : ℤ) ^ N * w k = 1 := by
  let f (k : Fin m) : ℤ := (n k : ℤ) ^ N
  have ha : (Finset.univ.gcd f).natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    refine h ⟨p, hp, fun k => hp.dvd_of_dvd_pow (n := N) ?_⟩
    have d : Finset.univ.gcd f ∣ f k := Finset.gcd_dvd (Finset.mem_univ k)
    simpa [f, Int.natAbs_pow] using hd.trans (Int.natAbs_dvd_natAbs.mpr d)
  obtain ⟨w, hw⟩ := Finset.univ.gcd_eq_sum_mul f
  refine ⟨w, hw.symm.trans ?_⟩
  have eq := congrArg (Nat.cast : ℕ → ℤ) ha
  rwa [Int.natCast_natAbs, Int.abs_eq_normalize, Finset.normalize_gcd, Nat.cast_one] at eq

private theorem clear_den (q : ℚ) (d : ℕ) (hd : 0 < d) :
    q.den ∣ d ↔ ∃ z : ℤ, q * d = z := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨q.num * k, ?_⟩
    rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    rfl
  · rintro ⟨z, hz⟩
    have hq : q = Rat.divInt z d := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by positivity)]
      exact hz
    rw [hq]
    exact Int.ofNat_dvd.mp (Rat.den_dvd z d)

/-- Each denominator divides a power of its sheet number, and all differences agree. -/
theorem certificate (n : Fin m → ℕ) (hn : ∀ i, 0 < n i)
    (h : ¬∃ p : ℕ, p.Prime ∧ ∀ i, p ∣ n i) (s : Fin m → Fin m → ℚ)
    (hs : ∀ i j, ∃ e : ℕ, (s i j).den ∣ (n i * n j) ^ e)
    (hc : ∀ i j k, s i j + s j k = s i k) :
    ∃ g : Fin m → ℚ, (∀ i, ∃ e : ℕ, (g i).den ∣ n i ^ e) ∧
      ∀ i j, s i j = g j - g i := by
  choose e he using hs
  let N := Finset.univ.sup fun t : Fin m × Fin m => e t.1 t.2
  have hN (k i : Fin m) : e k i ≤ N :=
    Finset.le_sup (f := fun t : Fin m × Fin m => e t.1 t.2) (Finset.mem_univ (k, i))
  have clear (k i : Fin m) : ∃ z : ℤ, s k i * ((n k : ℚ) ^ N * (n i : ℚ) ^ N) = z := by
    have d := (he k i).trans (pow_dvd_pow _ (hN k i))
    have q := (clear_den _ _ (pow_pos (mul_pos (hn k) (hn i)) N)).mp d
    simpa only [Nat.cast_pow, Nat.cast_mul, mul_pow] using q
  choose z hz using clear
  obtain ⟨w, hw⟩ := weights n h N
  let a (k : Fin m) : ℚ := (n k : ℚ) ^ N * (w k : ℚ)
  have ha : ∑ k, a k = 1 := by
    dsimp [a]
    exact_mod_cast hw
  refine ⟨fun i => ∑ k, a k * s k i, fun i => ⟨N, ?_⟩, fun i j => ?_⟩
  · apply (clear_den _ _ (pow_pos (hn i) N)).mpr
    refine ⟨∑ k, w k * z k i, ?_⟩
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, ← hz, Nat.cast_pow]
    unfold a
    ring
  · rw [← Finset.sum_sub_distrib, ← one_mul (s i j), ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← hc k i j]
    ring

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Sheets
