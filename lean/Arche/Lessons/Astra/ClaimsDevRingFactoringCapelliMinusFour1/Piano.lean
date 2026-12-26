import Arche.Lessons.Next.N1Factoring.Capelli

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Piano

open Polynomial Arche.Lessons.Next.N1Factoring.Capelli

theorem irreducible_two {m : ℕ} (hm : 1 ≤ m) : Irreducible (X^m - C (2 : ℚ)) := by
  apply (capelli_iff _ hm).mpr
  constructor
  · rintro p hp _ ⟨q,hq⟩
    exact hp.not_dvd_one (dvd_exponent (m := 1) (by rwa [pow_one] : (2:ℚ)^1 = q^p))
  · rintro _ ⟨b,hb⟩
    nlinarith [show 0 ≤ b^4 by positivity]

/-- Raising the ratio to the mth power gives the valuation test for rationality. -/
theorem pure {m : ℕ} {s : ℝ} (h : s^m = 2) (k : ℕ) :
    (∃ q : ℚ, (q : ℝ) = s^k) ↔ m ∣ k := by
  constructor
  · rintro ⟨q,hq⟩
    refine dvd_exponent (b := q) ?_
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_pow,Rat.cast_pow,hq,← pow_mul,mul_comm k, pow_mul,h]
    norm_num
  · rintro ⟨d,rfl⟩
    exact ⟨2^d, by rw [pow_mul,h]; norm_num⟩

theorem pure_int {m : ℕ} {s : ℝ} (h : s^m = 2) (k : ℤ) :
    (∃ q : ℚ, (q : ℝ) = s^k) ↔ (m : ℤ) ∣ k := by
  constructor
  · rintro ⟨q,hq⟩
    cases k with
    | ofNat k =>
      apply Int.natCast_dvd_natCast.mpr
      exact (pure h k).mp ⟨q,by simpa using hq⟩
    | negSucc k =>
      change (m : ℤ) ∣ -((k+1 : ℕ) : ℤ)
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact (pure h _).mp ⟨q⁻¹,by rw [Rat.cast_inv,hq,zpow_negSucc,inv_inv]⟩
  · rintro ⟨d,rfl⟩
    exact ⟨2^d, by rw [zpow_mul,zpow_natCast,h]; norm_num⟩

theorem independent {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (h : s^m = 2) :
    LinearIndependent ℚ (fun i : Fin m => s^(i : ℕ)) := by
  have he : aeval s (X^m - C (2 : ℚ)) = 0 := by simp [h]
  have e := minpoly.eq_of_irreducible_of_monic (irreducible_two hm) he
    (monic_X_pow_sub_C _ (by omega))
  have hd : (minpoly ℚ s).natDegree = m := by rw [← e,natDegree_X_pow_sub_C]
  exact hd ▸ (linearIndependent_pow (K := ℚ) s)

theorem certificate :
    (∀ m : ℕ, 1 ≤ m → Irreducible (X^m - C (2 : ℚ))) ∧
    (∀ s : ℝ, 0 < s → s^12 = 2 →
      (∀ k : ℕ, (∃ q : ℚ, (q : ℝ) = s^k) ↔ 12 ∣ k) ∧
      (∀ k : ℤ, (∃ q : ℚ, (q : ℝ) = s^k) ↔ 12 ∣ k) ∧
      LinearIndependent ℚ (fun i : Fin 12 => s^(i : ℕ))) ∧
    (∀ (m : ℕ) (s : ℝ), 1 ≤ m → 0 < s → s^m = 2 →
      ∀ k : ℕ, 0 < k → k < m → ¬ ∃ q : ℚ, (q : ℝ) = s^k) := by
  refine ⟨fun _ => irreducible_two,fun s _ h => ⟨pure h,?_,independent (by decide) h⟩,?_⟩
  · simpa using pure_int h
  · intro m s _ _ h k hk hkm hr
    exact hkm.not_ge (Nat.le_of_dvd hk ((pure h k).mp hr))

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Piano
