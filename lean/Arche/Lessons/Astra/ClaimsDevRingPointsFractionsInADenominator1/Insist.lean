import Arche.Lessons.Astra.ClaimsDevRingPointsFractionsInADenominator1.Arithmetic
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingPointsFractionsInADenominator1.Insist

lemma iso (n m : ℕ) (s : ℤ) (hm : m ∣ n) (cop : Nat.Coprime m s.natAbs)
    (k : ℕ) (div : n ∣ m*s.natAbs^k) :
    Nonempty (Localization.Away (s : ZMod n) ≃+* ZMod m) := by
  let _ : Algebra (ZMod n) (ZMod m) := (ZMod.castHom hm (ZMod m)).toAlgebra
  have loc : IsLocalization.Away (s : ZMod n) (ZMod m) := by
    apply IsLocalization.Away.mk
    · rw [map_intCast]
      have u := (ZMod.isUnit_iff_coprime s.natAbs m).mpr cop.symm
      rcases Int.natAbs_eq s with h|h
      · rw [h, Int.cast_natCast]; exact u
      · rw [h, Int.cast_neg,Int.cast_natCast]
        exact u.neg
    · intro y
      obtain ⟨x,rfl⟩ := ZMod.intCast_surjective y
      exact ⟨0,x,by simp⟩
    · intro a b h
      obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
      rw [map_intCast,map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at h
      refine ⟨k,?_⟩
      rw [← Int.cast_pow, ← Int.cast_mul, ← Int.cast_mul,ZMod.intCast_eq_intCast_iff_dvd_sub,← mul_sub]
      have d : (n:ℤ) ∣ (m:ℤ)*s^k := Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_mul,Int.natAbs_pow] using div)
      rw [mul_comm] at d
      exact d.trans (mul_dvd_mul_left _ h)
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers (s:ZMod n))
    (Localization.Away (s : ZMod n)) (ZMod m)).toRingEquiv⟩

theorem certificate (n m : ℕ) (s : ℤ) (hn : 1 ≤ n)
    (h : IsGreatest {d : ℕ | d ∣ n ∧ Nat.Coprime d s.natAbs} m) :
    (∀ x : ℤ, algebraMap (ZMod n) (Localization.Away (s:ZMod n)) x = 0 ↔ (m:ℤ) ∣ x) ∧
    Nonempty (Localization.Away (s:ZMod n) ≃+* ZMod m) ∧
    (∀ p : ℕ, p.Prime → p ∣ n → (p ∣ m ↔ ¬ (p:ℤ) ∣ s)) := by
  obtain ⟨⟨k,hk⟩,pr⟩ := Arithmetic.arithmetic n m s hn h
  obtain ⟨e⟩ := iso n m s h.1.1 h.1.2 k hk
  refine ⟨fun x => ?_,⟨e⟩,pr⟩
  rw [← e.injective.eq_iff,map_zero,map_intCast,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]

example : Nonempty (Localization.Away ((-2:ℤ) : ZMod 12) ≃+* ZMod 3) :=
  iso 12 3 (-2) (by decide) (by decide) 2 (by decide)

end Arche.Lessons.Astra.ClaimsDevRingPointsFractionsInADenominator1.Insist
