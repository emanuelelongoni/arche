import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody3.Clock

/-- The image consists precisely of residues whose least nonnegative
representatives are multiples of the gcd. -/
theorem certificate (N M : ℕ) (_hN : 1 ≤ N) (hM : 2 ≤ M) :
    let g := Nat.gcd N M
    (∀ x : ZMod M, (∃ s : ZMod M, N * s = x) ↔ g ∣ x.val) ∧
    (g = 1 → ∃! s : ZMod M, N * s = 1) ∧
    (g ≠ 1 → ¬ ∃ s : ZMod M, N * s = 1) := by
  intro g
  let : NeZero M := ⟨by omega⟩
  have image (x : ZMod M) : (∃ s : ZMod M, N * s = x) ↔ g ∣ x.val := by
    constructor
    · rintro ⟨s,rfl⟩
      have e : (N * s.val : ℕ) ≡ ((N : ZMod M) * s).val [MOD M] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp
      have r := e.of_dvd (Nat.gcd_dvd_right N M)
      exact Nat.modEq_zero_iff_dvd.mp (r.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left N M) _)))
    · rintro ⟨k,hk⟩
      have bez : (g : ZMod M) = N * (Nat.gcdA N M : ZMod M) := by
        have eq := congrArg (fun z : ℤ => (z : ZMod M)) (Nat.gcd_eq_gcd_ab N M)
        simpa [g] using eq
      refine ⟨(Nat.gcdA N M : ZMod M) * k, ?_⟩
      rw [← mul_assoc, ← bez, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  refine ⟨image, fun hg => ?_, fun hg hs => ?_⟩
  · obtain ⟨s,hs⟩ := (image 1).mpr (by simp [hg])
    have unit := (ZMod.isUnit_iff_coprime N M).mpr hg
    exact ⟨s,hs,fun t ht => unit.mul_left_cancel (ht.trans hs.symm)⟩
  · have h := (image 1).mp hs
    rw [ZMod.val_one'' (by omega), Nat.dvd_one] at h
    exact hg h

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody3.Clock
