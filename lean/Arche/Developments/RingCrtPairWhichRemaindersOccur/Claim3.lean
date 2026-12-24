import Arche.Lessons.Rings.SeveralRemaindersImage

set_option autoImplicit false

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim3
open Arche.Rings.SeveralRemaindersImage

/-!
Certificate for the claim `m3` of `dev.ring.crt.pair.which-remainders-occur`, stated in the section
"When every pair occurs".

`x` has the remainder `r` modulo `I` if `x - r ∈ I`. As in the text, the theorem `ring.crt.image`
(`existsSolution`) is used twice: the pair `(1, 0)` occurs, so `1 = 1 - 0` is in `I + J` and
`I + J = R`; then every difference `r - s` is in `I + J`, so every pair occurs.

The ideals are left ideals. This covers two-sided ideals, for which the text states the claim.
-/

universe u

/-- If the pair `(1, 0)` occurs, then `I + J = R`. -/
theorem sum_eq_top {R : Type u} [Ring R] (I J : Ideal R) (h : ∃ x : R, x - 1 ∈ I ∧ x - 0 ∈ J) :
    I ⊔ J = ⊤ := by
  have one : (1 : R) - 0 ∈ I ⊔ J := (existsSolution I J 1 0).mp h
  rw [sub_zero] at one
  exact (Ideal.eq_top_iff_one _).mpr one

/-- If `I + J = R`, there is no condition left. -/
theorem every_pair {R : Type u} [Ring R] (I J : Ideal R) (h : I ⊔ J = ⊤) (r s : R) :
    ∃ x : R, x - r ∈ I ∧ x - s ∈ J :=
  (existsSolution I J r s).mpr (h ▸ Submodule.mem_top)

/-- The claim `m3`. -/
theorem certificate :
    (∀ (R : Type u) [Ring R] (I J : Ideal R), (∃ x : R, x - 1 ∈ I ∧ x - 0 ∈ J) →
      I ⊔ J = ⊤ ∧ ∀ r s : R, ∃ x : R, x - r ∈ I ∧ x - s ∈ J) ∧
    -- the moduli `8` and `15`
    (∀ r s : ℤ, 8 ∣ (-15 * r + 16 * s) - r ∧ 15 ∣ (-15 * r + 16 * s) - s) ∧
    (-15 * 3 + 16 * 7 : ℤ) = 67 ∧ (67 : ℤ) % 8 = 3 ∧ (67 : ℤ) % 15 = 7 := by
  refine ⟨fun R _ I J h => ?_, fun r s => ⟨⟨2 * (s - r), by ring⟩, ⟨s - r, by ring⟩⟩, by norm_num⟩
  have top := sum_eq_top I J h
  exact ⟨top, every_pair I J top⟩

end Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim3
