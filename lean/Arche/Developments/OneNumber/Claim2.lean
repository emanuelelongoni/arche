import Arche.Developments.OneNumber.Claim1

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in the pause
"Can one hide three numbers in one?". `cantor` is the pairing `c` by diagonals. A triple `(a, b, e)` is
written `t` with `t.1 = a`, `t.2.1 = b`, `t.2.2 = e`.
-/

open Arche.Lessons.Category.PairingSchemes (cantor cantorScheme)
open Arche.Developments.OneNumber.Claim1 (cantor_inj)

/-- `(a, b, e) ↦ c(c(a, b), e)`. -/
def firstTwo (t : ℕ × ℕ × ℕ) : ℕ := cantor (cantor t.1 t.2.1) t.2.2

/-- `(a, b, e) ↦ c(a, c(b, e))`. -/
def lastTwo (t : ℕ × ℕ × ℕ) : ℕ := cantor t.1 (cantor t.2.1 t.2.2)

/-- The claim `m2`. The two functions differ, for instance at `(1, 0, 0)`. -/
theorem certificate :
    Function.Bijective firstTwo ∧ Function.Bijective lastTwo ∧ firstTwo ≠ lastTwo ∧
    (firstTwo (1, 0, 0) = 5 ∧ lastTwo (1, 0, 0) = 2) := by
  have onto (N : ℕ) : ∃ m n, cantor m n = N :=
    let ⟨p, hp, _⟩ := cantorScheme.2.2.1 N
    ⟨p.1, p.2, hp⟩
  refine ⟨⟨?_, fun N => ?_⟩, ⟨?_, fun N => ?_⟩, fun h => ?_, by decide, by decide⟩
  · rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ h
    obtain ⟨h1, rfl⟩ := cantor_inj h
    obtain ⟨rfl, rfl⟩ := cantor_inj h1
    rfl
  · obtain ⟨k, e, rfl⟩ := onto N
    obtain ⟨a, b, rfl⟩ := onto k
    exact ⟨(a, b, e), rfl⟩
  · rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ h
    obtain ⟨rfl, h1⟩ := cantor_inj h
    obtain ⟨rfl, rfl⟩ := cantor_inj h1
    rfl
  · obtain ⟨a, k, rfl⟩ := onto N
    obtain ⟨b, e, rfl⟩ := onto k
    exact ⟨(a, b, e), rfl⟩
  · exact absurd (congrFun h (1, 0, 0)) (by decide)

end Arche.Developments.OneNumber.Claim2
