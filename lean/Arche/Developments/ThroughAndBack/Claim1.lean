import Arche.Lessons.First.W3Natural.Groups
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.natural.preserves.through-and-back`, stated in the opening.
`C` is `ℤˣ`, the group of the two numbers `1` and `-1`. `S₃` is `Perm (Fin 3)`, and the exchange of the
first two things is `swap 0 1`. The sign is Mathlib's `Perm.sign`.
-/

open Equiv
open Arche.Lessons.First.W3Natural.Groups (s sign_s centre_S3)

/-- Claim `m1`. A term of type `G →* H` is a homomorphism. `s` and the sign `r` have the values that the
text names, `r ∘ s` is the identity, and the centres have two elements and one. -/
theorem certificate :
    ∃ (s : ℤˣ →* Perm (Fin 3)) (r : Perm (Fin 3) →* ℤˣ),
      s 1 = 1 ∧ s (-1) = swap 0 1 ∧
      (∀ p, r p = Perm.sign p) ∧ (∀ i j, i ≠ j → r (swap i j) = -1) ∧
      (∀ p, (¬ ∃ i j, i ≠ j ∧ p = swap i j) → r p = 1) ∧
      r.comp s = MonoidHom.id ℤˣ ∧
      Nat.card (Subgroup.center ℤˣ) = 2 ∧ Nat.card (Subgroup.center (Perm (Fin 3))) = 1 := by
  refine ⟨s, Perm.sign, rfl, rfl, fun _ => rfl, fun i j h => Perm.sign_swap h, by decide, sign_s, ?_, ?_⟩
  · have all : Subgroup.center ℤˣ = ⊤ :=
      eq_top_iff.mpr fun z _ => Subgroup.mem_center_iff.mpr fun g => mul_comm g z
    rw [all, Subgroup.card_top, Nat.card_eq_fintype_card]
    rfl
  · rw [Subgroup.card_eq_one]
    exact (Subgroup.eq_bot_iff_forall _).mpr centre_S3

end Arche.Developments.ThroughAndBack.Claim1
