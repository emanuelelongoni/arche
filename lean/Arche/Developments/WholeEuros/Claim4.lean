import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false

namespace Arche.Developments.WholeEuros.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.universal.unique.whole-euros`, the problem "Without looking
inside". The commutative groups `B` of the hypothesis are those of the universe of `Q`; so nothing is
asked about larger ones.
-/

universe u v

/-- The claim `m4`, with the proof of the reading: the projection `Q → Q/M`, for the image `M` of `p`,
and the homomorphism that sends everything to the neutral element agree after `p`, so they are equal. -/
theorem certificate (H : Type u) [Group H] (Q : Type v) [CommGroup Q] (p : H →* Q)
    (best : ∀ (B : Type v) [CommGroup B] (f : H →* B), ∃! h : Q →* B, f = h.comp p) :
    Function.Surjective p := by
  have after : (1 : H →* Q ⧸ p.range) = (QuotientGroup.mk' p.range).comp p := by
    ext x
    exact ((QuotientGroup.eq_one_iff (N := p.range) (p x)).2 ⟨x, rfl⟩).symm
  have equal : QuotientGroup.mk' p.range = 1 := (best _ 1).unique after rfl
  intro q
  exact (QuotientGroup.eq_one_iff (N := p.range) q).1 (DFunLike.congr_fun equal q)

end Arche.Developments.WholeEuros.Claim4
