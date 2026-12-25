import Arche.Developments.StrokesAndDigits.Claim2

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.logic.objects.univalence.strokes-and-digits`, the parts 1, 2
and 3 of "The whole proof". The first theorem uses only the rule J, for the type `A ≐ B` of
`logic.typed.paths`; the others are about a univalent universe, as in `Claim2`.
-/

namespace Arche.Developments.StrokesAndDigits.Claim5
open Arche.Lessons.First.W1Types Paths
open Univalence (Eqv Op Reading)

universe u v w t

/-- The proof of the page: by the rule J it is enough to look at `refl_A`, and there it is the
assumption. The equations are types here, and `n` is an element of `∏ a, (m (e, a) = a)`. -/
noncomputable def neutral {A B : Type u} (p : A ≐ B) : ∀ (m : Op A) (e : A),
    (∀ a, m (e, a) ≐ a) → ∀ b, transport Op p m (transport (fun X => X) p e, b) ≐ b :=
  J (C := fun A _ p => ∀ (m : Op A) (e : A), (∀ a, m (e, a) ≐ a) →
    ∀ b, transport Op p m (transport (fun X => X) p e, b) ≐ b) (fun _ _ _ n => n) p

/-- The claim `m5`. -/
theorem certificate :
    -- a neutral element `e` on the left is carried to `p_* e`, by the rule J alone
    Nonempty (∀ (A B : Type u) (p : A ≐ B) (m : Op A) (e : A), (∀ a, m (e, a) ≐ a) →
      ∀ b, transport Op p m (transport (fun X => X) p e, b) ≐ b) ∧
    ∀ R : Reading.{u, v, w, t},
      -- the same in a universe that may be univalent
      (∀ (A B : R.U) (p : R.Id A B) (m : Op (R.El A)) (e : R.El A), (∀ a, m (e, a) = a) →
        ∀ b, R.tr (R.opFam R.elFam) p m (R.tr R.elFam p e, b) = b) ∧
      -- to `refl_A` belongs the function that does nothing
      (∀ (A : R.U) (a : R.El A), (R.eqv (R.refl A)).f a = a) ∧
      -- if the universe is univalent, the proofs of `A = B` correspond exactly to the equivalences
      (R.Univalent → ∀ A B : R.U, Function.Bijective (R.eqv (A := A) (B := B))) ∧
      -- univalence and "any two proofs of an equation are equal" contradict each other, if the
      -- universe contains a type with exactly two elements
      (R.Univalent → (∃ two : R.U, Nonempty (Bool ≃ R.El two)) →
        ¬ ∀ (A B : R.U) (p q : R.Id A B), p = q) := by
  refine ⟨⟨fun _ _ p => neutral p⟩, fun R => ⟨fun A B p m e he b => ?_, fun A a => ?_,
    fun ua A B => ?_, fun ua ⟨two, ⟨b⟩⟩ one => ?_⟩⟩
  · -- `b` is `p_* a` for some `a`, and `p_* (m (e, a)) = p_* a`
    obtain ⟨a, rfl⟩ : ∃ a, R.tr R.elFam p a = b :=
      ⟨_, by rw [← R.eqv_f]; exact (R.eqv p).fh b⟩
    rw [Reading.step2, he]
  · rw [R.eqv_f, R.tr_refl]
  · obtain ⟨⟨g, hg⟩, h, hh⟩ := ua A B
    exact ⟨Function.LeftInverse.injective hg, Function.RightInverse.surjective hh⟩
  · obtain ⟨p, _, hp⟩ := Reading.step3 ua two b
    exact hp (one _ _ _ _)

end Arche.Developments.StrokesAndDigits.Claim5
