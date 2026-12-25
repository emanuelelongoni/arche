import Arche.Lessons.First.W2Sequences.Ends

set_option autoImplicit false

namespace Arche.Developments.TwiceOnFourHours.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.sequences.ends.twice-on-four-hours`, stated in the sections
"A zero at the end" and "Every map has two shadows".

`ExactAt f g` says that the image of `f` is the kernel of `g`. `fromZero R A` is the map `0 → A` and
`toZero R A` is the map `A → 0`. The ring `R` need not be commutative.
-/

open Function Arche.Lessons.First.W2Sequences.Ends

section
variable {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The image has `|A| : |ker f|` elements. -/
theorem card_image (f : A →ₗ[R] B) :
    Nat.card A = Nat.card (LinearMap.range f) * Nat.card (LinearMap.ker f) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f), Nat.mul_comm,
    Nat.card_congr f.quotKerEquivRange.toEquiv]

/-- For a map from a finite module to itself, kernel and cokernel have equally many elements. -/
theorem card_ker_eq [Finite A] (f : A →ₗ[R] A) :
    Nat.card (LinearMap.ker f) = Nat.card (A ⧸ LinearMap.range f) := by
  have h1 := card_image f
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range f), Nat.mul_comm] at h1
  rw [Nat.mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm

end

/-- The claim `m2`. -/
theorem certificate (R A B : Type*) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] :
    -- what a zero says
    (∀ f : A →ₗ[R] B,
      (ExactAt (fromZero R A) f ↔ Injective f) ∧
      (ExactAt f (toZero R B) ↔ Surjective f) ∧
      ((ExactAt (fromZero R A) f ∧ ExactAt f (toZero R B)) ↔ Bijective f)) ∧
    (ExactAt (fromZero R A) (toZero R A) ↔ ∀ a : A, a = 0) ∧
    -- `0 → ker f → A → B → B/f(A) → 0` is exact at all four places
    (∀ f : A →ₗ[R] B,
      ExactAt (fromZero R (LinearMap.ker f)) (LinearMap.ker f).subtype ∧
      ExactAt (LinearMap.ker f).subtype f ∧
      ExactAt f (LinearMap.range f).mkQ ∧
      ExactAt (LinearMap.range f).mkQ (toZero R (B ⧸ LinearMap.range f))) ∧
    -- the cokernel has only the element `0` exactly when `f` is surjective
    (∀ f : A →ₗ[R] B, Subsingleton (B ⧸ LinearMap.range f) ↔ Surjective f) ∧
    -- a finite module `A` and a linear map from it to itself
    (Finite A → ∀ f : A →ₗ[R] A,
      Nat.card A = Nat.card (LinearMap.range f) * Nat.card (LinearMap.ker f) ∧
      Nat.card (LinearMap.ker f) = Nat.card (A ⧸ LinearMap.range f)) := by
  refine ⟨fun f => ⟨exact_left f, exact_right f, ?_⟩, exact_zero, kernel_cokernel, fun f => ?_,
    fun _ f => ⟨card_image f, card_ker_eq f⟩⟩
  · rw [exact_left, exact_right]; exact Iff.rfl
  · rw [← LinearMap.range_eq_top]
    exact Submodule.Quotient.subsingleton_iff

end Arche.Developments.TwiceOnFourHours.Claim2
