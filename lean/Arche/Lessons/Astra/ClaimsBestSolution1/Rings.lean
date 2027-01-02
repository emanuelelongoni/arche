import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Rings
noncomputable section

variable {R : Type*} [Ring R]

theorem inverse (a b c : R) (h : c * (1 - a*b) = 1) (k : (1 - a*b) * c = 1) :
    (1 + b*c*a) * (1 - b*a) = 1 ∧ (1 - b*a) * (1 + b*c*a) = 1 := by
  constructor
  · linear_combination (norm := noncomm_ring) b * h * a
  · linear_combination (norm := noncomm_ring) b * k * a

/-- Two marked copies of the integers already obstruct universality. -/
theorem decided [Nontrivial R] [NoZeroDivisors R] (x y : R) (h : x*y = 0) :
    ∃ a b : ℤ, a*b = 0 ∧ ¬ ∃ f : R →+* ℤ, f x = a ∧ f y = b := by
  rcases mul_eq_zero.mp h with e | e
  · exact ⟨1,0,by simp,by simp [e]⟩
  · exact ⟨0,1,by simp,by simp [e]⟩

theorem half :
    ∃ π : ZMod 12 →+* ZMod 3, (2:ZMod 3)*2 = 1 ∧
      ∀ (f : ZMod 12 →+* R), (∃ h : R, 2*h = 1) →
        ∃! g : ZMod 3 →+* R, g.comp π = f := by
  refine ⟨ZMod.castHom (show 3 ∣ 12 by decide) _, by decide, ?_⟩
  rintro f ⟨h,hh⟩
  have twelve : (12:R) = 0 := by
    have e := congrArg f (show ((12:ℕ):ZMod 12) = 0 by decide)
    rw [map_natCast, map_zero] at e
    simpa using e
  have three : (3:R) = 0 := calc
    (3:R) = 3*(2*h)*(2*h) := by rw [hh, mul_one, mul_one]
    _ = 12*h*h := by noncomm_ring
    _ = 0 := by rw [twelve, zero_mul, zero_mul]
  have dvd : ringChar R ∣ 3 := (CharP.cast_eq_zero_iff R _ 3).mp (by simpa using three)
  exact ⟨ZMod.castHom dvd R, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

end
end Arche.Lessons.Astra.ClaimsBestSolution1.Rings
