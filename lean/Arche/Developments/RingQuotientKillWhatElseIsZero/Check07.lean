import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.NumberTheory.Real.Irrational

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check07

universe u v

/-- The ring map from `ℚ` to the ring with one element. -/
def toZeroRing : ℚ →+* PUnit where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Statements 2 and 4 hold for every ring map out of a field; statements 1 and 3 do not. -/
theorem certificate :
    -- "f is injective, or S is the zero ring"
    (∀ (F : Type u) (S : Type v) [Field F] [Ring S] (f : F →+* S),
      Function.Injective f ∨ Subsingleton S) ∧
    -- "if f a = 0 for some a ≠ 0 then f x = 0 for every x"
    (∀ (F : Type u) (S : Type v) [Field F] [Ring S] (f : F →+* S),
      ∀ a : F, a ≠ 0 → f a = 0 → ∀ x : F, f x = 0) ∧
    -- "f is injective" fails
    (∃ (F S : Type) (_ : Field F) (_ : Ring S) (f : F →+* S), ¬ Function.Injective f) ∧
    -- "f is surjective" fails
    (∃ (F S : Type) (_ : Field F) (_ : Ring S) (f : F →+* S), ¬ Function.Surjective f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F S _ _ f
    rcases subsingleton_or_nontrivial S with h | h
    · exact Or.inr h
    · exact Or.inl f.injective
  · intro F S _ _ f a ha hfa x
    have h1 : f 1 = 0 := by rw [← inv_mul_cancel₀ ha, map_mul, hfa, mul_zero]
    rw [← mul_one x, map_mul, h1, mul_zero]
  · refine ⟨ℚ, PUnit, inferInstance, inferInstance, toZeroRing, fun h => ?_⟩
    exact zero_ne_one (h (Subsingleton.elim (toZeroRing 0) (toZeroRing 1)))
  · refine ⟨ℚ, ℝ, inferInstance, inferInstance, Rat.castHom ℝ, fun h => ?_⟩
    obtain ⟨q, hq⟩ := h (Real.sqrt 2)
    exact irrational_sqrt_two ⟨q, hq⟩

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check07
