import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.bases.maps.any-values`, stated in the section
"What the demand means".
-/

/-- The claim `m2`. -/
theorem certificate :
    -- 1 and √2 are independent over the rational numbers
    LinearIndependent ℚ ![(1 : ℝ), √2] ∧
    -- the maps that respect sums are exactly the maps that are linear over the rational numbers
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ↔ ∃ T : ℝ →ₗ[ℚ] ℝ, ∀ x, T x = f x) := by
  refine ⟨?_, fun f => ⟨fun hf => 
    ⟨{ toFun := f, map_add' := hf, map_smul' := map_rat_smul (AddMonoidHom.mk' f hf) },
      fun _ => rfl⟩, ?_⟩⟩
  · rw [LinearIndependent.pair_iff' one_ne_zero]
    intro r hr
    refine irrational_sqrt_two ⟨r, ?_⟩
    rw [← hr, Rat.smul_def, mul_one]
  · rintro ⟨T, hT⟩ x y
    rw [← hT, ← hT, ← hT, map_add]

end Arche.Developments.AnyValues.Claim2
