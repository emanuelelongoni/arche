import Arche.Developments.WhichKeys.Claim2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim5
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures Claim2

/-!
Certificate for the claim `m5` of `dev.alg.structures.homomorphisms.which-keys`, stated in the
section "Maps that do not mind when you press". `addAlg G` is the additive group `G` with the keys
`+`, change of sign and `0`.
-/

/-- The positive real numbers with the product, `x ↦ 1 / x` and `1`. The keys have the same places as
those of `addAlg ℝ`: two, one and none. -/
noncomputable def positive : Alg groupSig where
  carrier := {x : ℝ // 0 < x}
  op
  | .mul, a => ⟨(a (0 : Fin 2)).1 * (a (1 : Fin 2)).1, mul_pos (a (0 : Fin 2)).2 (a (1 : Fin 2)).2⟩
  | .inv, a => ⟨1 / (a (0 : Fin 1)).1, one_div_pos.2 (a (0 : Fin 1)).2⟩
  | .one, _ => ⟨1, one_pos⟩

/-- The claim `m5`. -/
theorem certificate :
    -- `x ↦ 2 x` respects `+`, change of sign and `0` on the integers, and not the product
    ((∃ f : Hom (addAlg ℤ) (addAlg ℤ), ∀ x : ℤ, f x = (2 * x : ℤ)) ∧
      ¬ ∀ x y : ℤ, 2 * (x * y) = (2 * x) * (2 * y)) ∧
    -- `x ↦ |x|` respects the product on the integers, and not the sum
    ((∀ x y : ℤ, |x * y| = |x| * |y|) ∧ ¬ ∀ x y : ℤ, |x + y| = |x| + |y|) ∧
    -- `x ↦ 2 ^ x` is a homomorphism from the real numbers with `+`, change of sign and `0` to the
    -- positive real numbers with the product, `x ↦ 1 / x` and `1`
    ∃ f : Hom (addAlg ℝ) positive, ∀ x : ℝ, (f x).1 = (2 : ℝ) ^ x := by
  refine ⟨⟨?_, fun h => ?_⟩, ⟨abs_mul, fun h => ?_⟩, ⟨⟨fun x : ℝ => ⟨(2 : ℝ) ^ x, by positivity⟩, ?_⟩,
    fun _ => rfl⟩⟩
  · obtain ⟨g, hg⟩ := (hom_addAlg fun x : ℤ => 2 * x).2 ⟨mul_add 2, mul_neg 2, mul_zero 2⟩
    exact ⟨g, congrFun hg⟩
  · exact absurd (h 1 1) (by decide)
  · exact absurd (h 1 (-1)) (by decide)
  · rintro (_ | _ | _) a
    · exact Subtype.ext (Real.rpow_add two_pos _ _)
    · exact Subtype.ext ((Real.rpow_neg two_pos.le _).trans (one_div _).symm)
    · exact Subtype.ext (Real.rpow_zero 2)

end Arche.Developments.WhichKeys.Claim5
