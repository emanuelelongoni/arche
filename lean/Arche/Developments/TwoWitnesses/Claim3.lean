import Arche.Drills.Items.TwoWitnesses

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
section "What remains of a factor" about single primes.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring.Patterns (red rat)
open Arche.Drills.Items.TwoWitnesses

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The claim `m3`. -/
theorem certificate :
    Irreducible ((X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).map (Int.castRingHom (ZMod 11))) ∧
    -- modulo `5` the degrees are `1` and `3`
    ((X ^ 4 + 8 * X + 12 : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
        (X + 1) * (X ^ 3 + 4 * X ^ 2 + X + 2) ∧
      Irreducible (X + 1 : (ZMod 5)[X]) ∧
      Irreducible (X ^ 3 + 4 * X ^ 2 + X + 2 : (ZMod 5)[X]) ∧
      (X + 1 : (ZMod 5)[X]).natDegree = 1 ∧
      (X ^ 3 + 4 * X ^ 2 + X + 2 : (ZMod 5)[X]).natDegree = 3) ∧
    -- modulo `17` the degrees are `2` and `2`
    ((X ^ 4 + 8 * X + 12 : ℤ[X]).map (Int.castRingHom (ZMod 17)) =
        (X ^ 2 + 4 * X + 7) * (X ^ 2 + 13 * X + 9) ∧
      Irreducible (X ^ 2 + 4 * X + 7 : (ZMod 17)[X]) ∧
      Irreducible (X ^ 2 + 13 * X + 9 : (ZMod 17)[X]) ∧
      (X ^ 2 + 4 * X + 7 : (ZMod 17)[X]).natDegree = 2 ∧
      (X ^ 2 + 13 * X + 9 : (ZMod 17)[X]).natDegree = 2) ∧
    Irreducible (X ^ 4 + 8 * X + 12 : ℚ[X]) := by
  have e5 : (X ^ 4 + 8 * X + 12 : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
      (X + 1) * (X ^ 3 + 4 * X ^ 2 + X + 2) := by
    have h := const_zero (p := 5) 5 (by decide)
    push_cast at h
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat]
    linear_combination (-X ^ 3 - X ^ 2 + X + 2) * h
  have e17 : (X ^ 4 + 8 * X + 12 : ℤ[X]).map (Int.castRingHom (ZMod 17)) =
      (X ^ 2 + 4 * X + 7) * (X ^ 2 + 13 * X + 9) := by
    have h := const_zero (p := 17) 17 (by decide)
    push_cast at h
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat]
    linear_combination (-X ^ 3 - 4 * X ^ 2 - 7 * X - 3) * h
  have i1 : Irreducible (X + 1 : (ZMod 5)[X]) := by
    simpa using irreducible_X_sub_C (-1 : ZMod 5)
  have i3 : Irreducible (X ^ 3 + 4 * X ^ 2 + X + 2 : (ZMod 5)[X]) := by small_irreducible
  have i2 : Irreducible (X ^ 2 + 4 * X + 7 : (ZMod 17)[X]) := by small_irreducible
  have i2' : Irreducible (X ^ 2 + 13 * X + 9 : (ZMod 17)[X]) := by small_irreducible
  have d1 : (X + 1 : (ZMod 5)[X]).natDegree = 1 := by compute_degree!
  have d3 : (X ^ 3 + 4 * X ^ 2 + X + 2 : (ZMod 5)[X]).natDegree = 3 := by compute_degree!
  have d2 : (X ^ 2 + 4 * X + 7 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
  have d2' : (X ^ 2 + 13 * X + 9 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
  refine ⟨?_, ⟨e5, i1, i3, d1, d3⟩, ⟨e17, i2, i2', d2, d2'⟩, ?_⟩
  · have := quartic_irreducible (1 : ZMod 11) 0 1 2 (by decide) (by decide)
    simpa [C_ofNat] using this
  · have := which_prove.1.1 (X ^ 4 + 8 * X + 12) (by monicity!) 5 17 (by norm_num) (by norm_num)
      (by norm_num) (pattern_two i1 i3 d1 d3 e5) (pattern_two i2 i2' d2 d2' e17)
    simpa [rat] using this

end Arche.Developments.TwoWitnesses.Claim3
