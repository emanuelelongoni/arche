import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Partner

open Polynomial

noncomputable def f : (ZMod 10)[X] := 5 * X + 6
noncomputable def partner : (ZMod 10)[X] := 6 * X + 5
noncomputable def modTwo := mapRingHom (ZMod.castHom (by decide : 2 ∣ 10) (ZMod 2))
noncomputable def modFive := mapRingHom (ZMod.castHom (by decide : 5 ∣ 10) (ZMod 5))

/-- The two reductions force the partner's residues. Multiplication by
the partner reduces uniqueness to cancellation of the indeterminate. -/
theorem findThePartner :
    f * (5 * X + 6) ≠ X ∧ f * (5 * X + 1) ≠ X ∧
    f * (6 * X + 5) = X ∧ f * (X + 5) ≠ X ∧
    modTwo f = X ∧ modFive f = 1 ∧ modTwo partner = 1 ∧ modFive partner = X ∧
    (∀ g, f * g = X → modTwo g = 1 ∧ modFive g = X) ∧
    (∀ g, f * g = X ↔ g = partner) := by
  have two : modTwo f = X ∧ modTwo partner = 1 := by
    have a : (5 : (ZMod 2)[X]) = 1 := by
      rw [← map_ofNat C 5, show (5 : ZMod 2) = 1 by decide, C_1]
    have b : (6 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 6, show (6 : ZMod 2) = 0 by decide, C_0]
    have h : modTwo X = X := map_X _
    simp only [f, partner, _root_.map_add, _root_.map_mul, map_ofNat, h, a, b,
      one_mul, zero_mul, zero_add, add_zero, and_self]
  have five : modFive f = 1 ∧ modFive partner = X := by
    have a : (5 : (ZMod 5)[X]) = 0 := by
      rw [← map_ofNat C 5, show (5 : ZMod 5) = 0 by decide, C_0]
    have b : (6 : (ZMod 5)[X]) = 1 := by
      rw [← map_ofNat C 6, show (6 : ZMod 5) = 1 by decide, C_1]
    have h : modFive X = X := map_X _
    simp only [f, partner, _root_.map_add, _root_.map_mul, map_ofNat, h, a, b,
      one_mul, zero_mul, zero_add, add_zero, and_self]
  have prod : f * partner = X := by
    have h : (10 : (ZMod 10)[X]) = 0 := by
      rw [← map_ofNat C 10, show (10 : ZMod 10) = 0 by decide, C_0]
    unfold f partner
    linear_combination (3 * X ^ 2 + 6 * X + 3) * h
  have uniq (g : (ZMod 10)[X]) : f * g = X ↔ g = partner := by
    refine ⟨fun hg => ?_, fun h => h.symm ▸ prod⟩
    have he : X * g = X * partner := by rw [← prod, mul_right_comm, hg, prod]
    ext n
    simpa only [coeff_X_mul] using congrArg (fun p : (ZMod 10)[X] => p.coeff (n + 1)) he
  refine ⟨?_, ?_, prod, ?_, two.1, five.1, two.2, five.2, ?_, uniq⟩
  · intro h
    have he := congrArg (eval 0) ((uniq _).mp h)
    norm_num [partner] at he
    exact (by decide : (6 : ZMod 10) ≠ 5) he
  · intro h
    have he := congrArg (eval 0) ((uniq _).mp h)
    norm_num [partner] at he
    exact (by decide : (1 : ZMod 10) ≠ 5) he
  · intro h
    have he := congrArg (eval 1) ((uniq _).mp h)
    norm_num [partner] at he
    exact (by decide : (6 : ZMod 10) ≠ 11) he
  · intro g hg
    constructor
    · have h := congrArg modTwo hg
      rw [_root_.map_mul, two.1, show modTwo X = X from map_X _] at h
      exact mul_left_cancel₀ X_ne_zero (h.trans (mul_one X).symm)
    · have h := congrArg modFive hg
      rwa [_root_.map_mul, five.1, one_mul, show modFive X = X from map_X _] at h

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Partner
