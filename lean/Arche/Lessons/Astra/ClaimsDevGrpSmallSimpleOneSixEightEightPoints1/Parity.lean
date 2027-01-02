import Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Normal
import Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Signs

namespace Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Parity
open _root_.Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Normal
open Equiv.Perm

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma decompose (a b c d : K) (h : a*d-b*c ≠ 0) :
    ∃ p : Equiv.Perm (Option K), (⇑p = action a b c d) ∧
      sign p = if IsSquare (a*d-b*c) then 1 else -1 := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero, sub_zero] at h ⊢
    have hd := right_ne_zero_of_mul h
    have ha := left_ne_zero_of_mul h
    refine ⟨Signs.add (b/d) * Signs.mul (a/d) (div_ne_zero ha hd), ?_, ?_⟩
    · funext x
      cases x <;> simp [action, hd, add_div, div_mul_eq_mul_div]
    · have e : a/d = a*d / d^2 := by field_simp
      rw [map_mul, Signs.sign_add, one_mul, Signs.sign_mul]
      simp only [e, divideSquare _ _ hd]
  · have hn := div_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero 2 hc)
    refine ⟨Signs.add (a/c) * Signs.mul (-(a*d-b*c)/c^2) hn * Signs.inv *
      Signs.add (d/c), ?_, ?_⟩
    · funext x
      cases x with
      | none => simp [action, hc]
      | some x =>
        have e : x+d/c = (c*x+d)/c := by field_simp
        by_cases hx : c*x+d = 0
        · simp [action, e, hx]
        · simp only [mul_apply, Signs.add_apply, Signs.mul_apply, Option.map_some,
            Signs.inv_some, action, e, ite_eq_right hx, ite_eq_right (div_ne_zero hx hc), Option.some.injEq]
          field_simp
          ring
    · simp only [map_mul, Signs.sign_inv, Signs.sign_add, Signs.sign_mul, one_mul, mul_one,
        divideSquare _ _ hc, negSquare _ h]
      by_cases hs : IsSquare (a*d-b*c) <;> simp [hs]

theorem certificate (a b c d : K) (h : a*d-b*c ≠ 0) :
    (IsSquare (a*d-b*c) ↔ a*d-b*c = 1 ∨ a*d-b*c = 2 ∨ a*d-b*c = 4) ∧
    (∃ p : Equiv.Perm (Option K), ⇑p = action a b c d ∧
      (IsSquare (a*d-b*c) → sign p = 1) ∧ (¬ IsSquare (a*d-b*c) → sign p = -1)) ∧
    (IsSquare (a*d-b*c) ↔
      ∃ A B C D : K, A*D-B*C = 1 ∧ action A B C D = action a b c d) := by
  obtain ⟨p, hp, sp⟩ := decompose a b c d h
  refine ⟨squares _ h, ⟨p, hp, fun s => sp.trans (ite_eq_left s), fun s => sp.trans (ite_eq_right s)⟩,
    normalize _ _ _ _ h, ?_⟩
  rintro ⟨A,B,C,D,det,eq⟩
  obtain ⟨q,hq,sq⟩ := decompose A B C D (by simp [det])
  have same : q = p := Equiv.ext (congrFun (hq.trans (eq.trans hp.symm)))
  rw [same, det, ite_eq_left (show IsSquare (1 : K) from ⟨1, by simp⟩)] at sq
  by_contra ns
  rw [ite_eq_right ns, sq] at sp
  exact (by decide : (1 : ℤˣ) ≠ -1) sp

end Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Parity
