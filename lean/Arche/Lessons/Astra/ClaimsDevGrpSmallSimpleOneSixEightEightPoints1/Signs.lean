import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Signs

open Equiv Equiv.Perm

abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev P := Option F

def add (b : F) : Perm P := (Equiv.addRight b).optionCongr

def mul (a : F) (h : a ≠ 0) : Perm P := (Equiv.mulLeft₀ a h).optionCongr

private def flip : P → P
  | none => some 0
  | some x => if x = 0 then none else some x⁻¹

private theorem twice : Function.Involutive flip := by
  rintro (_ | x)
  · simp [flip]
  · by_cases h : x = 0 <;> simp [flip, h]

def inv : Perm P := ⟨flip, flip, twice, twice⟩

@[simp] theorem add_apply (b : F) (p : P) : add b p = p.map (· + b) := rfl
@[simp] theorem mul_apply (a : F) (h : a ≠ 0) (p : P) : mul a h p = p.map (a * ·) := rfl
@[simp] theorem inv_none : inv none = some 0 := rfl
@[simp] theorem inv_some (x : F) : inv (some x) = if x = 0 then none else some x⁻¹ := rfl

theorem sign_add (b : F) : sign (add b) = 1 := by
  obtain ⟨d, rfl⟩ := (show ∀ x : F, ∃ d : F, x = d + d by decide) b
  have e : add (d + d) = add d * add d := by
    ext x
    cases x <;> simp [add_assoc]
  rw [e, map_mul, Int.units_mul_self]

theorem sign_inv : sign inv = -1 := by
  have e : inv = swap none (some 0) * swap (some 2) (some 4) * swap (some 3) (some 5) := by
    let g : P → P := fun p => match p with
      | none => some 0
      | some x => if x = 0 then none else some (x ^ 5)
    have eg : ∀ p : P, inv p = g p := by
      rintro (_ | x)
      · rfl
      · by_cases h : x = 0
        · simp [g, h]
        have e : x ^ 5 = x⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ]
          exact ZMod.pow_card_sub_one_eq_one h
        simp [g, e]
    apply Equiv.ext
    simp only [eg]
    unfold g
    decide
  rw [e, map_mul, map_mul, sign_swap (by decide), sign_swap (by decide), sign_swap (by decide)]
  simp

private theorem sign_neg_one : sign (mul (-1) (by decide)) = -1 := by
  have e : mul (-1) (by decide) =
      swap (some 1) (some 6) * swap (some 2) (some 5) * swap (some 3) (some 4) := by
    apply Equiv.ext
    decide
  rw [e, map_mul, map_mul, sign_swap (by decide), sign_swap (by decide), sign_swap (by decide)]
  simp

private theorem square (a : F) (h : a ≠ 0) (hs : IsSquare a) : sign (mul a h) = 1 := by
  obtain ⟨d, rfl⟩ := hs
  have hd : d ≠ 0 := left_ne_zero_of_mul h
  have e : mul (d * d) h = mul d hd * mul d hd := by
    ext x
    cases x <;> simp [mul_assoc]
  rw [e, map_mul, Int.units_mul_self]

theorem sign_mul (a : F) (h : a ≠ 0) : sign (mul a h) = if IsSquare a then 1 else -1 := by
  split_ifs with hs
  · exact square a h hs
  have hn := (show ∀ x : F, ¬ IsSquare x → IsSquare (-x) by decide) a hs
  have e : mul a h = mul (-1) (by decide) * mul (-a) (neg_ne_zero.mpr h) := by
    ext x
    cases x <;> simp
  rw [e, map_mul, sign_neg_one, square _ _ hn, mul_one]

end Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Signs
