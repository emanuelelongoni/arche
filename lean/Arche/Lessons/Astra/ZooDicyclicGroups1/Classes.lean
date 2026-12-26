import Mathlib

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Classes

open QuaternionGroup

section
variable {n : ℕ}

private lemma rot (i j : ℕ) :
    IsConj (a i : QuaternionGroup n) (a j) ↔ ((i : ZMod (2*n)) = j ∨ (i : ZMod (2*n)) + j = 0) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [mul_inv_eq_iff_eq_mul] at hk
    cases k with
    | a k =>
      rw [a_mul_a, a_mul_a, a.injEq, add_comm k] at hk
      exact Or.inl (add_right_cancel hk)
    | xa k =>
      rw [xa_mul_a, a_mul_xa, xa.injEq, sub_eq_add_neg] at hk
      exact Or.inr (eq_neg_iff_add_eq_zero.mp (add_left_cancel hk))
  · rintro (eq | eq)
    · exact ⟨1, by simp [eq]⟩
    · refine ⟨xa 0, ?_⟩
      rw [mul_inv_eq_iff_eq_mul, xa_mul_a, a_mul_xa, zero_add, zero_sub,
        eq_neg_iff_add_eq_zero.mpr eq]

private lemma cross (i j : ℕ) :
    ¬ IsConj (a i : QuaternionGroup n) (xa (-(j : ZMod (2*n)))) := by
  rw [isConj_iff]
  rintro ⟨k, hk⟩
  rw [mul_inv_eq_iff_eq_mul] at hk
  cases k <;> simp only [a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, reduceCtorEq] at hk

private lemma outer (i j : ℕ) :
    IsConj (xa (-(i : ZMod (2*n))) : QuaternionGroup n) (xa (-(j : ZMod (2*n)))) ↔
      i % 2 = j % 2 := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [mul_inv_eq_iff_eq_mul] at hk
    let r : ZMod (2*n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) _
    have two (x : ZMod 2) : -x = x := by revert x; decide
    apply (ZMod.natCast_eq_natCast_iff i j 2).mp
    cases k with
    | a k =>
      rw [a_mul_xa, xa_mul_a, xa.injEq] at hk
      have hh := congrArg r hk
      simp only [map_sub, map_neg, map_natCast, map_add, sub_eq_add_neg, two] at hh
      exact add_right_cancel hh
    | xa k =>
      rw [xa_mul_xa, xa_mul_xa, a.injEq] at hk
      have hh := congrArg r hk
      simp only [map_sub, map_neg, map_natCast, map_add, sub_eq_add_neg, two] at hh
      rw [add_assoc, add_assoc, add_comm (r k)] at hh
      exact add_right_cancel (add_left_cancel hh)
  · intro eq
    refine ⟨a (((j/2 : ℕ) : ZMod (2*n)) - ↑(i/2)), ?_⟩
    rw [mul_inv_eq_iff_eq_mul, a_mul_xa, xa_mul_a, xa.injEq]
    have h : (i : ZMod (2*n)) + 2 * ↑(j/2) = ↑j + 2 * (↑(i/2) : ZMod (2*n)) := by
      exact_mod_cast (show i + 2 * (j/2) = j + 2 * (i/2) by omega)
    linear_combination -h

#check ConjClasses.mk_surjective
#check ConjClasses.mk_eq_mk_iff_isConj
#check MulEquiv.isConj_iff
#check Set.ncard_pair
#check Set.ncard_range_of_injective
#check ZMod.natCast_eq_natCast_iff
#check IsConj.map
#check conjugatesOf
end
end Arche.Lessons.Astra.ZooDicyclicGroups1.Classes
