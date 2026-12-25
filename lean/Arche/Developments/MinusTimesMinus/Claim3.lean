import Arche.Lessons.First.W1Numbers.Rationals

set_option autoImplicit false

namespace Arche.Developments.MinusTimesMinus.Claim3

open Arche.Lessons.First.W1Numbers.Rationals

/-!
Certificate for the claim `m3` of `dev.set.numbers.pairs.minus-times-minus`, stated in the section
"The same once more".

`Pair` is the set of pairs of integers with second entry not `0`, `Rel` the relation `a b' = a' b`
on it, and `Cross` the same relation on all pairs, from the certificates of
`set.numbers.rationals-work` and `set.numbers.false-zero-denominator`. `Q` is the set of classes and
`frac a b _` the class of `(a, b)`.
-/

/-- The proof of the page: multiply by `b'`, sort, and cancel `b'`, which is not `0`. -/
theorem cross_trans {a b a' b' a'' b'' : ℤ} (hb : b' ≠ 0) (h : a * b' = a' * b)
    (k : a' * b'' = a'' * b') : a * b'' = a'' * b := by
  refine mul_right_cancel₀ hb ?_
  calc (a * b'') * b' = (a * b') * b'' := mul_right_comm _ _ _
    _ = (a' * b) * b'' := by rw [h]
    _ = (a' * b'') * b := mul_right_comm _ _ _
    _ = (a'' * b') * b := by rw [k]
    _ = (a'' * b) * b' := mul_right_comm _ _ _

/-- The claim `m3`. -/
theorem certificate :
    -- with second entries not `0`: an equivalence relation
    (∀ x y : Pair, Rel x y ↔ x.1.1 * y.1.2 = y.1.1 * x.1.2) ∧ Equivalence Rel ∧
    -- the rules for sum and product lead to such pairs again and do not depend on the pairs
    (∀ x y : Pair, x.1.2 * y.1.2 ≠ 0 ∧
      (addP x y).1 = (x.1.1 * y.1.2 + y.1.1 * x.1.2, x.1.2 * y.1.2) ∧
      (mulP x y).1 = (x.1.1 * y.1.1, x.1.2 * y.1.2)) ∧
    (∀ x x' y y' : Pair, Rel x x' → Rel y y' →
      Rel (addP x y) (addP x' y') ∧ Rel (mulP x y) (mulP x' y')) ∧
    -- on all pairs: every pair is related to `(0, 0)`, and the relation is not transitive
    (∀ x y : ℤ × ℤ, Cross x y ↔ x.1 * y.2 = y.1 * x.2) ∧
    (∀ x, Cross x (0, 0) ∧ Cross (0, 0) x) ∧
    Cross (1, 1) (0, 0) ∧ Cross (0, 0) (2, 1) ∧ ¬ Cross (1, 1) (2, 1) ∧
    (¬ ∀ x y z, Cross x y → Cross y z → Cross x z) ∧ ¬ Equivalence Cross ∧
    -- adding the numerators and the denominators: `1/2 = 2/4`, but `2/3 ≠ 3/5`
    (Cross (1, 2) (2, 4) ∧ ((1 + 1, 2 + 1) : ℤ × ℤ) = (2, 3) ∧
      ((2 + 1, 4 + 1) : ℤ × ℤ) = (3, 5) ∧ ¬ Cross (2, 3) (3, 5)) ∧
    -- so there is no operation on the classes that is given by this rule
    ¬ ∃ op : Q → Q → Q, ∀ (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) (h : b + d ≠ 0),
      op (frac a b hb) (frac c d hd) = frac (a + c) (b + d) h := by
  have all : ∀ x, Cross x (0, 0) ∧ Cross (0, 0) x := fun x => by simp [Cross]
  have no : ¬ Cross (1, 1) (2, 1) := by norm_num [Cross]
  refine ⟨fun _ _ => Iff.rfl, ⟨fun _ => rfl, fun h => h.symm, fun {_ y _} h k =>
      cross_trans y.2 h k⟩, fun x y => ⟨mul_ne_zero x.2 y.2, rfl, rfl⟩,
    fun _ _ _ _ h k => ⟨addP_congr h k, mulP_congr h k⟩, fun _ _ => Iff.rfl, all,
    (all _).1, (all _).2, no, fun h => no (h _ _ _ (all _).1 (all _).2),
    fun h => no (h.trans (all _).1 (all _).2), ⟨by norm_num [Cross], by norm_num, by norm_num,
      by norm_num [Cross]⟩, ?_⟩
  rintro ⟨op, h⟩
  have h1 := h 1 2 1 1 (by decide) (by decide) (by decide)
  have h2 := h 2 4 1 1 (by decide) (by decide) (by decide)
  rw [show frac 1 2 (by decide) = frac 2 4 (by decide) from frac_eq_iff.2 (by norm_num), h2] at h1
  exact absurd (frac_eq_iff.1 h1) (by norm_num)

end Arche.Developments.MinusTimesMinus.Claim3
