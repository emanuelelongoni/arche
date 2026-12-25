import Arche.Lessons.First.W1Sentences.Symmetry
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim7

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m7` of `dev.logic.sentences.symmetry.which-hand`: the problem "The same or
not?".

`Op False False` is the language with one sign for a map with two places. The certificate of
`logic.sentences.eg-symmetries` writes it `+`; in part 3 the page writes it `*`.
-/

/-- A set with one map with two places, as a structure for the language with one such sign. -/
def opOf {M : Type} (op : M → M → M) : Str (Op False False) M where
  fn
    | .add => fun x => op (x 0) (x 1)
    | .mul h => h.elim
    | .zero h => h.elim
    | .one h => h.elim
  rel r := r.elim

theorem opOf_iso_iff {M N : Type} {p : M → M → M} {q : N → N → N} {h : M → N} :
    IsIso (opOf p) (opOf q) h ↔ Bijective h ∧ ∀ x y, h (p x y) = q (h x) (h y) := by
  constructor
  · exact fun hh => ⟨hh.bij, fun x y => hh.map_fn OpFn.add ![x, y]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f m => ?_, fun r => r.elim⟩
    cases f with
    | add => exact h2 _ _
    | mul h => exact h.elim
    | zero h => exact h.elim
    | one h => exact h.elim

theorem value_plus' {M : Type} (p : M → M → M) (a : ℕ → M) (s t : Term (Op False False)) :
    (plus s t).value (opOf p) a = p (s.value (opOf p) a) (t.value (opOf p) a) := rfl

/-- A sentence that is true in one structure and false in another: they are not isomorphic. -/
theorem not_iso {L : Language} {M N : Type} [Nonempty M] [Nonempty N] {S : Str L M} {T : Str L N}
    {φ : Formula L} (h0 : φ.free = ∅) (h : (∀ a, φ.Holds S a) ↔ ¬ ∀ a, φ.Holds T a) :
    ¬ ∃ f : M → N, IsIso S T f := by
  rintro ⟨f, hf⟩
  exact iff_not_self (((isomorphism hf φ).2 h0).symm.trans h)

/-- `∃ x, ∀ y, (x = y ∨ x < y)`: there is a least element. -/
def least : Formula Ord := .ex 0 (.all 1 (.or (.eq (.var 0) (.var 1)) (ltF 0 1)))

/-- `∀ x, ∃ y, y + y = x`: every element is twice something. -/
def halves : Formula (Op False False) := .all 0 (.ex 1 (.eq (plus (.var 1) (.var 1)) (.var 0)))

/-- `x = y + (w + w)`, with `w` numbered `3`. -/
def twiceApart (x y : ℕ) : Formula (Op False False) :=
  .eq (.var x) (plus (.var y) (plus (.var 3) (.var 3)))

/-- The sentence on three elements: `∀ x y z, ∃ w, (x = y + (w+w) ∨ y = z + (w+w) ∨ x = z + (w+w))`. -/
def three : Formula (Op False False) :=
  .all 0 (.all 1 (.all 2 (.ex 3
    (.or (.or (twiceApart 0 1) (twiceApart 1 2)) (twiceApart 0 2)))))

theorem least_free : least.free = ∅ := by
  ext z
  simp only [least, Formula.free, free_ltF, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  omega

theorem halves_free : halves.free = ∅ := by
  ext z
  simp only [halves, Formula.free, vars_plus, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  omega

theorem three_free : three.free = ∅ := by
  ext z
  simp only [three, twiceApart, Formula.free, vars_plus, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  omega

theorem holds_least {X : Type} [LT X] (a : ℕ → X) :
    least.Holds (ordStr X) a ↔ ∃ x : X, ∀ y, x = y ∨ x < y := by
  simp only [least, Formula.Holds, holds_ltF, Term.value, update_self,
    update_of_ne (show (0 : ℕ) ≠ 1 by decide)]

theorem holds_halves {M : Type} (p : M → M → M) (a : ℕ → M) :
    halves.Holds (opOf p) a ↔ ∀ x, ∃ y, p y y = x := by
  simp only [halves, Formula.Holds, value_plus', Term.value, update_self,
    update_of_ne (show (0 : ℕ) ≠ 1 by decide)]

theorem holds_three {M : Type} (p : M → M → M) (a : ℕ → M) :
    three.Holds (opOf p) a ↔
      ∀ x y z, ∃ w, (x = p y (p w w) ∨ y = p z (p w w)) ∨ x = p z (p w w) := by
  simp only [three, twiceApart, Formula.Holds, value_plus', Term.value, update_self,
    update_of_ne (show (0 : ℕ) ≠ 1 by decide), update_of_ne (show (0 : ℕ) ≠ 2 by decide),
    update_of_ne (show (0 : ℕ) ≠ 3 by decide), update_of_ne (show (1 : ℕ) ≠ 2 by decide),
    update_of_ne (show (1 : ℕ) ≠ 3 by decide), update_of_ne (show (2 : ℕ) ≠ 3 by decide)]

theorem three_int (x y z : ℤ) :
    ∃ w, (x = y + (w + w) ∨ y = z + (w + w)) ∨ x = z + (w + w) := by
  -- two of the three are both even or both odd
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
  rcases Int.emod_two_eq_zero_or_one z with hz | hz <;>
  first
  | exact ⟨(x - y) / 2, Or.inl (Or.inl (by omega))⟩
  | exact ⟨(y - z) / 2, Or.inl (Or.inr (by omega))⟩
  | exact ⟨(x - z) / 2, Or.inr (by omega)⟩

/-- The product of two positive real numbers. -/
def posMul (x y : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} := ⟨x * y, mul_pos x.2 y.2⟩

/-- The map `x ↦ 2^x` from the real numbers to the positive ones. -/
noncomputable def pow2 (x : ℝ) : {x : ℝ // 0 < x} := ⟨2 ^ x, Real.rpow_pos_of_pos two_pos x⟩

theorem pow2_bijective : Bijective pow2 := by
  constructor
  · intro x y h
    exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective (congrArg Subtype.val h)
  · intro y
    exact ⟨Real.logb 2 y, Subtype.ext (Real.rpow_logb two_pos (by norm_num) y.2)⟩

/-- The claim `m7`. -/
theorem certificate :
    -- 1. "there is a least element" is a sentence, true in `(ℕ, <)` and false in `(ℤ, <)`
    (least.free = ∅ ∧ (∀ a, least.Holds (ordStr ℕ) a) ∧ (∀ a, ¬ least.Holds (ordStr ℤ) a) ∧
      ¬ ∃ h : ℕ → ℤ, IsIso (ordStr ℕ) (ordStr ℤ) h) ∧
    -- 2. "every element is twice something" is a sentence, true in `(ℚ, +)` and false in `(ℤ, +)`,
    -- as `x = 1` shows
    (halves.free = ∅ ∧ (∀ a, halves.Holds (opOf fun x y : ℚ => x + y) a) ∧
      (∀ a, ¬ halves.Holds (opOf fun x y : ℤ => x + y) a) ∧ (¬ ∃ y : ℤ, y + y = 1) ∧
      ¬ ∃ h : ℤ → ℚ, IsIso (opOf fun x y : ℤ => x + y) (opOf fun x y : ℚ => x + y) h) ∧
    -- 3. `x ↦ 2^x` is bijective from `ℝ` to the positive real numbers, `2^(x+y) = 2^x · 2^y`, and so it
    -- is an isomorphism from `(ℝ, +)` to the positive real numbers with `·`
    ((∀ x : ℝ, (pow2 x : ℝ) = 2 ^ x) ∧ Bijective pow2 ∧
      (∀ x y : ℝ, (2 : ℝ) ^ (x + y) = 2 ^ x * 2 ^ y) ∧
      IsIso (opOf fun x y : ℝ => x + y) (opOf posMul) pow2) ∧
    -- 4. the sentence on three elements is true in `(ℤ, +)` and false in the pairs of integers, where
    -- `(0, 0)`, `(1, 0)` and `(0, 1)` are a counterexample
    (three.free = ∅ ∧ (∀ a, three.Holds (opOf fun x y : ℤ => x + y) a) ∧
      (∀ a, ¬ three.Holds (opOf fun x y : ℤ × ℤ => (x.1 + y.1, x.2 + y.2)) a) ∧
      (¬ ∃ w : ℤ × ℤ, ((0, 0) = (1, 0) + (w + w) ∨ (1, 0) = (0, 1) + (w + w)) ∨
        (0, 0) = (0, 1) + (w + w)) ∧
      ¬ ∃ h : ℤ → ℤ × ℤ, IsIso (opOf fun x y : ℤ => x + y)
        (opOf fun x y : ℤ × ℤ => (x.1 + y.1, x.2 + y.2)) h) := by
  have a1 : ∀ a, least.Holds (ordStr ℕ) a := fun a =>
    (holds_least a).2 ⟨0, fun y => (Nat.eq_zero_or_pos y).imp Eq.symm id⟩
  have a2 : ∀ a, ¬ least.Holds (ordStr ℤ) a := fun a h => by
    obtain ⟨x, hx⟩ := (holds_least a).1 h
    have := hx (x - 1)
    omega
  have b1 : ∀ a, halves.Holds (opOf fun x y : ℚ => x + y) a := fun a =>
    (holds_halves _ a).2 fun x => ⟨x / 2, add_halves x⟩
  have b0 : ¬ ∃ y : ℤ, y + y = 1 := by
    rintro ⟨y, hy⟩
    omega
  have b2 : ∀ a, ¬ halves.Holds (opOf fun x y : ℤ => x + y) a := fun a h =>
    b0 ((holds_halves _ a).1 h 1)
  have c1 : ∀ x y : ℝ, (2 : ℝ) ^ (x + y) = 2 ^ x * 2 ^ y := Real.rpow_add two_pos
  have d1 : ∀ a, three.Holds (opOf fun x y : ℤ => x + y) a := fun a =>
    (holds_three _ a).2 three_int
  have d0 : ¬ ∃ w : ℤ × ℤ, ((0, 0) = (1, 0) + (w + w) ∨ (1, 0) = (0, 1) + (w + w)) ∨
      (0, 0) = (0, 1) + (w + w) := by
    rintro ⟨⟨u, v⟩, h⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
    omega
  have d2 : ∀ a, ¬ three.Holds (opOf fun x y : ℤ × ℤ => (x.1 + y.1, x.2 + y.2)) a := fun a h =>
    d0 ((holds_three _ a).1 h (0, 0) (1, 0) (0, 1))
  refine ⟨⟨least_free, a1, a2, not_iso least_free ⟨fun _ h => a2 (fun _ => 0) (h _), fun _ => a1⟩⟩,
    ⟨halves_free, b1, b2, b0, not_iso halves_free ⟨fun h _ => b2 (fun _ => 0) (h _), fun h =>
      (h b1).elim⟩⟩,
    ⟨fun _ => rfl, pow2_bijective, c1, opOf_iso_iff.2 ⟨pow2_bijective, fun x y =>
      Subtype.ext (c1 x y)⟩⟩,
    three_free, d1, d2, d0, not_iso three_free ⟨fun _ h => d2 (fun _ => 0) (h _), fun _ => d1⟩⟩

end Arche.Developments.WhichHand.Claim7
