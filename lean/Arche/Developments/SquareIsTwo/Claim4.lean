import Arche.Developments.SquareIsTwo.Claim1
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.SquareIsTwo.Claim4

open Arche.Lessons.First.W1Sentences Syntax Claim1

/-!
Certificate for the claim `m4` of `dev.logic.sentences.truth.square-is-two`, stated in the section
"A better question".

The variables `x`, `y`, `z` are the variables number `0`, `1`, `2`.
-/

/-! ### The language of groups -/

/-- The symbols of the language of groups: the constant `e`, and `·` with two places. -/
inductive GroupFn : ℕ → Type
  | e : GroupFn 0
  | op : GroupFn 2

/-- The language of groups. -/
def groupLang : Language.{0, 0} := ⟨GroupFn, fun _ => Empty⟩

/-- The term `e`. -/
def e : Term groupLang := .app (k := 0) GroupFn.e ![]

/-- The term `s · t`. -/
def op (s t : Term groupLang) : Term groupLang := .app (k := 2) GroupFn.op ![s, t]

/-- The structure on `M` in which `e` means `u` and `·` means `m`. -/
def groupWorld {M : Type} (u : M) (m : M → M → M) : Str groupLang M where
  fn := fun f v => match f with
    | .e => u
    | .op => m (v 0) (v 1)
  rel := fun r => nomatch r

/-- `∀ x ∀ y ∀ z, (x · y) · z = x · (y · z)`. -/
def assoc : Formula groupLang := .all 0 (.all 1 (.all 2
  (.eq (op (op (.var 0) (.var 1)) (.var 2)) (op (.var 0) (op (.var 1) (.var 2))))))

/-- `∀ x, (x · e = x ∧ e · x = x)`. -/
def neutral : Formula groupLang :=
  .all 0 (.and (.eq (op (.var 0) e) (.var 0)) (.eq (op e (.var 0)) (.var 0)))

/-- `∀ x ∃ y, (x · y = e ∧ y · x = e)`. -/
def inverse : Formula groupLang :=
  .all 0 (.ex 1 (.and (.eq (op (.var 0) (.var 1)) e) (.eq (op (.var 1) (.var 0)) e)))

/-- `∀ x ∀ y, x · y = y · x`. -/
def comm : Formula groupLang :=
  .all 0 (.all 1 (.eq (op (.var 0) (.var 1)) (op (.var 1) (.var 0))))

section
variable {M : Type} (u : M) (m : M → M → M) (a : ℕ → M)

theorem holds_assoc : assoc.Holds (groupWorld u m) a ↔
    ∀ x y z, m (m x y) z = m x (m y z) := Iff.rfl

theorem holds_neutral : neutral.Holds (groupWorld u m) a ↔ ∀ x, m x u = x ∧ m u x = x := Iff.rfl

theorem holds_inverse : inverse.Holds (groupWorld u m) a ↔ ∀ x, ∃ y, m x y = u ∧ m y x = u :=
  Iff.rfl

theorem holds_comm : comm.Holds (groupWorld u m) a ↔ ∀ x y, m x y = m y x := Iff.rfl

end

/-- All four are sentences. -/
theorem group_sentences :
    assoc.free = ∅ ∧ neutral.free = ∅ ∧ inverse.free = ∅ ∧ comm.free = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp [assoc, neutral, inverse, comm, op, e, Formula.free, Term.vars] <;> omega

/-! ### The language of ordered fields -/

/-- The relation symbol `<`, with two places. -/
inductive LtRel : ℕ → Type
  | lt : LtRel 2

/-- The language of calculating with `<` added. -/
abbrev fieldLang : Language.{0, 0} := Calc LtRel

/-- The formula `s < t`. -/
def lt (s t : Term fieldLang) : Formula fieldLang := .rel (k := 2) LtRel.lt ![s, t]

/-- The structure for this language given by `0`, `1`, `+`, `·` and `<` of `M`. -/
def fieldWorld (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M] : Str fieldLang M where
  fn := calcFn M
  rel := fun r => match r with
    | .lt => {v | v 0 < v 1}

/-- The variable `x`. -/
def x : Term fieldLang := .var 0
/-- The variable `y`. -/
def y : Term fieldLang := .var 1
/-- The variable `z`. -/
def z : Term fieldLang := .var 2

/-- The axioms of ordered fields. -/
def orderedField : List (Formula fieldLang) :=
  [ -- `(x + y) + z = x + (y + z)`, `x + y = y + x`, `x + 0 = x`, `∃ y, x + y = 0`
    .all 0 (.all 1 (.all 2 (.eq (add (add x y) z) (add x (add y z))))),
    .all 0 (.all 1 (.eq (add x y) (add y x))),
    .all 0 (.eq (add x zero) x),
    .all 0 (.ex 1 (.eq (add x y) zero)),
    -- `(x · y) · z = x · (y · z)`, `x · y = y · x`, `x · 1 = x`, `¬ x = 0 → ∃ y, x · y = 1`
    .all 0 (.all 1 (.all 2 (.eq (mul (mul x y) z) (mul x (mul y z))))),
    .all 0 (.all 1 (.eq (mul x y) (mul y x))),
    .all 0 (.eq (mul x one) x),
    .all 0 (.imp (Formula.eq x zero).not (.ex 1 (.eq (mul x y) one))),
    -- `x · (y + z) = x · y + x · z`, `¬ 0 = 1`
    .all 0 (.all 1 (.all 2 (.eq (mul x (add y z)) (add (mul x y) (mul x z))))),
    (Formula.eq zero one).not,
    -- `¬ x < x`, `x < y ∧ y < z → x < z`, `x < y ∨ x = y ∨ y < x`
    .all 0 (lt x x).not,
    .all 0 (.all 1 (.all 2 (.imp (.and (lt x y) (lt y z)) (lt x z)))),
    .all 0 (.all 1 (.or (lt x y) (.or (.eq x y) (lt y x)))),
    -- `x < y → x + z < y + z`, `0 < x ∧ 0 < y → 0 < x · y`
    .all 0 (.all 1 (.all 2 (.imp (lt x y) (lt (add x z) (add y z))))),
    .all 0 (.all 1 (.imp (.and (lt zero x) (lt zero y)) (lt zero (mul x y)))) ]

/-- The axioms are true in every ordered field. -/
theorem orderedField_holds (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ φ ∈ orderedField, ∀ a, φ.Holds (fieldWorld K) a := by
  simp only [orderedField, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨fun _ => (add_assoc : ∀ x y z : K, _), fun _ => (add_comm : ∀ x y : K, _),
    fun _ => (add_zero : ∀ x : K, _), fun _ (r : K) => ⟨-r, add_neg_cancel r⟩,
    fun _ => (mul_assoc : ∀ x y z : K, _), fun _ => (mul_comm : ∀ x y : K, _),
    fun _ => (mul_one : ∀ x : K, _), fun _ (r : K) h => ⟨r⁻¹, mul_inv_cancel₀ h⟩,
    fun _ => (mul_add : ∀ x y z : K, _), fun _ => (zero_ne_one : (0 : K) ≠ 1),
    fun _ => (lt_irrefl : ∀ x : K, _), fun _ (_ _ _ : K) h => lt_trans h.1 h.2,
    fun _ => (lt_trichotomy : ∀ x y : K, _), fun _ (_ _ t : K) h => add_lt_add_left h t,
    fun _ (_ _ : K) h => mul_pos h.1 h.2⟩

/-- The claim `m4`. -/
theorem certificate :
    -- the three sentences and the commutative law are sentences
    (assoc.free = ∅ ∧ neutral.free = ∅ ∧ inverse.free = ∅ ∧ comm.free = ∅) ∧
    -- the three are true in the integers with `0` and `+`
    (∀ φ ∈ [assoc, neutral, inverse], ∀ a, φ.Holds (groupWorld (0 : ℤ) (· + ·)) a) ∧
    -- they are true in the permutations of three things with composition
    (∀ φ ∈ [assoc, neutral, inverse], ∀ a,
      φ.Holds (groupWorld (Equiv.refl (Fin 3)) fun p q => q.trans p) a) ∧
    -- where the commutative law is false: exchange the first two, and the last two
    ((∀ a, ¬ comm.Holds (groupWorld (Equiv.refl (Fin 3)) fun p q => q.trans p) a) ∧
      (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1) ≠
        (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) ∧
    -- so the commutative law is not true in all structures in which the three are true
    (¬ ∀ (M : Type) (_ : Nonempty M) (S : Str groupLang M),
      (∀ φ ∈ [assoc, neutral, inverse], ∀ a, φ.Holds S a) → ∀ a, comm.Holds S a) ∧
    -- `ℚ` and `ℝ` satisfy the axioms of ordered fields
    ((∀ φ ∈ orderedField, ∀ a, φ.Holds (fieldWorld ℚ) a) ∧
      ∀ φ ∈ orderedField, ∀ a, φ.Holds (fieldWorld ℝ) a) ∧
    -- `∃ y, y · y = 1 + 1` is false in the first and true in the second
    ((∀ a, ¬ squareIsTwo.Holds (fieldWorld ℚ) a) ∧ ∀ a, squareIsTwo.Holds (fieldWorld ℝ) a) ∧
    -- so neither it nor its negation is true in all structures in which these axioms are true
    ∀ ψ ∈ [squareIsTwo, squareIsTwo.not], ¬ ∀ (M : Type) (_ : Nonempty M) (S : Str fieldLang M),
      (∀ φ ∈ orderedField, ∀ a, φ.Holds S a) → ∀ a, ψ.Holds S a := by
  have hP : ∀ φ ∈ [assoc, neutral, inverse], ∀ a,
      φ.Holds (groupWorld (Equiv.refl (Fin 3)) fun p q => q.trans p) a := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun _ p => ⟨p.symm, Equiv.symm_trans_self p, Equiv.self_trans_symm p⟩⟩
  have hne : (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1) ≠
      (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2) := by decide
  have hC : ∀ a, ¬ comm.Holds (groupWorld (Equiv.refl (Fin 3)) fun p q => q.trans p) a :=
    fun a h => hne (h (Equiv.swap 0 1) (Equiv.swap 1 2))
  have hQ : ∀ a, ¬ squareIsTwo.Holds (fieldWorld ℚ) a := fun a ⟨r, h⟩ => rat_ne r h
  have hR : ∀ a, squareIsTwo.Holds (fieldWorld ℝ) a :=
    fun a => ⟨√2, (real_iff _).2 (Or.inl rfl)⟩
  refine ⟨group_sentences, ?_, hP, ⟨hC, hne⟩,
    fun h => hC (fun _ => Equiv.refl _) (h _ ⟨Equiv.refl _⟩ _ hP _),
    ⟨orderedField_holds ℚ, orderedField_holds ℝ⟩, ⟨hQ, hR⟩, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ => (add_assoc : ∀ x y z : ℤ, _), fun _ (r : ℤ) => ⟨add_zero r, zero_add r⟩,
      fun _ (r : ℤ) => ⟨-r, add_neg_cancel r, neg_add_cancel r⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun h => hQ (fun _ => 0) (h ℚ ⟨0⟩ _ (orderedField_holds ℚ) _),
      fun h => h ℝ ⟨0⟩ _ (orderedField_holds ℝ) (fun _ => 0) (hR _)⟩

end Arche.Developments.SquareIsTwo.Claim4
