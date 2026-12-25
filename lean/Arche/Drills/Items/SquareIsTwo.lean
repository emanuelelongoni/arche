import Arche.Lessons.First.W1Sentences.Semantics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.logic.sentences.truth.square-is-two.yaml`.

Terms, formulas, free variables, truth and insertion are those of the certificates of the atoms
`logic.sentences.language`, `logic.sentences.truth` and `logic.sentences.substitution`. Variables keep their
names, so an inserted variable can be caught. Only for the first drill, which asks what is a formula at all,
rows of signs are needed that need not be formulas; they are defined here.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.SquareIsTwo

open scoped NNReal
open Function Arche.Lessons.First.W1Sentences.Syntax Arche.Lessons.First.W1Sentences.Semantics

universe u

/-! ### Rows of signs -/

/-- The signs of the language of calculating. Variables are numbered. -/
inductive Sign
  | var : ℕ → Sign
  | zero | one | plus | times | eq | not | and | or | imp | all | ex | left | right
  deriving DecidableEq

/-- The rows of signs that are terms. Brackets may be set around any term and may be left out, so that no
row is refused only because of its brackets. -/
inductive IsTerm : List Sign → Prop
  | var (x : ℕ) : IsTerm [.var x]
  | zero : IsTerm [.zero]
  | one : IsTerm [.one]
  | plus {s t : List Sign} : IsTerm s → IsTerm t → IsTerm (s ++ .plus :: t)
  | times {s t : List Sign} : IsTerm s → IsTerm t → IsTerm (s ++ .times :: t)
  | brackets {s : List Sign} : IsTerm s → IsTerm (.left :: s ++ [.right])

/-- The rows of signs that are formulas, with the same freedom for brackets. -/
inductive IsFormula : List Sign → Prop
  | eq {s t : List Sign} : IsTerm s → IsTerm t → IsFormula (s ++ .eq :: t)
  | not {p : List Sign} : IsFormula p → IsFormula (.not :: p)
  | and {p q : List Sign} : IsFormula p → IsFormula q → IsFormula (p ++ .and :: q)
  | or {p q : List Sign} : IsFormula p → IsFormula q → IsFormula (p ++ .or :: q)
  | imp {p q : List Sign} : IsFormula p → IsFormula q → IsFormula (p ++ .imp :: q)
  | all (x : ℕ) {p : List Sign} : IsFormula p → IsFormula (.all :: .var x :: p)
  | ex (x : ℕ) {p : List Sign} : IsFormula p → IsFormula (.ex :: .var x :: p)
  | brackets {p : List Sign} : IsFormula p → IsFormula (.left :: p ++ [.right])

/-- How many signs `∧`, `∨`, `→` a row contains. -/
def joints (l : List Sign) : ℕ := l.count .and + l.count .or + l.count .imp

/-- A term contains no equality sign and none of `∧`, `∨`, `→`. -/
theorem IsTerm.count {l : List Sign} (h : IsTerm l) : l.count .eq = 0 ∧ joints l = 0 := by
  induction h <;> simp_all [joints, List.count_append]

/-- A formula contains one equality sign more than signs `∧`, `∨`, `→`. -/
theorem IsFormula.count {l : List Sign} (h : IsFormula l) : l.count .eq = joints l + 1 := by
  induction h with
  | eq hs ht =>
    have := hs.count
    have := ht.count
    simp_all [joints, List.count_append]
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ =>
    simp only [joints, List.count_append, List.count_cons, h₁, h₂]
    simp
    omega
  | _ => simp_all [joints, List.count_append]

/-- `formula-or-not`. With `x` and `y` numbered `0` and `1`: `x · x + 1` is no formula, but a term;
`x · x = 1 + 1` is a formula, an equation between two terms; `∃ x x = x · x` is a formula, a quantifier in
front of an equation; `∀ x (x + 1)` is no formula, and what stands behind the quantifier is a term;
`(x = 0) + (y = 0)` is neither a formula nor a term, and `x = 0` and `y = 0` are formulas. -/
theorem formula_or_not :
    (¬ IsFormula [.var 0, .times, .var 0, .plus, .one] ∧
      IsTerm [.var 0, .times, .var 0, .plus, .one]) ∧
    (IsFormula [.var 0, .times, .var 0, .eq, .one, .plus, .one] ∧
      IsTerm [.var 0, .times, .var 0] ∧ IsTerm [.one, .plus, .one]) ∧
    (IsFormula [.ex, .var 0, .var 0, .eq, .var 0, .times, .var 0] ∧
      IsFormula [.var 0, .eq, .var 0, .times, .var 0]) ∧
    (¬ IsFormula [.all, .var 0, .left, .var 0, .plus, .one, .right] ∧
      IsTerm [.left, .var 0, .plus, .one, .right]) ∧
    (¬ IsFormula [.left, .var 0, .eq, .zero, .right, .plus, .left, .var 1, .eq, .zero, .right] ∧
      ¬ IsTerm [.left, .var 0, .eq, .zero, .right, .plus, .left, .var 1, .eq, .zero, .right] ∧
      IsFormula [.var 0, .eq, .zero] ∧ IsFormula [.var 1, .eq, .zero]) := by
  have sq : IsTerm [.var 0, .times, .var 0] := .times (.var 0) (.var 0)
  have two : IsTerm [.one, .plus, .one] := .plus .one .one
  have e : IsFormula [.var 0, .eq, .var 0, .times, .var 0] := .eq (.var 0) sq
  refine ⟨⟨fun h => ?_, .plus sq .one⟩, ⟨.eq sq two, sq, two⟩, ⟨.ex 0 e, e⟩,
    ⟨fun h => ?_, .brackets (.plus (.var 0) .one)⟩,
    fun h => ?_, fun h => ?_, .eq (.var 0) .zero, .eq (.var 1) .zero⟩
  · exact absurd h.count (by decide)
  · exact absurd h.count (by decide)
  · exact absurd h.count (by decide)
  · exact absurd h.count.1 (by decide)

/-! ### The language of calculating and its structures -/

/-- The constants `0` and `1` and the function symbols `+` and `·` with two places. -/
inductive CalcSymbol : ℕ → Type
  | zero : CalcSymbol 0
  | one : CalcSymbol 0
  | plus : CalcSymbol 2
  | times : CalcSymbol 2

/-- The language of calculating. It has no relation symbols. -/
def Calc : Language.{0, 0} := ⟨CalcSymbol, fun _ => Empty⟩

/-- The term `0`. -/
def zero : Term Calc := .app (k := 0) CalcSymbol.zero ![]
/-- The term `1`. -/
def one : Term Calc := .app (k := 0) CalcSymbol.one ![]
/-- The term `s + t`. -/
def plus (s t : Term Calc) : Term Calc := .app (k := 2) CalcSymbol.plus ![s, t]
/-- The term `s · t`. -/
def times (s t : Term Calc) : Term Calc := .app (k := 2) CalcSymbol.times ![s, t]

/-- The variable `x`, with the number `0`. -/
def x : Term Calc := .var 0
/-- The variable `y`, with the number `1`. -/
def y : Term Calc := .var 1
/-- The variable `z`, with the number `2`. -/
def z : Term Calc := .var 2
/-- The variable `w`, with the number `3`. -/
def w : Term Calc := .var 3

@[simp] theorem vars_zero : zero.vars = ∅ := by ext; simp [zero, Term.vars]
@[simp] theorem vars_one : one.vars = ∅ := by ext; simp [one, Term.vars]
@[simp] theorem vars_plus (s t : Term Calc) : (plus s t).vars = s.vars ∪ t.vars := by
  ext; simp [plus, Term.vars, Fin.exists_fin_two]
@[simp] theorem vars_times (s t : Term Calc) : (times s t).vars = s.vars ∪ t.vars := by
  ext; simp [times, Term.vars, Fin.exists_fin_two]
@[simp] theorem vars_x : x.vars = {0} := rfl
@[simp] theorem vars_y : y.vars = {1} := rfl
@[simp] theorem vars_z : z.vars = {2} := rfl
@[simp] theorem vars_w : w.vars = {3} := rfl

/-- A set with `0`, `1`, `+` and `·` as a structure in which the signs have their usual meaning. -/
def usual (M : Type u) [Zero M] [One M] [Add M] [Mul M] : Str Calc M where
  fn := fun f => match f with
    | CalcSymbol.zero => fun _ => 0
    | CalcSymbol.one => fun _ => 1
    | CalcSymbol.plus => fun m => m 0 + m 1
    | CalcSymbol.times => fun m => m 0 * m 1
  rel := fun R => nomatch R

/-- Clock arithmetic with `q ≥ 2` hours: the numbers `0, …, q - 1`; one adds or multiplies and takes the
remainder on division by `q`. -/
def clock (q : ℕ) (hq : 2 ≤ q := by norm_num) : Str Calc (Fin q) where
  fn := fun f => match f with
    | CalcSymbol.zero => fun _ => ⟨0, by omega⟩
    | CalcSymbol.one => fun _ => ⟨1, by omega⟩
    | CalcSymbol.plus => fun m => ⟨((m 0 : ℕ) + (m 1 : ℕ)) % q, Nat.mod_lt _ (by omega)⟩
    | CalcSymbol.times => fun m => ⟨((m 0 : ℕ) * (m 1 : ℕ)) % q, Nat.mod_lt _ (by omega)⟩
  rel := fun R => nomatch R

/-- The formula is true in the structure, for every assignment. -/
def TrueIn {M : Type u} (S : Str Calc M) (φ : Formula Calc) : Prop := ∀ a : ℕ → M, φ.Holds S a

/-- The formula is false in the structure, for every assignment. -/
def FalseIn {M : Type u} (S : Str Calc M) (φ : Formula Calc) : Prop := ∀ a : ℕ → M, ¬ φ.Holds S a

/-! ### Free or bound -/

/-- The part `y · y = x` of the formula in `which-are-free`. -/
def firstPart : Formula Calc := .eq (times y y) x
/-- The part `∀ w w · z = z · w`. -/
def secondPart : Formula Calc := .all 3 (.eq (times w z) (times z w))
/-- The part `¬ x = y`. -/
def lastPart : Formula Calc := (Formula.eq x y).not

/-- `which-are-free`. In `∃ y (y · y = x ∧ ∀ w w · z = z · w) ∧ ¬ x = y` exactly `x`, `y` and `z` have a
free occurrence, and `w` has none. No quantifier has the letter `x` or `z`. In the part with `∃ y` the
variable `y` is not free, but in `¬ x = y` it is. And `w` occurs in no part but the one with `∀ w`. -/
theorem which_are_free :
    let ψ : Formula Calc := .ex 1 (firstPart.and secondPart)
    let φ : Formula Calc := ψ.and lastPart
    (0 ∈ φ.free ∧ 1 ∈ φ.free ∧ 2 ∈ φ.free ∧ 3 ∉ φ.free) ∧ φ.free = {0, 1, 2} ∧
    quantified φ = {1, 3} ∧
    (1 ∉ ψ.free ∧ 1 ∈ lastPart.free) ∧
    (3 ∈ occurs secondPart ∧ 3 ∉ occurs firstPart ∧ 3 ∉ occurs lastPart ∧ 3 ∉ secondPart.free) := by
  intro ψ φ
  have h : φ.free = {0, 1, 2} := by
    ext n
    simp only [φ, ψ, firstPart, secondPart, lastPart, Formula.not, Formula.free, vars_times, vars_x,
      vars_y, vars_z, vars_w, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_empty_iff_false]
    rcases n with _ | _ | _ | _ | n <;> simp
  refine ⟨by simp [h], h, ?_, ?_, ?_⟩
  · ext n
    simp [φ, ψ, firstPart, secondPart, lastPart, Formula.not, quantified]
  · simp [ψ, firstPart, secondPart, lastPart, Formula.not, Formula.free]
  · simp [firstPart, secondPart, lastPart, Formula.not, Formula.free, occurs]

/-! ### One sentence, many worlds -/

/-- The sentence `∃ y y · y = 1 + 1`. -/
def squareIsTwo : Formula Calc := .ex 1 (.eq (times y y) (plus one one))

theorem holds_squareIsTwo {M : Type u} [Zero M] [One M] [Add M] [Mul M] (a : ℕ → M) :
    squareIsTwo.Holds (usual M) a ↔ ∃ m : M, m * m = 1 + 1 := Iff.rfl

theorem holds_squareIsTwo_clock {q : ℕ} (hq : 2 ≤ q) (a : ℕ → Fin q) :
    squareIsTwo.Holds (clock q hq) a ↔ ∃ m : Fin q, (m * m : ℕ) % q = (1 + 1) % q :=
  exists_congr fun _ => Fin.ext_iff

/-- `square-is-two`. The sentence `∃ y y · y = 1 + 1` is true in the real numbers that are at least `0`,
false on the clocks with 3 and with 4 hours, and true on the clocks with 14 and with 17 hours. The rest are the
reasons: the square of `√2`, which is at least `0`, is `2`; `4 · 4 = 16` leaves the remainder `2` on division
by `14`, and `6 · 6 = 36` on division by `17`; the squares on the clock with 3 hours are `0, 1, 1`, and on the
clock with 4 hours `0, 1, 0, 1`; and on both of these clocks `1 + 1` is `2`. -/
theorem square_is_two :
    squareIsTwo.free = ∅ ∧
    TrueIn (usual ℝ≥0) squareIsTwo ∧
    FalseIn (clock 3) squareIsTwo ∧ FalseIn (clock 4) squareIsTwo ∧
    TrueIn (clock 14) squareIsTwo ∧ TrueIn (clock 17) squareIsTwo ∧
    (0 ≤ √2 ∧ √2 * √2 = (1 + 1 : ℝ)) ∧
    (4 * 4 = 16 ∧ 16 % 14 = 2) ∧ (6 * 6 = 36 ∧ 36 % 17 = 2) ∧
    (List.range 3).map (fun n => n * n % 3) = [0, 1, 1] ∧
    (List.range 4).map (fun n => n * n % 4) = [0, 1, 0, 1] ∧
    ((1 + 1) % 3 = 2 ∧ (1 + 1) % 4 = 2) := by
  have r : √2 * √2 = (1 + 1 : ℝ) := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨?_, fun a => (holds_squareIsTwo a).2 ⟨⟨√2, Real.sqrt_nonneg 2⟩, NNReal.eq r⟩,
    fun a h => ?_, fun a h => ?_, fun a => ?_, fun a => ?_, ⟨Real.sqrt_nonneg 2, r⟩,
    by norm_num, by norm_num, by decide, by decide, by norm_num⟩
  · simp [squareIsTwo, Formula.free]
  · exact absurd ((holds_squareIsTwo_clock _ a).1 h) (by decide)
  · exact absurd ((holds_squareIsTwo_clock _ a).1 h) (by decide)
  · exact (holds_squareIsTwo_clock _ a).2 ⟨4, rfl⟩
  · exact (holds_squareIsTwo_clock _ a).2 ⟨6, rfl⟩

/-- The formula `∃ y y · y = x`. -/
def isSquare : Formula Calc := .ex 1 (.eq (times y y) x)

/-- The elements of the clock with `q` hours for which `∃ y y · y = x` is true, if they are given to `x`.
The other variables have the elements that `a` gives them. -/
def squares (q : ℕ) (hq : 2 ≤ q) (a : ℕ → Fin q) : Set (Fin q) :=
  {m | isSquare.Holds (clock q hq) (update a 0 m)}

theorem squares_eq {q : ℕ} (hq : 2 ≤ q) (a : ℕ → Fin q) :
    squares q hq a = ↑(Finset.univ.filter fun m : Fin q => ∃ n : Fin q, (n * n : ℕ) % q = m) := by
  ext m
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ => Fin.ext_iff

/-- `how-many-squares`. The formula `∃ y y · y = x` is true for 4 elements `x` on the clock with 7 hours,
for 3 on the clock with 5 hours and for 3 on the clock with 8 hours. They are `0, 1, 2, 4`, then `0, 1, 4`,
and again `0, 1, 4`; the squares of `0, …, 7` on the clock with 8 hours are `0, 1, 4, 1, 0, 1, 4, 1`. -/
theorem how_many_squares :
    (∀ a, (squares 7 (by norm_num) a).ncard = 4 ∧ squares 7 (by norm_num) a = {0, 1, 2, 4}) ∧
    (∀ a, (squares 5 (by norm_num) a).ncard = 3 ∧ squares 5 (by norm_num) a = {0, 1, 4}) ∧
    (∀ a, (squares 8 (by norm_num) a).ncard = 3 ∧ squares 8 (by norm_num) a = {0, 1, 4}) ∧
    (List.range 8).map (fun n => n * n % 8) = [0, 1, 4, 1, 0, 1, 4, 1] := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, by decide⟩
  · rw [squares_eq, Set.ncard_coe_finset]
    exact ⟨by decide, by rw [show Finset.univ.filter _ = ({0, 1, 2, 4} : Finset (Fin 7)) by decide]; simp⟩
  · rw [squares_eq, Set.ncard_coe_finset]
    exact ⟨by decide, by rw [show Finset.univ.filter _ = ({0, 1, 4} : Finset (Fin 5)) by decide]; simp⟩
  · rw [squares_eq, Set.ncard_coe_finset]
    exact ⟨by decide, by rw [show Finset.univ.filter _ = ({0, 1, 4} : Finset (Fin 8)) by decide]; simp⟩

/-- The sentence `∀ x ∃ y x + y = 0`. -/
def cancels : Formula Calc := .all 0 (.ex 1 (.eq (plus x y) zero))

theorem holds_cancels {M : Type u} [Zero M] [One M] [Add M] [Mul M] (a : ℕ → M) :
    cancels.Holds (usual M) a ↔ ∀ m : M, ∃ n : M, m + n = 0 := Iff.rfl

/-- `something-to-cancel`. The sentence `∀ x ∃ y x + y = 0` is false in the natural numbers (with `0`), true
in the integers, false in the real numbers that are at least `0`, and true on the clock with 5 hours. The rest
are the reasons: `-x` in the integers; `5 - x`, and `0` for `x = 0`, on the clock; and no sum `1 + y` is `0`
in the natural numbers or in the real numbers that are at least `0`. -/
theorem something_to_cancel :
    cancels.free = ∅ ∧
    FalseIn (usual ℕ) cancels ∧ TrueIn (usual ℤ) cancels ∧
    FalseIn (usual ℝ≥0) cancels ∧ TrueIn (clock 5) cancels ∧
    (∀ n : ℤ, n + -n = 0) ∧
    ((0 + 0) % 5 = 0 ∧ ∀ n : ℕ, 0 < n → n < 5 → 5 - n < 5 ∧ (n + (5 - n)) % 5 = 0) ∧
    (∀ n : ℕ, 1 + n ≠ 0) ∧ (∀ r : ℝ≥0, 1 + r ≠ 0) := by
  have hr : ∀ r : ℝ≥0, 1 + r ≠ 0 := fun r h => by
    have h1 : (1 : ℝ) + r = 0 := by exact_mod_cast h
    linarith [r.2]
  refine ⟨?_, fun a h => ?_, fun a => (holds_cancels a).2 fun n => ⟨-n, add_neg_cancel n⟩,
    fun a h => ?_, fun a m => ?_, add_neg_cancel, ⟨rfl, fun n _ _ => by omega⟩, fun n => by omega, hr⟩
  · ext n
    simp only [cancels, Formula.free, vars_plus, vars_x, vars_y, vars_zero, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false]
    rcases n with _ | _ | n <;> simp
  · obtain ⟨n, hn⟩ := (holds_cancels a).1 h 1
    omega
  · obtain ⟨n, hn⟩ := (holds_cancels a).1 h 1
    exact hr n hn
  · have h : ∀ m : Fin 5, ∃ n : Fin 5, ((m : ℕ) + n) % 5 = 0 := by decide
    obtain ⟨n, hn⟩ := h m
    exact ⟨n, Fin.ext hn⟩

/-! ### Will it be caught? -/

/-- The formula `∃ y y + y = x`. -/
def isDouble : Formula Calc := .ex 1 (.eq (plus y y) x)

/-- `t` may be put in place of `x` in `∃ y y + y = x`: in every structure and for every assignment the new
formula is true exactly if `∃ y y + y = x` is true after `x` was given the value of `t`. -/
def MayInsert (t : Term Calc) : Prop :=
  ∀ (M : Type u) (S : Str Calc M) (a : ℕ → M),
    (isDouble.subst 0 t).Holds S a ↔ isDouble.Holds S (update a 0 (t.value S a))

/-- Inserting `t` into `∃ y y + y = x` gives `∃ y y + y = t`. -/
theorem isDouble_subst (t : Term Calc) : isDouble.subst 0 t = .ex 1 (.eq (plus y y) t) := by
  have h : Term.subst 0 t (plus y y) = plus y y :=
    congrArg (Term.app (L := Calc) (k := 2) CalcSymbol.plus) (funext fun i => by fin_cases i <;> rfl)
  exact congrArg (fun s => Formula.ex 1 (.eq s t)) h

/-- `t` is free for `x` in `∃ y y + y = x` exactly if `y` does not occur in `t`. -/
theorem isDouble_freeFor (t : Term Calc) : isDouble.FreeFor 0 t ↔ 1 ∉ t.vars := by
  constructor
  · exact fun h => (h (by simp [Formula.free])).1
  · exact fun h _ => ⟨h, trivial⟩

/-- `safe-to-insert`. `z`, `z + z` and `1` may be put in place of `x` in `∃ y y + y = x`, and `y` and `y + 1`
may not; "every structure" is taken in any universe where a term may be inserted, and the natural numbers
refute the other two. The rest are the reasons: the formula says of `x` that it is `m + m` for some `m`; `t` is
caught exactly if `y` occurs in it; with `y` one gets `∃ y y + y = y`, which is true in the natural numbers
whatever `y` was given, because of `0`, though `1` is not twice something; with `y + 1` one gets
`∃ y y + y = y + 1`, which is true there whatever `y` was given, because of `1`, though `0 + 1` is not twice
something. -/
theorem safe_to_insert :
    (MayInsert.{u} z ∧ ¬ MayInsert.{0} y ∧ MayInsert.{u} (plus z z) ∧
      ¬ MayInsert.{0} (plus y one) ∧ MayInsert.{u} one) ∧
    (∀ (M : Type u) [Zero M] [One M] [Add M] [Mul M] (a : ℕ → M),
      isDouble.Holds (usual M) a ↔ ∃ m, m + m = a 0) ∧
    (∀ t : Term Calc, (isDouble.FreeFor 0 t ↔ 1 ∉ t.vars) ∧ (1 ∉ t.vars → MayInsert.{u} t)) ∧
    (1 ∉ z.vars ∧ 1 ∈ y.vars ∧ 1 ∉ (plus z z).vars ∧ 1 ∈ (plus y one).vars ∧ 1 ∉ one.vars) ∧
    (isDouble.subst 0 y = .ex 1 (.eq (plus y y) y) ∧ 0 + 0 = 0 ∧
      TrueIn (usual ℕ) (isDouble.subst 0 y)) ∧
    (isDouble.subst 0 (plus y one) = .ex 1 (.eq (plus y y) (plus y one)) ∧
      TrueIn (usual ℕ) (isDouble.subst 0 (plus y one))) ∧
    (¬ ∃ m : ℕ, m + m = 1) := by
  have safe : ∀ t : Term Calc, 1 ∉ t.vars → MayInsert.{u} t := fun t h M S a =>
    substitution S isDouble 0 t ((isDouble_freeFor t).2 h) a
  have v : 1 ∉ z.vars ∧ 1 ∈ y.vars ∧ 1 ∉ (plus z z).vars ∧ 1 ∈ (plus y one).vars ∧
      1 ∉ one.vars := by simp
  have hy : TrueIn (usual ℕ) (isDouble.subst 0 y) := fun a => by
    rw [isDouble_subst]; exact ⟨0, rfl⟩
  have hy1 : TrueIn (usual ℕ) (isDouble.subst 0 (plus y one)) := fun a => by
    rw [isDouble_subst]; exact ⟨1, rfl⟩
  have odd : ¬ ∃ m : ℕ, m + m = 1 := by rintro ⟨m, hm⟩; omega
  exact ⟨⟨safe _ v.1, fun h => odd ((h ℕ (usual ℕ) fun _ => 1).1 (hy _)), safe _ v.2.2.1,
      fun h => odd ((h ℕ (usual ℕ) fun _ => 0).1 (hy1 _)), safe _ v.2.2.2.2⟩,
    fun M _ _ _ _ a => Iff.rfl, fun t => ⟨isDouble_freeFor t, safe t⟩, v,
    ⟨isDouble_subst y, rfl, hy⟩, ⟨isDouble_subst _, hy1⟩, odd⟩

/-- The sum `S(n) = (n + 1) + (n + 2) + (n + 3)`, written with the summation sign. -/
noncomputable def S (n : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 3, (n + (k : ℕ))

/-- `letters-under-a-sum`. The three numbers are `12`, `21` and `12`. For every real number `n` one has
`S(n) = (n + 1) + (n + 2) + (n + 3) = 3 n + 6`; the last sum is `2 + 4 + 6`; and if `k` has a value outside,
`S(k)` is equal to the last sum exactly if this value is `2`. -/
theorem letters_under_a_sum :
    (S 2 = 12 ∧ (∀ k : ℝ, k = 5 → S k = 21) ∧
      ∑ k ∈ Finset.Icc 1 3, ((k : ℕ) + (k : ℕ) : ℝ) = 12) ∧
    (∀ n : ℝ, S n = (n + 1) + (n + 2) + (n + 3) ∧ S n = 3 * n + 6) ∧
    ∑ k ∈ Finset.Icc 1 3, ((k : ℕ) + (k : ℕ) : ℝ) = 2 + 4 + 6 ∧
    ∀ k : ℝ, S k = ∑ k ∈ Finset.Icc 1 3, ((k : ℕ) + (k : ℕ) : ℝ) ↔ k = 2 := by
  have e : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have h1 : ∀ n : ℝ, S n = (n + 1) + (n + 2) + (n + 3) := fun n => by
    simp [S, e]; ring
  have h2 : ∀ n : ℝ, S n = 3 * n + 6 := fun n => by rw [h1]; ring
  have h3 : ∑ k ∈ Finset.Icc 1 3, ((k : ℕ) + (k : ℕ) : ℝ) = 12 := by
    simp [e]; norm_num
  refine ⟨⟨by rw [h2]; norm_num, fun k hk => by rw [h2, hk]; norm_num, h3⟩,
    fun n => ⟨h1 n, h2 n⟩, by rw [h3]; norm_num, fun k => ?_⟩
  rw [h2, h3]
  constructor <;> intro h <;> linarith

end Arche.Drills.Items.SquareIsTwo
