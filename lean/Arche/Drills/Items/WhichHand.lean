import Arche.Lessons.First.W1Sentences.Symmetry
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhichHand

/-!
Certificates for the drills of
`library/drills/dev.logic.sentences.symmetry.which-hand.yaml`.

Formulas, structures, truth, automorphisms (`IsIso S S h`) and definable subsets (`DefinableSet`) are
those of the certificates of the atoms, in `Arche.Lessons.First.W1Sentences`. The variables `x, y, z` of
the drills are the numbers `0, 1, 2`. `ordStr X` is the set `X` with the one relation `<`.
-/

open Function Arche.Lessons.First.W1Sentences Syntax Symmetry

/-! ### The same or not? -/

/-- Drill `dev.logic.sentences.symmetry.which-hand/which-shifts-respect`. A map is an automorphism of
the ordered integers exactly if it is bijective and `x < y` holds exactly if `h x < h y`. Options 0, 3
and 4 are automorphisms, 1 and 2 are not. Then the reasons: every shift is one; `x ↦ -x` turns the order
round; `x ↦ 2x` respects the order, but does not reach `1`. -/
theorem which_shifts_respect :
    (∀ h : ℤ → ℤ, IsIso (ordStr ℤ) (ordStr ℤ) h ↔ Bijective h ∧ ∀ x y, x < y ↔ h x < h y) ∧
    (IsIso (ordStr ℤ) (ordStr ℤ) (fun x => x + 3) ∧
      ¬ IsIso (ordStr ℤ) (ordStr ℤ) (fun x => -x) ∧
      ¬ IsIso (ordStr ℤ) (ordStr ℤ) (fun x => 2 * x) ∧
      IsIso (ordStr ℤ) (ordStr ℤ) (fun x => x - 5) ∧
      IsIso (ordStr ℤ) (ordStr ℤ) (fun x => x)) ∧
    (∀ n : ℤ, IsIso (ordStr ℤ) (ordStr ℤ) fun x => x + n) ∧
    (∀ x y : ℤ, x < y ↔ -y < -x) ∧
    (∀ x y : ℤ, x < y ↔ 2 * x < 2 * y) ∧ ∀ x : ℤ, 2 * x ≠ 1 := by
  refine ⟨fun h => ord_iso_iff, ⟨shift_iso 3, fun h => ?_, fun h => ?_, ?_, ?_⟩, shift_iso,
    fun x y => by omega, fun x y => by omega, fun x => by omega⟩
  · have := ((ord_iso_iff.1 h).2 0 1).1 (by norm_num)
    norm_num at this
  · obtain ⟨x, hx⟩ := h.bij.surjective 1
    have : 2 * x = 1 := hx
    omega
  · simpa only [sub_eq_add_neg] using shift_iso (-5)
  · simpa only [add_zero] using shift_iso 0

/-- The four sentences of the next drill, in its order. The second is "between any two there is a
third". -/
def tell : Fin 4 → Formula Ord := ![
  .ex 0 (.all 1 (.or (.eq (.var 0) (.var 1)) (ltF 0 1))),
  .all 0 (.all 1 (.imp (ltF 0 1) (.ex 2 (.and (ltF 0 2) (ltF 2 1))))),
  .all 0 (.ex 1 (ltF 0 1)),
  .ex 0 (.ex 1 (.and (ltF 0 1) (.not (.ex 2 (.and (ltF 0 2) (ltF 2 1))))))]

/-- What the four sentences say in any set with a relation `<`. -/
theorem holds_tell {X : Type} [LT X] (a : ℕ → X) :
    ((tell 0).Holds (ordStr X) a ↔ ∃ x : X, ∀ y, x = y ∨ x < y) ∧
    ((tell 1).Holds (ordStr X) a ↔ ∀ x y : X, x < y → ∃ z, x < z ∧ z < y) ∧
    ((tell 2).Holds (ordStr X) a ↔ ∀ x : X, ∃ y, x < y) ∧
    ((tell 3).Holds (ordStr X) a ↔ ∃ x y : X, x < y ∧ ¬ ∃ z, x < z ∧ z < y) := by
  simp [tell, Formula.Holds, Formula.not, holds_ltF, Term.value]

/-- Drill `dev.logic.sentences.symmetry.which-hand/sentences-that-tell`. The four are sentences: they
have no free variable. "True in exactly one of `ℤ` and `ℚ`" holds for options 1 and 3 and fails for 0 and
2. Option 0 is false in both, option 1 is true only in `ℚ`, option 2 is true in both, option 3 is true
only in `ℤ`. Then the reasons: no integer lies between `0` and `1`; and option 3 is the denial of
option 1 in every set with a relation `<`. -/
theorem sentences_that_tell :
    (∀ i, (tell i).free = ∅) ∧
    (∀ (a : ℕ → ℤ) (b : ℕ → ℚ) (i : Fin 4),
      Xor ((tell i).Holds (ordStr ℤ) a) ((tell i).Holds (ordStr ℚ) b) ↔ i = 1 ∨ i = 3) ∧
    (∀ (a : ℕ → ℤ) (b : ℕ → ℚ),
      (¬ (tell 0).Holds (ordStr ℤ) a ∧ ¬ (tell 0).Holds (ordStr ℚ) b) ∧
      (¬ (tell 1).Holds (ordStr ℤ) a ∧ (tell 1).Holds (ordStr ℚ) b) ∧
      ((tell 2).Holds (ordStr ℤ) a ∧ (tell 2).Holds (ordStr ℚ) b) ∧
      ((tell 3).Holds (ordStr ℤ) a ∧ ¬ (tell 3).Holds (ordStr ℚ) b)) ∧
    (¬ ∃ z : ℤ, 0 < z ∧ z < 1) ∧
    ∀ (X : Type) (_ : LT X) (a : ℕ → X),
      (tell 3).Holds (ordStr X) a ↔ ¬ (tell 1).Holds (ordStr X) a := by
  have gap : ¬ ∃ z : ℤ, 0 < z ∧ z < 1 := by
    rintro ⟨z, h⟩
    omega
  have deny : ∀ (X : Type) (_ : LT X) (a : ℕ → X),
      (tell 3).Holds (ordStr X) a ↔ ¬ (tell 1).Holds (ordStr X) a := by
    intro X _ a
    rw [(holds_tell a).2.1, (holds_tell a).2.2.2]
    push Not
    rfl
  have table : ∀ (a : ℕ → ℤ) (b : ℕ → ℚ),
      (¬ (tell 0).Holds (ordStr ℤ) a ∧ ¬ (tell 0).Holds (ordStr ℚ) b) ∧
      (¬ (tell 1).Holds (ordStr ℤ) a ∧ (tell 1).Holds (ordStr ℚ) b) ∧
      ((tell 2).Holds (ordStr ℤ) a ∧ (tell 2).Holds (ordStr ℚ) b) ∧
      ((tell 3).Holds (ordStr ℤ) a ∧ ¬ (tell 3).Holds (ordStr ℚ) b) := by
    intro a b
    have z1 : ¬ (tell 1).Holds (ordStr ℤ) a := by
      rw [(holds_tell a).2.1]
      exact fun h => gap (h 0 1 one_pos)
    have q1 : (tell 1).Holds (ordStr ℚ) b :=
      (holds_tell b).2.1.2 fun x y h => exists_between h
    refine ⟨⟨?_, ?_⟩, ⟨z1, q1⟩, ⟨?_, ?_⟩, (deny _ _ a).2 z1, fun h => (deny _ _ b).1 h q1⟩
    · rw [(holds_tell a).1]
      rintro ⟨x, h⟩
      rcases h (x - 1) with h | h <;> linarith
    · rw [(holds_tell b).1]
      rintro ⟨x, h⟩
      rcases h (x - 1) with h | h <;> linarith
    · exact (holds_tell a).2.2.1.2 fun x => ⟨x + 1, by linarith⟩
    · exact (holds_tell b).2.2.1.2 fun x => ⟨x + 1, by linarith⟩
  refine ⟨fun i => ?_, fun a b i => ?_, table, gap, deny⟩
  · ext z
    fin_cases i <;>
      simp only [tell, Formula.not, Formula.free, free_ltF, Term.vars, Set.mem_sdiff, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> tauto
  · obtain ⟨h0, h1, h2, h3⟩ := table a b
    fin_cases i <;> simp [Xor, h0, h1, h2, h3]

/-! ### Say it with signs -/

/-- The formula `φ`, whose one free variable is `x`, defines the set `D`. -/
def Defines {L : Language} {M : Type} (S : Str L M) (φ : Formula L) (D : Set M) : Prop :=
  φ.free = {0} ∧ ∀ a : ℕ → M, a 0 ∈ D ↔ φ.Holds S a

theorem Defines.definable {L : Language} {M : Type} [Nonempty M] {S : Str L M} {φ : Formula L}
    {D : Set M} (h : Defines S φ D) : DefinableSet S D :=
  (definableSet_iff S D).2 ⟨φ, 0, h.1.subset, h.2⟩

/-- Two sets defined by the same formula are equal. -/
theorem Defines.unique {L : Language} {M : Type} {S : Str L M} {φ : Formula L} {D E : Set M}
    (h : Defines S φ D) (k : Defines S φ E) : D = E :=
  Set.ext fun m => (h.2 fun _ => m).trans (k.2 fun _ => m).symm

/-- The constants `0` and `1` as terms. -/
def zeroT : Term (Op True True) := .app (OpFn.zero trivial) Fin.elim0
def oneT : Term (Op True True) := .app (OpFn.one trivial) Fin.elim0

/-- The five formulas of the next drill, in its order. -/
def roots : Fin 5 → Formula (Op True True) := ![
  .ex 1 (.eq (times trivial (.var 1) (.var 1)) (.var 0)),
  .ex 1 (.eq (times trivial (.var 0) (.var 1)) oneT),
  .ex 1 (.eq (times trivial (times trivial (.var 1) (.var 1)) (.var 1)) (.var 0)),
  .ex 1 (.ex 2 (.eq (.var 0)
    (plus (times trivial (.var 1) (.var 1)) (times trivial (.var 2) (.var 2))))),
  .ex 1 (.eq (plus (.var 0) (times trivial (.var 1) (.var 1))) zeroT)]

theorem vars_const : zeroT.vars = ∅ ∧ oneT.vars = ∅ := by
  constructor <;> exact Set.eq_empty_of_forall_notMem fun _ h => h.choose.elim0

theorem free_roots (i : Fin 5) : (roots i).free = {0} := by
  ext z
  fin_cases i <;>
    simp only [roots, Formula.free, vars_plus, vars_times, vars_const.1, vars_const.2, Term.vars,
      Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> grind

/-- What the five formulas say of a real number. -/
theorem holds_roots (a : ℕ → ℝ) :
    ((roots 0).Holds (opStr True True ℝ) a ↔ ∃ y, y * y = a 0) ∧
    ((roots 1).Holds (opStr True True ℝ) a ↔ ∃ y, a 0 * y = 1) ∧
    ((roots 2).Holds (opStr True True ℝ) a ↔ ∃ y, y * y * y = a 0) ∧
    ((roots 3).Holds (opStr True True ℝ) a ↔ ∃ y z, a 0 = y * y + z * z) ∧
    ((roots 4).Holds (opStr True True ℝ) a ↔ ∃ y, a 0 + y * y = 0) := by
  have h0 : ∀ b, zeroT.value (opStr True True ℝ) b = 0 := fun _ => rfl
  have h1 : ∀ b, oneT.value (opStr True True ℝ) b = 1 := fun _ => rfl
  simp [roots, Formula.Holds, value_plus, value_times, h0, h1, Term.value]

/-- Every real number has a third root. -/
theorem third_root (x : ℝ) : ∃ y : ℝ, y * y * y = x := by
  have hc : Continuous fun y : ℝ => y * y * y := by fun_prop
  have h0 := abs_nonneg x
  have h1 : |x| + 1 ≤ (|x| + 1) * (|x| + 1) * (|x| + 1) := by nlinarith [mul_nonneg h0 h0]
  refine mem_range_of_exists_le_of_exists_ge hc ⟨-(|x| + 1), ?_⟩ ⟨|x| + 1, ?_⟩
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

/-- Drill `dev.logic.sentences.symmetry.which-hand/not-negative`. In the real numbers with `0`, `1`, `+`
and `·` exactly the options 0 and 3 define the set of all `x ≥ 0`. The five formulas define the sets
`x ≥ 0`, `x ≠ 0`, all of `ℝ`, `x ≥ 0` and `x ≤ 0`. The numbers `-2`, `-8` and `-1` of the notes satisfy
options 1, 2 and 4. -/
theorem not_negative :
    (∀ i, Defines (opStr True True ℝ) (roots i) {x | 0 ≤ x} ↔ i = 0 ∨ i = 3) ∧
    Defines (opStr True True ℝ) (roots 0) {x | 0 ≤ x} ∧
    Defines (opStr True True ℝ) (roots 1) {x | x ≠ 0} ∧
    Defines (opStr True True ℝ) (roots 2) Set.univ ∧
    Defines (opStr True True ℝ) (roots 3) {x | 0 ≤ x} ∧
    Defines (opStr True True ℝ) (roots 4) {x | x ≤ 0} ∧
    (∀ x : ℝ, 0 ≤ x → √x * √x = x ∧ x = √x * √x + 0 * 0) ∧
    (-2 : ℝ) * (-1 / 2) = 1 ∧ (-2 : ℝ) * (-2) * (-2) = -8 ∧ (-1 : ℝ) + 1 * 1 = 0 := by
  have d0 : Defines (opStr True True ℝ) (roots 0) {x | 0 ≤ x} := by
    refine ⟨free_roots 0, fun a => ?_⟩
    rw [(holds_roots a).1]
    exact ⟨fun h => ⟨√(a 0), Real.mul_self_sqrt h⟩, fun ⟨y, h⟩ => h ▸ mul_self_nonneg y⟩
  have d1 : Defines (opStr True True ℝ) (roots 1) {x | x ≠ 0} := by
    refine ⟨free_roots 1, fun a => ?_⟩
    rw [(holds_roots a).2.1]
    exact ⟨fun h => ⟨(a 0)⁻¹, mul_inv_cancel₀ h⟩, fun ⟨y, h⟩ h0 => by simp [h0] at h⟩
  have d2 : Defines (opStr True True ℝ) (roots 2) Set.univ := by
    refine ⟨free_roots 2, fun a => ?_⟩
    rw [(holds_roots a).2.2.1]
    exact ⟨fun _ => third_root _, fun _ => trivial⟩
  have d3 : Defines (opStr True True ℝ) (roots 3) {x | 0 ≤ x} := by
    refine ⟨free_roots 3, fun a => ?_⟩
    rw [(holds_roots a).2.2.2.1]
    exact ⟨fun h => ⟨√(a 0), 0, by rw [Real.mul_self_sqrt h]; ring⟩,
      fun ⟨y, z, h⟩ => h ▸ add_nonneg (mul_self_nonneg y) (mul_self_nonneg z)⟩
  have d4 : Defines (opStr True True ℝ) (roots 4) {x | x ≤ 0} := by
    refine ⟨free_roots 4, fun a => ?_⟩
    rw [(holds_roots a).2.2.2.2]
    constructor
    · intro h
      exact ⟨√(-a 0), by rw [Real.mul_self_sqrt (neg_nonneg.2 h)]; ring⟩
    · rintro ⟨y, h⟩
      have := mul_self_nonneg y
      exact (by linarith : a 0 ≤ 0)
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, d0, d1, d2, d3, d4,
    fun x h => ⟨Real.mul_self_sqrt h, by rw [Real.mul_self_sqrt h]; ring⟩, by norm_num, by norm_num,
    by norm_num⟩
  · have no : ∀ (j : Fin 5) (D : Set ℝ) (x : ℝ), Defines (opStr True True ℝ) (roots j) D → x ∈ D →
        x < 0 → ¬ Defines (opStr True True ℝ) (roots j) {x | 0 ≤ x} := by
      intro j D x hD hx hneg hj
      rw [hD.unique hj] at hx
      exact absurd hx (not_le.2 hneg)
    fin_cases i
    · exact Or.inl rfl
    · exact absurd h (no 1 _ (-2) d1 (by norm_num) (by norm_num))
    · exact absurd h (no 2 _ (-8) d2 trivial (by norm_num))
    · exact Or.inr rfl
    · exact absurd h (no 4 _ (-1) d4 (by norm_num) (by norm_num))
  · rintro (rfl | rfl)
    · exact d0
    · exact d3

/-! ### Who can be named? -/

/-- The integers with the one relation "`x` and `y` differ by `1`", written with the relation symbol of
the language `Ord`. -/
def nextStr : Str Ord ℤ where
  fn f := f.elim
  rel | .lt => {m | |m 0 - m 1| = 1}

/-- The only symbol of the language of multiplication: `·`, with two places. -/
inductive MulFn : ℕ → Type
  | mul : MulFn 2

/-- The language with the one sign `·`. -/
def MulL : Language where
  Fn := MulFn
  Rel _ := Empty

/-- The fractions with `·`. -/
def ratMul : Str MulL ℚ where
  fn | .mul => fun m => m 0 * m 1
  rel r := r.elim

/-- The formula `∀ y, x · y = x`. -/
def absorbs : Formula MulL := .all 1 (.eq (.app MulFn.mul ![.var 0, .var 1]) (.var 0))

/-- Drill `dev.logic.sentences.symmetry.which-hand/has-zero-a-name`. The number `0` is definable in the
options 1, 2 and 4 and not in 0 and 3. Then the reasons: the formulas "there is no smaller one",
`x + x = x` and "`x · y = x` for every `y`" define `0` in the three structures, and in the other two
`x ↦ x + 1` is an automorphism, which moves `0`. -/
theorem has_zero_a_name :
    (¬ DefinableSet (ordStr ℤ) {0} ∧
      DefinableSet (ordStr ℕ) {0} ∧
      DefinableSet (opStr False False ℤ) {0} ∧
      ¬ DefinableSet nextStr {0} ∧
      DefinableSet ratMul {0}) ∧
    Defines (ordStr ℕ) (.not (.ex 1 (ltF 1 0))) {0} ∧
    Defines (opStr False False ℤ) (.eq (plus (.var 0) (.var 0)) (.var 0)) {0} ∧
    Defines ratMul absorbs {0} ∧
    IsIso (ordStr ℤ) (ordStr ℤ) (fun x => x + 1) ∧
    IsIso nextStr nextStr (fun x => x + 1) ∧ (0 : ℤ) + 1 ≠ 0 := by
  have d1 : Defines (ordStr ℕ) (.not (.ex 1 (ltF 1 0))) {0} := by
    refine ⟨?_, fun a => (nat_order.1 a).symm⟩
    ext z
    simp only [Formula.not, Formula.free, free_ltF, Set.mem_sdiff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    grind
  have d2 : Defines (opStr False False ℤ) (.eq (plus (.var 0) (.var 0)) (.var 0)) {0} := by
    refine ⟨by simp [Formula.free, vars_plus, Term.vars], fun a => ?_⟩
    simp [Formula.Holds, value_plus, Term.value]
  have d4 : Defines ratMul absorbs {0} := by
    refine ⟨?_, fun a => ?_⟩
    · ext z
      simp only [absorbs, Formula.free, Term.vars, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
        Fin.exists_fin_two, Matrix.cons_val, Set.mem_singleton_iff]
      grind
    · have h : absorbs.Holds ratMul a ↔ ∀ y, a 0 * y = a 0 := Iff.rfl
      rw [h]
      constructor
      · intro h0 y
        rw [Set.mem_singleton_iff.1 h0, zero_mul]
      · intro h
        simpa using (h 0).symm
  have s3 : IsIso nextStr nextStr (fun x => x + 1) := by
    refine ⟨(shift_iso 1).bij, fun f => f.elim, fun R m => ?_⟩
    cases R
    change |m 0 - m 1| = 1 ↔ |m 0 + 1 - (m 1 + 1)| = 1
    rw [add_sub_add_right_eq_sub]
  refine ⟨⟨int_order.2.2, d1.definable, d2.definable, fun h => ?_, d4.definable⟩, d1, d2, d4,
    shift_iso 1, s3, by norm_num⟩
  exact absurd ((invariant_set h s3 0).1 rfl) (by simp)

/-! ### How many subsets are definable? -/

/-- `n` constants and no other function symbols. -/
inductive ConstFn (n : ℕ) : ℕ → Type
  | const : Fin n → ConstFn n 0

/-- The language with `<` and `n` constants. -/
def OrdC (n : ℕ) : Language where
  Fn := ConstFn n
  Rel := OrdRel

/-- The fractions with `<` and with constants for the numbers `p 0, …, p (n - 1)`. -/
def ratStr {n : ℕ} (p : Fin n → ℚ) : Str (OrdC n) ℚ where
  fn | .const i => fun _ => p i
  rel | .lt => {m | m 0 < m 1}

/-- The automorphisms: bijective maps that respect `<` and fix the constants. -/
theorem rat_iso_iff {n : ℕ} {p : Fin n → ℚ} {h : ℚ → ℚ} : IsIso (ratStr p) (ratStr p) h ↔
    Bijective h ∧ (∀ x y, x < y ↔ h x < h y) ∧ ∀ i, h (p i) = p i := by
  constructor
  · exact fun hh => ⟨hh.bij, fun x y => hh.map_rel OrdRel.lt ![x, y],
      fun i => hh.map_fn (ConstFn.const i) Fin.elim0⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun f m => ?_, fun R m => ?_⟩
    · cases f
      exact h3 _
    · cases R
      exact h2 (m 0) (m 1)

section Count

variable {L : Language} {M : Type} [Nonempty M] {S : Str L M}

/-- If each of finitely many pieces is defined by a formula in the variable `0`, then so is every union
of pieces. -/
theorem definable_pieces {k : ℕ} (c : M → Fin k)
    (hd : ∀ i, ∃ φ : Formula L, φ.free ⊆ {0} ∧ ∀ a : ℕ → M, c (a 0) = i ↔ φ.Holds S a)
    (T : Set (Fin k)) : DefinableSet S {x | c x ∈ T} := by
  classical
  suffices h : ∀ s : Finset (Fin k), ∃ φ : Formula L, φ.free ⊆ {0} ∧
      ∀ a : ℕ → M, c (a 0) ∈ s ↔ φ.Holds S a by
    obtain ⟨φ, h1, h2⟩ := h (Finset.univ.filter (· ∈ T))
    exact (definableSet_iff _ _).2 ⟨φ, 0, h1, fun a => by simpa using h2 a⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.bot, Set.empty_subset _, fun _ => by simp [Formula.Holds]⟩
  | insert i s _ ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    obtain ⟨ψ, k1, k2⟩ := hd i
    exact ⟨.or ψ φ, Set.union_subset k1 h1, fun a => by
      rw [Finset.mem_insert, k2, h2]; rfl⟩

/-- If moreover any two elements of one piece are carried to each other by an automorphism, then the
unions of pieces are all definable sets. -/
theorem definable_iff_pieces {k : ℕ} (c : M → Fin k)
    (hd : ∀ i, ∃ φ : Formula L, φ.free ⊆ {0} ∧ ∀ a : ℕ → M, c (a 0) = i ↔ φ.Holds S a)
    (hs : ∀ x y, c x = c y → ∃ h, IsIso S S h ∧ h x = y) (D : Set M) :
    DefinableSet S D ↔ ∃ T : Set (Fin k), D = {x | c x ∈ T} := by
  constructor
  · intro hD
    refine ⟨c '' D, Set.ext fun x => ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩⟩
    rintro ⟨y, hy, e⟩
    obtain ⟨h, hh, rfl⟩ := hs y x e
    exact (invariant_set hD hh y).1 hy
  · rintro ⟨T, rfl⟩
    exact definable_pieces c hd T

omit [Nonempty M] in
/-- With `k` non-empty pieces there are `2 ^ k` unions of pieces. -/
theorem count_pieces {k : ℕ} (c : M → Fin k) (hc : Surjective c) :
    {D : Set M | ∃ T : Set (Fin k), D = {x | c x ∈ T}}.ncard = 2 ^ k := by
  have h : {D : Set M | ∃ T : Set (Fin k), D = {x | c x ∈ T}} =
      Set.range fun T : Set (Fin k) => c ⁻¹' T :=
    Set.ext fun D => exists_congr fun T => eq_comm
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ hc.preimage_injective, Set.ncard_univ]
  simp

end Count

/-- A map that is changed only inside an interval `I`: `f` there, the identity elsewhere. -/
def inside (I : Set ℚ) [DecidablePred (· ∈ I)] (f : ℚ → ℚ) (x : ℚ) : ℚ := if x ∈ I then f x else x

/-- Inside an interval one may put any increasing map of the interval onto itself, and leave
everything else in its place: if `I` contains no constant, this is an automorphism. -/
theorem inside_iso {n : ℕ} {p : Fin n → ℚ} (I : Set ℚ) [DecidablePred (· ∈ I)]
    (hI : ∀ x ∈ I, ∀ y ∈ I, ∀ z, x ≤ z → z ≤ y → z ∈ I) (hp : ∀ i, p i ∉ I) (f g : ℚ → ℚ)
    (hf : ∀ x ∈ I, f x ∈ I) (hg : ∀ x ∈ I, g x ∈ I) (hfg : ∀ x ∈ I, f (g x) = x)
    (hm : ∀ x ∈ I, ∀ y ∈ I, x < y → f x < f y) :
    IsIso (ratStr p) (ratStr p) (inside I f) := by
  have mono : StrictMono (inside I f) := by
    intro x y hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp only [inside, hx, hy, ite_true, ite_false]
    · exact hm x hx y hy hxy
    · by_contra h
      exact hy (hI x hx (f x) (hf x hx) y hxy.le (not_lt.1 h))
    · by_contra h
      exact hx (hI (f y) (hf y hy) y hy x (not_lt.1 h) hxy.le)
    · exact hxy
  refine rat_iso_iff.2 ⟨⟨mono.injective, fun y => ?_⟩, fun x y => mono.lt_iff_lt.symm,
    fun i => ite_eq_right (hp i)⟩
  by_cases hy : y ∈ I
  · exact ⟨g y, by simp only [inside, hg y hy, ite_true, hfg y hy]⟩
  · exact ⟨y, ite_eq_right hy⟩

/-- The fractions with `<` alone, with a constant for `0`, and with constants for `0` and `1`. -/
def rat0 : Str (OrdC 0) ℚ := ratStr ![]
def rat1 : Str (OrdC 1) ℚ := ratStr ![0]
def rat2 : Str (OrdC 2) ℚ := ratStr ![0, 1]

/-- The three pieces `x < 0`, `x = 0`, `x > 0`. -/
def three (x : ℚ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

/-- The five pieces `x < 0`, `x = 0`, `0 < x < 1`, `x = 1`, `x > 1`. -/
def five (x : ℚ) : Fin 5 :=
  if x < 0 then 0 else if x = 0 then 1 else if x < 1 then 2 else if x = 1 then 3 else 4

theorem three_iff (x : ℚ) : (three x = 0 ↔ x < 0) ∧ (three x = 1 ↔ x = 0) ∧
    (three x = 2 ↔ 0 < x) := by
  unfold three
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, h.ne, h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

theorem five_iff (x : ℚ) : (five x = 0 ↔ x < 0) ∧ (five x = 1 ↔ x = 0) ∧
    (five x = 2 ↔ 0 < x ∧ x < 1) ∧ (five x = 3 ↔ x = 1) ∧ (five x = 4 ↔ 1 < x) := by
  unfold five
  split_ifs with h1 h2 h3 h4 <;> simp only [Fin.isValue, Fin.reduceEq, false_iff, true_iff] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The constant with the number `i` as a term. -/
def cT {n : ℕ} (i : Fin n) : Term (OrdC n) := .app (ConstFn.const i) Fin.elim0

/-- The formula `s < t` for two terms. -/
def ltT {n : ℕ} (s t : Term (OrdC n)) : Formula (OrdC n) := .rel OrdRel.lt ![s, t]

theorem holds_const {n : ℕ} (p : Fin n → ℚ) (i : Fin n) (a : ℕ → ℚ) :
    ((ltT (.var 0) (cT i)).Holds (ratStr p) a ↔ a 0 < p i) ∧
    ((ltT (cT i) (.var 0)).Holds (ratStr p) a ↔ p i < a 0) ∧
    ((Formula.eq (.var 0) (cT i)).Holds (ratStr p) a ↔ a 0 = p i) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem free_const {n : ℕ} (i : Fin n) : (ltT (.var 0) (cT i)).free ⊆ {0} ∧
    (ltT (cT i) (.var 0)).free ⊆ {0} ∧ (Formula.eq (.var 0) (cT i)).free ⊆ {0} := by
  have h : (cT i).vars = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.choose.elim0
  refine ⟨?_, ?_, ?_⟩ <;> intro z <;>
    simp [ltT, Formula.free, Fin.exists_fin_two, h, Term.vars]

/-- `x ↦ c x` with `c > 0` is an automorphism that fixes `0`. -/
theorem scale_iso {c : ℚ} (hc : 0 < c) : IsIso rat1 rat1 fun x => c * x :=
  rat_iso_iff.2 ⟨(Equiv.mulLeft₀ c hc.ne').bijective, fun _ _ => (mul_lt_mul_iff_right₀ hc).symm,
    fun i => by fin_cases i; simp⟩

theorem shift_rat (n : ℚ) : IsIso rat0 rat0 fun x => x + n :=
  rat_iso_iff.2 ⟨(Equiv.addRight n).bijective, fun _ _ => (add_lt_add_iff_right n).symm,
    fun i => i.elim0⟩

/-- In each of the three intervals beside `0` and `1` any element can be carried to any other by an
automorphism that leaves everything outside the interval in its place. -/
theorem stretch (I : Set ℚ) (hI : I = Set.Iio 0 ∨ I = Set.Ioo 0 1 ∨ I = Set.Ioi 1) :
    ∀ x ∈ I, ∀ y ∈ I, ∃ h, IsIso rat2 rat2 h ∧ h x = y ∧ ∀ z ∉ I, h z = z := by
  classical
  intro x hx y hy
  suffices H : ∃ f g : ℚ → ℚ, (∀ x ∈ I, f x ∈ I) ∧ (∀ x ∈ I, g x ∈ I) ∧ (∀ x ∈ I, f (g x) = x) ∧
      (∀ x ∈ I, ∀ y ∈ I, x < y → f x < f y) ∧ f x = y by
    obtain ⟨f, g, h1, h2, h3, h4, h5⟩ := H
    refine ⟨inside I f, inside_iso I ?_ ?_ f g h1 h2 h3 h4, (ite_eq_left hx).trans h5,
      fun z hz => ite_eq_right hz⟩
    · rcases hI with rfl | rfl | rfl
      · exact fun a _ b hb z _ h => lt_of_le_of_lt h hb
      · exact fun a ha b hb z h h' => ⟨lt_of_lt_of_le ha.1 h, lt_of_le_of_lt h' hb.2⟩
      · exact fun a ha b _ z h _ => lt_of_lt_of_le ha h
    · intro i
      rcases hI with rfl | rfl | rfl <;> fin_cases i <;> simp
  rcases hI with rfl | rfl | rfl
  · -- left of `0`: multiply by `y / x`
    have hx : x < 0 := hx
    have hy : y < 0 := hy
    have hc : 0 < y / x := div_pos_of_neg_of_neg hy hx
    refine ⟨fun t => y / x * t, fun t => (y / x)⁻¹ * t, fun t ht => mul_neg_of_pos_of_neg hc ht,
      fun t ht => mul_neg_of_pos_of_neg (inv_pos.2 hc) ht, fun t _ => mul_inv_cancel_left₀ hc.ne' t,
      fun s _ t _ h => mul_lt_mul_of_pos_left h hc, div_mul_cancel₀ y hx.ne⟩
  · -- between `0` and `1`: `t ↦ a t / (1 + (a - 1) t)` multiplies `t / (1 - t)` by `a > 0`
    have pos : ∀ a t : ℚ, 0 < a → 0 < t → t < 1 → 0 < 1 + (a - 1) * t := by
      intro a t ha h0 h1
      nlinarith [mul_pos ha h0]
    have maps : ∀ a : ℚ, 0 < a → ∀ t ∈ Set.Ioo (0 : ℚ) 1,
        a * t / (1 + (a - 1) * t) ∈ Set.Ioo (0 : ℚ) 1 := by
      intro a ha t ht
      have hd := pos a t ha ht.1 ht.2
      exact ⟨div_pos (mul_pos ha ht.1) hd, (div_lt_one hd).2 (by linarith [ht.2])⟩
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    have hx2 : 0 < 1 - x := by linarith
    have hy2 : 0 < 1 - y := by linarith
    obtain ⟨a, ha⟩ : ∃ a, a = y * (1 - x) / (x * (1 - y)) := ⟨_, rfl⟩
    have ha0 : 0 < a := ha ▸ div_pos (mul_pos hy0 hx2) (mul_pos hx0 hy2)
    have hxy : a * (x * (1 - y)) = y * (1 - x) := by
      rw [ha]; exact div_mul_cancel₀ _ (mul_pos hx0 hy2).ne'
    refine ⟨fun t => a * t / (1 + (a - 1) * t), fun t => a⁻¹ * t / (1 + (a⁻¹ - 1) * t), maps a ha0,
      maps _ (inv_pos.2 ha0), fun t ht => ?_, fun s hs t ht h => ?_, ?_⟩
    · have hd := pos _ t (inv_pos.2 ha0) ht.1 ht.2
      have hd' := pos a _ ha0 (maps _ (inv_pos.2 ha0) t ht).1 (maps _ (inv_pos.2 ha0) t ht).2
      change a * (a⁻¹ * t / (1 + (a⁻¹ - 1) * t)) / _ = t
      rw [div_eq_iff hd'.ne']
      have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
      obtain ⟨e, he⟩ : ∃ e, e = a⁻¹ * t / (1 + (a⁻¹ - 1) * t) := ⟨_, rfl⟩
      have he' : e * (1 + (a⁻¹ - 1) * t) = a⁻¹ * t := he ▸ div_mul_cancel₀ _ hd.ne'
      rw [← he]
      refine mul_right_cancel₀ hd.ne' ?_
      linear_combination (a - t * (a - 1)) * he' + (t - t ^ 2) * ha1
    · have h1 := pos a s ha0 hs.1 hs.2
      have h2 := pos a t ha0 ht.1 ht.2
      change a * s / _ < a * t / _
      rw [div_lt_div_iff₀ h1 h2]
      nlinarith [mul_pos ha0 (sub_pos.2 h)]
    · change a * x / _ = y
      rw [div_eq_iff (pos a x ha0 hx0 hx1).ne']
      linear_combination hxy
  · -- right of `1`: multiply the distance from `1`
    have hx : 1 < x := hx
    have hy : 1 < y := hy
    have hx' : 0 < x - 1 := by linarith
    have hc : 0 < (y - 1) / (x - 1) := div_pos (by linarith) hx'
    refine ⟨fun t => 1 + (y - 1) / (x - 1) * (t - 1), fun t => 1 + ((y - 1) / (x - 1))⁻¹ * (t - 1),
      fun t ht => ?_, fun t ht => ?_, fun t _ => ?_, fun s _ t _ h => ?_, ?_⟩
    · exact lt_add_of_pos_right _ (mul_pos hc (sub_pos.2 ht))
    · exact lt_add_of_pos_right _ (mul_pos (inv_pos.2 hc) (sub_pos.2 ht))
    · change 1 + _ * (1 + _ - 1) = t
      rw [add_sub_cancel_left, mul_inv_cancel_left₀ hc.ne', add_sub_cancel]
    · have := mul_lt_mul_of_pos_left (sub_lt_sub_right h 1) hc
      exact add_lt_add_right this 1
    · change 1 + _ = y
      rw [div_mul_cancel₀ _ hx'.ne', add_sub_cancel]

theorem definable_rat1 (D : Set ℚ) :
    DefinableSet rat1 D ↔ ∃ T : Set (Fin 3), D = {x | three x ∈ T} := by
  refine definable_iff_pieces three (fun i => ?_) (fun x y e => ?_) D
  · fin_cases i
    · exact ⟨_, (free_const 0).1, fun a => (three_iff _).1.trans (holds_const ![0] 0 a).1.symm⟩
    · exact ⟨_, (free_const 0).2.2,
        fun a => (three_iff _).2.1.trans (holds_const ![0] 0 a).2.2.symm⟩
    · exact ⟨_, (free_const 0).2.1,
        fun a => (three_iff _).2.2.trans (holds_const ![0] 0 a).2.1.symm⟩
  · obtain ⟨x0, x1, x2⟩ := three_iff x
    obtain ⟨y0, y1, y2⟩ := three_iff y
    rw [e] at x0 x1 x2
    rcases lt_trichotomy x 0 with h | h | h
    · have hy := y0.1 (x0.2 h)
      exact ⟨_, scale_iso (div_pos_of_neg_of_neg hy h), div_mul_cancel₀ y h.ne⟩
    · have hy := y1.1 (x1.2 h)
      exact ⟨_, scale_iso one_pos, by rw [h, hy, mul_zero]⟩
    · have hy := y2.1 (x2.2 h)
      exact ⟨_, scale_iso (div_pos hy h), div_mul_cancel₀ y h.ne'⟩

theorem definable_rat2 (D : Set ℚ) :
    DefinableSet rat2 D ↔ ∃ T : Set (Fin 5), D = {x | five x ∈ T} := by
  refine definable_iff_pieces five (fun i => ?_) (fun x y e => ?_) D
  · fin_cases i
    · exact ⟨_, (free_const 0).1, fun a => (five_iff _).1.trans (holds_const ![0, 1] 0 a).1.symm⟩
    · exact ⟨_, (free_const 0).2.2,
        fun a => (five_iff _).2.1.trans (holds_const ![0, 1] 0 a).2.2.symm⟩
    · exact ⟨.and _ _, Set.union_subset (free_const 0).2.1 (free_const 1).1,
        fun a => (five_iff _).2.2.1.trans (and_congr (holds_const ![0, 1] 0 a).2.1
          (holds_const ![0, 1] 1 a).1).symm⟩
    · exact ⟨_, (free_const 1).2.2,
        fun a => (five_iff _).2.2.2.1.trans (holds_const ![0, 1] 1 a).2.2.symm⟩
    · exact ⟨_, (free_const 1).2.1,
        fun a => (five_iff _).2.2.2.2.trans (holds_const ![0, 1] 1 a).2.1.symm⟩
  · obtain ⟨x0, x1, x2, x3, x4⟩ := five_iff x
    obtain ⟨y0, y1, y2, y3, y4⟩ := five_iff y
    rw [e] at x0 x1 x2 x3 x4
    have same : x = y → ∃ h, IsIso rat2 rat2 h ∧ h x = y := fun h =>
      ⟨id, rat_iso_iff.2 ⟨bijective_id, fun _ _ => Iff.rfl, fun _ => rfl⟩, h⟩
    have move : ∀ I : Set ℚ, (I = Set.Iio 0 ∨ I = Set.Ioo 0 1 ∨ I = Set.Ioi 1) → x ∈ I → y ∈ I →
        ∃ h, IsIso rat2 rat2 h ∧ h x = y := fun I hI hx hy =>
      let ⟨h, h1, h2, _⟩ := stretch I hI x hx y hy
      ⟨h, h1, h2⟩
    rcases lt_trichotomy x 0 with h | h | h
    · exact move _ (Or.inl rfl) h (y0.1 (x0.2 h))
    · exact same (h.trans (y1.1 (x1.2 h)).symm)
    · rcases lt_trichotomy x 1 with h' | h' | h'
      · exact move _ (Or.inr (Or.inl rfl)) ⟨h, h'⟩ (y2.1 (x2.2 ⟨h, h'⟩))
      · exact same (h'.trans (y3.1 (x3.2 h')).symm)
      · exact move _ (Or.inr (Or.inr rfl)) h' (y4.1 (x4.2 h'))

/-- Drill `dev.logic.sentences.symmetry.which-hand/how-many-definable`. In the fractions with `<` there
are `2` definable subsets without constants, `8` with a constant for `0`, and `32` with constants for
`0` and `1`. Then the reasons: every shift is an automorphism, and only the empty set and `ℚ` are
definable; `x ↦ c x` with `c > 0` is an automorphism that fixes `0`, and the definable sets are the
unions of the three pieces `x < 0`, `x = 0`, `x > 0`; with `0` and `1` they are the unions of the five
pieces, and inside each of the three intervals any element can be carried to any other by an
automorphism that moves nothing outside that interval. -/
theorem how_many_definable :
    ({D | DefinableSet rat0 D}.ncard = 2 ∧ {D | DefinableSet rat1 D}.ncard = 8 ∧
      {D | DefinableSet rat2 D}.ncard = 32) ∧
    (∀ n : ℚ, IsIso rat0 rat0 fun x => x + n) ∧
    (∀ D, DefinableSet rat0 D ↔ D = ∅ ∨ D = Set.univ) ∧
    (∀ c : ℚ, 0 < c → IsIso rat1 rat1 fun x => c * x) ∧
    (∀ D, DefinableSet rat1 D ↔ ∃ T : Set (Fin 3), D = {x | three x ∈ T}) ∧
    (∀ x, (three x = 0 ↔ x < 0) ∧ (three x = 1 ↔ x = 0) ∧ (three x = 2 ↔ 0 < x)) ∧
    (∀ D, DefinableSet rat2 D ↔ ∃ T : Set (Fin 5), D = {x | five x ∈ T}) ∧
    (∀ x, (five x = 0 ↔ x < 0) ∧ (five x = 1 ↔ x = 0) ∧ (five x = 2 ↔ 0 < x ∧ x < 1) ∧
      (five x = 3 ↔ x = 1) ∧ (five x = 4 ↔ 1 < x)) ∧
    ∀ I : Set ℚ, (I = Set.Iio 0 ∨ I = Set.Ioo 0 1 ∨ I = Set.Ioi 1) →
      ∀ x ∈ I, ∀ y ∈ I, ∃ h, IsIso rat2 rat2 h ∧ h x = y ∧ ∀ z ∉ I, h z = z := by
  have two : ∀ D, DefinableSet rat0 D ↔ D = ∅ ∨ D = Set.univ := by
    intro D
    constructor
    · intro hD
      rcases D.eq_empty_or_nonempty with h | ⟨m, hm⟩
      · exact Or.inl h
      · refine Or.inr (Set.eq_univ_of_forall fun k => ?_)
        have h1 := (invariant_set hD (shift_rat (k - m)) m).1 hm
        rwa [add_sub_cancel] at h1
    · rintro (rfl | rfl)
      · exact (definableSet_iff _ _).2 ⟨.bot, 0, Set.empty_subset _, fun _ => Iff.rfl⟩
      · refine (definableSet_iff _ _).2 ⟨.not .bot, 0, ?_, fun _ => ?_⟩
        · simp [Formula.not, Formula.free]
        · simp [Formula.not, Formula.Holds]
  refine ⟨⟨?_, ?_, ?_⟩, shift_rat, two, fun _ => scale_iso, definable_rat1, three_iff,
    definable_rat2, five_iff, stretch⟩
  · have h : {D | DefinableSet rat0 D} = {∅, Set.univ} := Set.ext two
    rw [h, Set.ncard_pair Set.empty_ne_univ]
  · simp only [definable_rat1]
    refine count_pieces three fun i => ?_
    fin_cases i
    · exact ⟨-1, (three_iff _).1.2 (by norm_num)⟩
    · exact ⟨0, (three_iff _).2.1.2 rfl⟩
    · exact ⟨1, (three_iff _).2.2.2 (by norm_num)⟩
  · simp only [definable_rat2]
    refine count_pieces five fun i => ?_
    fin_cases i
    · exact ⟨-1, (five_iff _).1.2 (by norm_num)⟩
    · exact ⟨0, (five_iff _).2.1.2 rfl⟩
    · exact ⟨1 / 2, (five_iff _).2.2.1.2 (by norm_num)⟩
    · exact ⟨1, (five_iff _).2.2.2.1.2 rfl⟩
    · exact ⟨2, (five_iff _).2.2.2.2.2 (by norm_num)⟩

/-! ### Two reasons -/

/-- Drill `dev.logic.sentences.symmetry.which-hand/why-some-set-has-no-name`. In the natural numbers
with `<` the identity is the only automorphism. Option 2 is right: every number is definable, and some
set is not. The options 0, 1 and 3 are wrong; for option 1 the set of all numbers is an infinite
definable set. Then the reasons: every finite set is definable; all formulas stand in one list, and no
list contains all sets of numbers; every set that is not definable is infinite; and every set is carried
to itself by every automorphism. -/
theorem why_some_set_has_no_name :
    (∀ h, IsIso (ordStr ℕ) (ordStr ℕ) h ↔ h = id) ∧
    ((¬ ∀ D, DefinableSet (ordStr ℕ) D) ∧
      (¬ ∀ D : Set ℕ, D.Infinite → ¬ DefinableSet (ordStr ℕ) D) ∧
      ((∀ n, DefinableSet (ordStr ℕ) {n}) ∧ ∃ D, ¬ DefinableSet (ordStr ℕ) D) ∧
      ¬ ∃ n, ¬ DefinableSet (ordStr ℕ) {n}) ∧
    ((Set.univ : Set ℕ).Infinite ∧ DefinableSet (ordStr ℕ) Set.univ) ∧
    (∀ D : Set ℕ, D.Finite → DefinableSet (ordStr ℕ) D) ∧
    (∃ φ : ℕ → Formula Ord, Surjective φ) ∧ (¬ ∃ D : ℕ → Set ℕ, Surjective D) ∧
    (∀ D : Set ℕ, ¬ DefinableSet (ordStr ℕ) D → D.Infinite) ∧
    ∀ h, IsIso (ordStr ℕ) (ordStr ℕ) h → ∀ D : Set ℕ, h '' D = D := by
  obtain ⟨hid, ⟨φ, hφ, hD⟩, -⟩ := false_invariant
  have all : DefinableSet (ordStr ℕ) Set.univ :=
    (definableSet_iff _ _).2 ⟨.not .bot, 0, by simp [Formula.not, Formula.free], fun _ => by
      simp [Formula.not, Formula.Holds]⟩
  refine ⟨hid, ⟨fun h => hD (h _), fun h => h _ Set.infinite_univ all, ⟨nat_order.2.1, _, hD⟩,
    fun ⟨n, hn⟩ => hn (nat_order.2.1 n)⟩, ⟨Set.infinite_univ, all⟩, nat_order.2.2, ⟨φ, hφ⟩,
    fun ⟨D, h⟩ => cantor_surjective D h, fun D h k => h (nat_order.2.2 D k), fun h hh D => ?_⟩
  rw [(hid h).1 hh, Set.image_id]

end Arche.Drills.Items.WhichHand
