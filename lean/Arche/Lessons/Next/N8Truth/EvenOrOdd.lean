import Arche.Lessons.Next.N8Truth.Lists
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Somebody who is neither even nor odd

Certificate for `logic.truth.eg-even-or-odd`. The rules of `logic.truth.counting-rules` are written as
formulas. The world of polynomials is built for coefficients in any ordered ring and with a condition on
the polynomials, so that `x.logic.truth.root-of-two.solution` can use it for its second world.
-/

namespace Arche.Lessons.Next.N8Truth.EvenOrOdd

open Arche.Lessons.First.W1Sentences Syntax Rules Lists Function Polynomial
open scoped Classical

universe w

/-! ### The language and the counting rules -/

/-- Symbols for `0`, `1`, `+`, `·`. -/
inductive CountFn : ℕ → Type
  | zero : CountFn 0
  | one : CountFn 0
  | add : CountFn 2
  | mul : CountFn 2

/-- The symbol `<`. -/
inductive CountRel : ℕ → Type
  | lt : CountRel 2

def Count : Language.{0, 0} := ⟨CountFn, CountRel⟩

def zero : Term Count := .app CountFn.zero ![]
def one : Term Count := .app CountFn.one ![]
def add (s t : Term Count) : Term Count := .app CountFn.add ![s, t]
def mul (s t : Term Count) : Term Count := .app CountFn.mul ![s, t]
def lt (s t : Term Count) : Formula Count := .rel CountRel.lt ![s, t]

/-- The variables `x, y, z` are the variables number `0, 1, 2`. -/
def x : Term Count := .var 0
def y : Term Count := .var 1
def z : Term Count := .var 2

/-- "For all `x, y, z`" in front. -/
def every (φ : Formula Count) : Formula Count := .all 0 (.all 1 (.all 2 φ))

/-- `logic.truth.counting-rules`, line by line. -/
def countingRules : Set (Formula Count) :=
  { -- 1
    every (.eq (add x y) (add y x)),
    every (.eq (add (add x y) z) (add x (add y z))),
    every (.eq (add x zero) x),
    -- 2
    every (.eq (mul x y) (mul y x)),
    every (.eq (mul (mul x y) z) (mul x (mul y z))),
    every (.eq (mul x one) x),
    every (.eq (mul x zero) zero),
    every (.eq (mul x (add y z)) (add (mul x y) (mul x z))),
    -- 3
    every (lt x x).not,
    every (((lt x y).and (lt y z)).imp (lt x z)),
    every ((lt x y).or ((Formula.eq x y).or (lt y x))),
    -- 4
    every ((lt x y).imp (lt (add x z) (add y z))),
    every (((lt x y).and (lt zero z)).imp (lt (mul x z) (mul y z))),
    -- 5
    every ((lt x y).imp (.ex 2 (.eq (add x z) y))),
    -- 6
    every (lt zero one),
    every ((Formula.eq x zero).or ((Formula.eq x one).or (lt one x))) }

/-- "For every `x` there is `y` with `x = y + y` or `x = y + y + 1`." -/
def evenOrOdd : Formula Count :=
  .all 0 (.ex 1 ((Formula.eq x (add y y)).or (.eq x (add (add y y) one))))

/-- A set with `0`, `1`, `+`, `·`, `<` as a structure. -/
def arith (M : Type w) [Zero M] [One M] [Add M] [Mul M] [LT M] : Str Count M where
  fn
    | .zero => fun _ => 0
    | .one => fun _ => 1
    | .add => fun m => m 0 + m 1
    | .mul => fun m => m 0 * m 1
  rel
    | .lt => {m | m 0 < m 1}

theorem vars_zero : zero.vars = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
theorem vars_one : one.vars = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
theorem vars_add (s t : Term Count) : (add s t).vars = s.vars ∪ t.vars := by
  ext n; simp only [add, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl
theorem vars_mul (s t : Term Count) : (mul s t).vars = s.vars ∪ t.vars := by
  ext n; simp only [mul, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl

theorem free_lt (s t : Term Count) : (lt s t).free = s.vars ∪ t.vars := by
  ext n; simp only [lt, Formula.free, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl

theorem sentences_counting : Sentences countingRules := by
  intro φ hφ
  simp only [countingRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    ext n
    simp only [every, Formula.not, Formula.free, free_lt, vars_add, vars_mul, vars_zero,
      vars_one, x, y, z, Term.vars, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_empty_iff_false]
    tauto

theorem sentence_evenOrOdd : IsSentence evenOrOdd := by
  ext n
  simp only [evenOrOdd, Formula.free, vars_add, vars_one, x, y, Term.vars,
    Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  tauto

section Meaning
variable (M : Type w) [Zero M] [One M] [Add M] [Mul M] [LT M]

/-- What the counting rules say. -/
structure Counts : Prop where
  add_comm : ∀ a b : M, a + b = b + a
  add_assoc : ∀ a b c : M, a + b + c = a + (b + c)
  add_zero : ∀ a : M, a + 0 = a
  mul_comm : ∀ a b : M, a * b = b * a
  mul_assoc : ∀ a b c : M, a * b * c = a * (b * c)
  mul_one : ∀ a : M, a * 1 = a
  mul_zero : ∀ a : M, a * 0 = 0
  mul_add : ∀ a b c : M, a * (b + c) = a * b + a * c
  irrefl : ∀ a : M, ¬ a < a
  trans : ∀ a b c : M, a < b → b < c → a < c
  compare : ∀ a b : M, a < b ∨ a = b ∨ b < a
  add_lt : ∀ a b c : M, a < b → a + c < b + c
  mul_lt : ∀ a b c : M, a < b → 0 < c → a * c < b * c
  difference : ∀ a b : M, a < b → ∃ c, a + c = b
  zero_lt_one : (0 : M) < 1
  nothing_between : ∀ a : M, a = 0 ∨ a = 1 ∨ 1 < a

variable {M}

theorem model_of_counts (h : Counts M) : IsModel (arith M) countingRules := by
  intro φ hφ v
  simp only [countingRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> intro a b c
  · exact h.add_comm a b
  · exact h.add_assoc a b c
  · exact h.add_zero a
  · exact h.mul_comm a b
  · exact h.mul_assoc a b c
  · exact h.mul_one a
  · exact h.mul_zero a
  · exact h.mul_add a b c
  · exact h.irrefl a
  · exact fun k => h.trans a b c k.1 k.2
  · exact h.compare a b
  · exact h.add_lt a b c
  · exact fun k => h.mul_lt a b c k.1 k.2
  · exact h.difference a b
  · exact h.zero_lt_one
  · exact h.nothing_between a

theorem holds_evenOrOdd (v : ℕ → M) :
    evenOrOdd.Holds (arith M) v ↔ ∀ a : M, ∃ b, a = b + b ∨ a = b + b + 1 := Iff.rfl

end Meaning

/-! ### The natural numbers -/

theorem nat_counts : Counts ℕ where
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  add_zero := Nat.add_zero
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  mul_one := Nat.mul_one
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  irrefl := Nat.lt_irrefl
  trans _ _ _ := Nat.lt_trans
  compare := Nat.lt_trichotomy
  add_lt _ _ c h := Nat.add_lt_add_right h c
  mul_lt _ _ _ h k := Nat.mul_lt_mul_of_pos_right h k
  difference a b h := ⟨b - a, by omega⟩
  zero_lt_one := Nat.one_pos
  nothing_between a := by omega

/-- In `ℕ` one proves the sentence by induction. -/
theorem nat_evenOrOdd (a : ℕ) : ∃ b, a = b + b ∨ a = b + b + 1 := by
  induction a with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ a ih =>
    obtain ⟨b, h | h⟩ := ih
    · exact ⟨b, Or.inr (by omega)⟩
    · exact ⟨b + 1, Or.inl (by omega)⟩

/-! ### Polynomials with a positive leading coefficient -/

section World
variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The leading coefficient is positive. -/
def Pos (p : R[X]) : Prop := 0 < p.leadingCoeff

omit [IsStrictOrderedRing R] in
theorem Pos.ne_zero {p : R[X]} (h : Pos p) : p ≠ 0 := by
  rintro rfl
  simp [Pos] at h

theorem Pos.add {p q : R[X]} (hp : Pos p) (hq : Pos q) : Pos (p + q) := by
  rcases lt_trichotomy p.degree q.degree with h | h | h
  · rwa [Pos, leadingCoeff_add_of_degree_lt h]
  · have h1 : 0 < p.leadingCoeff + q.leadingCoeff := add_pos hp hq
    rwa [Pos, leadingCoeff_add_of_degree_eq h h1.ne']
  · rwa [Pos, leadingCoeff_add_of_degree_lt' h]

theorem Pos.mul {p q : R[X]} (hp : Pos p) (hq : Pos q) : Pos (p * q) := by
  rw [Pos, leadingCoeff_mul]
  exact mul_pos hp hq

/-- For `p ≠ q` exactly one of `q - p` and `p - q` has a positive leading coefficient. -/
theorem pos_or {p q : R[X]} (h : p ≠ q) :
    Pos (q - p) ∧ ¬ Pos (p - q) ∨ Pos (p - q) ∧ ¬ Pos (q - p) := by
  have h1 : (q - p).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (sub_ne_zero.2 h.symm)
  have h2 : (p - q).leadingCoeff = -(q - p).leadingCoeff := by rw [← leadingCoeff_neg, neg_sub]
  rw [Pos, Pos, h2, Left.neg_pos_iff]
  rcases h1.lt_or_gt with h | h
  · exact Or.inr ⟨h, h.asymm⟩
  · exact Or.inl ⟨h, h.asymm⟩

/-- `0` and the polynomials in `A` with positive leading coefficient. -/
def World (A : Subring R[X]) : Type := {p : R[X] // p ∈ A ∧ (p = 0 ∨ Pos p)}

variable {A : Subring R[X]}

/-- Sums and products are the usual ones, and `p < q` if `q - p` has a positive leading coefficient. -/
noncomputable instance : Zero (World A) := ⟨0, A.zero_mem, Or.inl rfl⟩
noncomputable instance : One (World A) := ⟨1, A.one_mem, Or.inr (by simp [Pos])⟩
noncomputable instance : Add (World A) := ⟨fun p q => ⟨p.1 + q.1, A.add_mem p.2.1 q.2.1, by
  rcases p.2.2 with h | h
  · rw [h, zero_add]; exact q.2.2
  · rcases q.2.2 with k | k
    · rw [k, add_zero]; exact Or.inr h
    · exact Or.inr (h.add k)⟩⟩
noncomputable instance : Mul (World A) := ⟨fun p q => ⟨p.1 * q.1, A.mul_mem p.2.1 q.2.1, by
  rcases p.2.2 with h | h
  · rw [h, zero_mul]; exact Or.inl rfl
  · rcases q.2.2 with k | k
    · rw [k, mul_zero]; exact Or.inl rfl
    · exact Or.inr (h.mul k)⟩⟩
instance : LT (World A) := ⟨fun p q => Pos (q.1 - p.1)⟩

omit [IsStrictOrderedRing R] in
theorem ext {p q : World A} (h : p.1 = q.1) : p = q := Subtype.ext h
omit [IsStrictOrderedRing R] in
theorem val_zero : (0 : World A).1 = 0 := rfl
theorem val_one : (1 : World A).1 = 1 := rfl
theorem val_add (p q : World A) : (p + q).1 = p.1 + q.1 := rfl
theorem val_mul (p q : World A) : (p * q).1 = p.1 * q.1 := rfl
omit [IsStrictOrderedRing R] in
theorem lt_iff (p q : World A) : p < q ↔ Pos (q.1 - p.1) := Iff.rfl

/-- The rules hold, if each positive constant in `A` is `1` or greater than `1`. -/
theorem world_counts (hA : ∀ c : R, C c ∈ A → 0 < c → c = 1 ∨ 1 < c) : Counts (World A) where
  add_comm p q := ext (add_comm p.1 q.1)
  add_assoc p q r := ext (add_assoc p.1 q.1 r.1)
  add_zero p := ext (add_zero p.1)
  mul_comm p q := ext (mul_comm p.1 q.1)
  mul_assoc p q r := ext (mul_assoc p.1 q.1 r.1)
  mul_one p := ext (mul_one p.1)
  mul_zero p := ext (mul_zero p.1)
  mul_add p q r := ext (mul_add p.1 q.1 r.1)
  irrefl p h := Pos.ne_zero (p := p.1 - p.1) h (sub_self p.1)
  trans p q r h k := by
    have e : r.1 - p.1 = (q.1 - p.1) + (r.1 - q.1) := by ring
    rw [lt_iff, e]
    exact Pos.add h k
  compare p q := by
    by_cases h : p.1 = q.1
    · exact Or.inr (Or.inl (ext h))
    · exact (pos_or h).imp And.left fun k => Or.inr k.1
  add_lt p q r h := by
    have e : (q + r).1 - (p + r).1 = q.1 - p.1 := by rw [val_add, val_add]; ring
    rw [lt_iff, e]
    exact h
  mul_lt p q r h k := by
    have e : (q * r).1 - (p * r).1 = (q.1 - p.1) * (r.1 - (0 : World A).1) := by
      rw [val_mul, val_mul, val_zero]; ring
    rw [lt_iff, e]
    exact Pos.mul h k
  difference p q h :=
    ⟨⟨q.1 - p.1, A.sub_mem q.2.1 p.2.1, Or.inr h⟩, ext (add_sub_cancel p.1 q.1)⟩
  zero_lt_one := by
    rw [lt_iff, val_one, val_zero, sub_zero]
    simp [Pos]
  nothing_between p := by
    rcases p.2.2 with h | h
    · exact Or.inl (ext h)
    refine Or.inr ?_
    by_cases hd : p.1.degree ≤ 0
    · -- `p` is a constant
      obtain ⟨c, hc⟩ : ∃ c, p.1 = C c := ⟨_, eq_C_of_degree_le_zero hd⟩
      have hp : 0 < c := by simpa [Pos, hc] using h
      rcases hA c (hc ▸ p.2.1) hp with rfl | h1
      · exact Or.inl (ext (by rw [hc, val_one, C_1]))
      · right
        rw [lt_iff, val_one, hc, ← C_1, ← C_sub, Pos, leadingCoeff_C]
        exact sub_pos.2 h1
    · -- `p - 1` has the same leading coefficient as `p`
      right
      have h1 : (1 : R[X]).degree < p.1.degree := by
        rw [degree_one]
        exact not_le.1 hd
      rw [lt_iff, val_one, Pos, leadingCoeff_sub_of_degree_lt h1]
      exact h

end World

/-! ### The polynomials with whole coefficients -/

/-- `P`: the number `0` and the polynomials with whole coefficients and positive leading coefficient. -/
abbrev P : Type := World (⊤ : Subring ℤ[X])

theorem P_counts : Counts P := world_counts fun c _ h => by omega

/-- The letter `X` as a member of `P`. -/
noncomputable def letter : P := ⟨X, trivial, Or.inr (by simp [Pos])⟩

/-- In `q + q` and in `q + q + 1` the coefficient of `X` is even; in `X` it is `1`. -/
theorem letter_not (q : P) : ¬ (letter = q + q ∨ letter = q + q + 1) := by
  rintro (h | h)
  · have h1 : (X : ℤ[X]).coeff 1 = (q.1 + q.1).coeff 1 := congrArg (fun p : P => p.1.coeff 1) h
    rw [coeff_X_one, coeff_add] at h1
    omega
  · have h1 : (X : ℤ[X]).coeff 1 = (q.1 + q.1 + 1).coeff 1 :=
      congrArg (fun p : P => p.1.coeff 1) h
    rw [coeff_X_one, coeff_add, coeff_add, coeff_one] at h1
    simp only [one_ne_zero, ite_false] at h1
    omega

theorem P_not_evenOrOdd (v : ℕ → P) : ¬ evenOrOdd.Holds (arith P) v := by
  rw [holds_evenOrOdd]
  intro h
  obtain ⟨q, hq⟩ := h letter
  exact letter_not q hq

/-- One model of `T` in which `φ` is false shows that `φ` is not derivable from `T`. -/
theorem not_derives {T : Set (Formula Count)} {φ : Formula Count} {M : Type w} [Nonempty M]
    {S : Str Count M} (hS : IsModel S T) {v : ℕ → M} (h : ¬ φ.Holds S v) : ¬ Derives T φ := by
  rintro ⟨Γ, hΓ, d⟩
  exact (soundness.{0, 0, w} Count).2.2.2 Γ φ M S v (fun γ hγ => hS γ (hΓ hγ) v) h d

/-- **logic.truth.eg-even-or-odd.** The counting rules and the sentence "every number is even or odd" are
sentences. The rules are true in `ℕ` and in `P`; the sentence is true in `ℕ` and false in `P`, since `X` is
neither `q + q` nor `q + q + 1`. So neither the sentence nor its negation is derivable from the counting
rules. The last part is the order of `P` as displayed: `n < n + 1 < X`, `X + n < X + (n + 1) < 2X` and
`nX < X²` for all natural numbers `n`. -/
theorem even_or_odd :
    (Sentences countingRules ∧ IsSentence evenOrOdd) ∧
    (IsModel (arith ℕ) countingRules ∧ True' (arith ℕ) evenOrOdd) ∧
    (IsModel (arith P) countingRules ∧ (∀ q : P, letter ≠ q + q ∧ letter ≠ q + q + 1) ∧
      ∀ v, ¬ evenOrOdd.Holds (arith P) v) ∧
    ¬ Derives countingRules evenOrOdd ∧ ¬ Derives countingRules evenOrOdd.not ∧
    ∀ n : ℕ, Pos (((n : ℤ[X]) + 1) - (n : ℤ[X])) ∧ Pos (X - ((n : ℤ[X]) + 1)) ∧
      Pos ((X + ((n : ℤ[X]) + 1)) - (X + (n : ℤ[X]))) ∧ Pos (2 * X - (X + ((n : ℤ[X]) + 1))) ∧
      Pos (X ^ 2 - (n : ℤ[X]) * X) := by
  have hP := model_of_counts P_counts
  have hN := model_of_counts nat_counts
  have tN : True' (arith ℕ) evenOrOdd := fun v => (holds_evenOrOdd v).2 nat_evenOrOdd
  have : Nonempty P := ⟨0⟩
  refine ⟨⟨sentences_counting, sentence_evenOrOdd⟩, ⟨hN, tN⟩,
    ⟨hP, fun q => not_or.1 (letter_not q), P_not_evenOrOdd⟩,
    not_derives hP (P_not_evenOrOdd fun _ => 0),
    not_derives hN (v := fun _ => 0) fun h => h (tN _), fun n => ?_⟩
  have e1 : ∀ c : ℤ, Pos (X - C c) := fun c => by
    rw [Pos, leadingCoeff_X_sub_C]; exact one_pos
  have e2 : Pos (1 : ℤ[X]) := by simp [Pos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert e2 using 1; ring
  · convert e1 (n + 1) using 1; simp
  · convert e2 using 1; ring
  · convert e1 (n + 1) using 1; simp; ring
  · convert (show Pos (X : ℤ[X]) by simp [Pos]).mul (e1 n) using 1; simp; ring

end Arche.Lessons.Next.N8Truth.EvenOrOdd
