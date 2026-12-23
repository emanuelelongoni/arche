import Arche.Lessons.RealClosed.Formulas
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Conditions on signs

Combinations with "and" and "or" of conditions `p = 0` and `p > 0` with polynomials `p` over `ℤ`, and
their formulas. All functions in this file can be computed, except the auxiliary `Poly.toMv`. -/

open FirstOrder FirstOrder.Language FirstOrder.Ring
namespace Arche.Lessons.RealClosed.Conditions
open Formulas

universe u
variable {α β γ : Type u}

/-- A polynomial over `ℤ` with the variables `β`, written as an expression. -/
inductive Poly (β : Type u) : Type u
  | var (b : β) | int (n : ℤ)
  | add (p q : Poly β) | mul (p q : Poly β) | neg (p : Poly β)
  deriving Repr

namespace Poly

/-- The sum. Integers are added at once, and `0` is left out. -/
def plus : Poly β → Poly β → Poly β
  | int a, int b => int (a + b)
  | int a, q => if a = 0 then q else add (int a) q
  | p, int b => if b = 0 then p else add p (int b)
  | p, q => add p q

/-- The product. Integers are multiplied at once, and factors `0` and `1` are simplified. -/
def times : Poly β → Poly β → Poly β
  | int a, int b => int (a * b)
  | int a, q => if a = 0 then int 0 else if a = 1 then q else mul (int a) q
  | p, int b => if b = 0 then int 0 else if b = 1 then p else mul p (int b)
  | p, q => mul p q

/-- The negative. -/
def minus : Poly β → Poly β
  | int a => int (-a)
  | neg p => p
  | p => neg p

instance : Zero (Poly β) := ⟨int 0⟩
instance : One (Poly β) := ⟨int 1⟩
instance : Add (Poly β) := ⟨plus⟩
instance : Mul (Poly β) := ⟨times⟩
instance : Neg (Poly β) := ⟨minus⟩

/-- The value at the point `v`. -/
def eval {R : Type*} [CommRing R] (v : β → R) : Poly β → R
  | var b => v b
  | int n => n
  | add p q => p.eval v + q.eval v
  | mul p q => p.eval v * q.eval v
  | neg p => - p.eval v

/-- The polynomial itself. -/
noncomputable def toMv : Poly β → MvPolynomial β ℤ := eval MvPolynomial.X

section Eval
variable {R : Type*} [CommRing R] (v : β → R)

@[simp] lemma eval_var (b : β) : (var b).eval v = v b := rfl
@[simp] lemma eval_int (n : ℤ) : (int n : Poly β).eval v = n := rfl
@[simp] lemma eval_zero : (0 : Poly β).eval v = 0 := Int.cast_zero
@[simp] lemma eval_one : (1 : Poly β).eval v = 1 := Int.cast_one

@[simp] lemma eval_add (p q : Poly β) : (p + q).eval v = p.eval v + q.eval v := by
  change (plus p q).eval v = _
  fun_cases plus p q <;> simp_all [eval]

@[simp] lemma eval_mul (p q : Poly β) : (p * q).eval v = p.eval v * q.eval v := by
  change (times p q).eval v = _
  fun_cases times p q <;> simp_all [eval]

@[simp] lemma eval_neg (p : Poly β) : (-p).eval v = - p.eval v := by
  change (minus p).eval v = _
  fun_cases minus p <;> simp_all [eval]

lemma map_eval {S : Type*} [CommRing S] (φ : R →+* S) (p : Poly β) :
    φ (p.eval v) = p.eval fun b => φ (v b) := by
  induction p with
  | var b => rfl
  | int n => exact map_intCast φ n
  | add p q hp hq => rw [eval, eval, map_add, hp, hq]
  | mul p q hp hq => rw [eval, eval, map_mul, hp, hq]
  | neg p hp => rw [eval, eval, map_neg, hp]

lemma eval_eq_aeval (p : Poly β) : p.eval v = MvPolynomial.aeval v p.toMv := by
  have := map_eval MvPolynomial.X (MvPolynomial.aeval (R := ℤ) v).toRingHom p
  simpa [toMv] using this.symm

end Eval

/-- Other names for the variables. -/
def rename (f : β → γ) : Poly β → Poly γ
  | var b => .var (f b)
  | int n => .int n
  | add p q => .add (p.rename f) (q.rename f)
  | mul p q => .mul (p.rename f) (q.rename f)
  | neg p => .neg (p.rename f)

lemma eval_rename {R : Type*} [CommRing R] (f : β → γ) (v : γ → R) (p : Poly β) :
    (p.rename f).eval v = p.eval (v ∘ f) := by
  induction p <;> simp_all [rename, eval]

/-- The number `1 + ⋯ + 1` as a term. -/
def natTerm : ℕ → Language.ring.Term β
  | 0 => 0
  | n + 1 => natTerm n + 1

/-- The polynomial as a term of the language. -/
def toTerm : Poly β → Language.ring.Term β
  | var b => .var b
  | int (.ofNat n) => natTerm n
  | int (.negSucc n) => - natTerm (n + 1)
  | add p q => p.toTerm + q.toTerm
  | mul p q => p.toTerm * q.toTerm
  | neg p => - p.toTerm

/-- Each term of `L` is a polynomial over `ℤ`. -/
def ofTerm : L.Term β → Poly β
  | .var b => .var b
  | .func (.inl .add) t => ofTerm (t 0) + ofTerm (t 1)
  | .func (.inl .mul) t => ofTerm (t 0) * ofTerm (t 1)
  | .func (.inl .neg) t => - ofTerm (t 0)
  | .func (.inl .zero) _ => 0
  | .func (.inl .one) _ => 1

variable {R : Type*} [CommRing R] [LE R] (v : β → R)

omit [LE R] in
lemma realize_natTerm [CompatibleRing R] (n : ℕ) : (natTerm n).realize v = n := by
  induction n with
  | zero => simp [natTerm]
  | succ n ih => simp [natTerm, ih]

lemma realize_toTerm (p : Poly β) : (up p.toTerm).realize v = p.eval v := by
  let _ := compatibleRingOfRing R
  rw [realize_up]
  induction p with
  | var b => rfl
  | int n =>
    cases n with
    | ofNat n => simp [toTerm, eval, realize_natTerm]
    | negSucc n => simp [toTerm, eval, realize_natTerm]
  | add p q hp hq => rw [toTerm, eval, ← hp, ← hq]; exact realize_add _ _ _
  | mul p q hp hq => rw [toTerm, eval, ← hp, ← hq]; exact realize_mul _ _ _
  | neg p hp => rw [toTerm, eval, ← hp]; exact realize_neg _ _

lemma eval_ofTerm (t : L.Term β) : (ofTerm t).eval v = t.realize v := by
  induction t with
  | var b => rfl
  | func f t ih =>
    rcases f with f | f
    · cases f
      · exact (eval_add _ _ _).trans (congrArg₂ (· + ·) (ih 0) (ih 1))
      · exact (eval_mul _ _ _).trans (congrArg₂ (· * ·) (ih 0) (ih 1))
      · exact (eval_neg _ _).trans (congrArg (- ·) (ih 0))
      · exact eval_zero v
      · exact eval_one v
    · exact f.elim

end Poly

/-- A combination with "and" and "or" of conditions `p = 0` and `p > 0`. -/
inductive Comb (β : Type u) : Type u
  | tt | ff
  | zero (p : Poly β) | pos (p : Poly β)
  | and (c d : Comb β) | or (c d : Comb β)
  deriving Repr

namespace Comb

/-- The condition is true at the point `v`. -/
def Holds {R : Type*} [CommRing R] [LT R] (v : β → R) : Comb β → Prop
  | tt => True
  | ff => False
  | zero p => p.eval v = 0
  | pos p => 0 < p.eval v
  | and c d => c.Holds v ∧ d.Holds v
  | or c d => c.Holds v ∨ d.Holds v

/-- The formula without quantifiers for the condition. -/
def toFormula : Comb β → L.Formula β
  | tt => ⊤
  | ff => ⊥
  | zero p => eq (p.toTerm.relabel .inl) 0
  | pos p => ∼(le (p.toTerm.relabel .inl) 0)
  | and c d => c.toFormula ⊓ d.toFormula
  | or c d => c.toFormula ⊔ d.toFormula

lemma isQF_toFormula (c : Comb β) : c.toFormula.IsQF := by
  induction c with
  | tt => exact BoundedFormula.IsQF.top
  | ff => exact BoundedFormula.IsQF.falsum
  | zero p => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | pos p => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  | and c d hc hd => exact hc.inf hd
  | or c d hc hd => exact hc.sup hd

/-- The negation: `p ≠ 0` is `p > 0 ∨ -p > 0`, and `¬ p > 0` is `p = 0 ∨ -p > 0`. -/
def neg : Comb β → Comb β
  | tt => ff
  | ff => tt
  | zero p => or (pos p) (pos (-p))
  | pos p => or (zero p) (pos (-p))
  | and c d => or c.neg d.neg
  | or c d => and c.neg d.neg

/-- Other names for the variables. -/
def map (f : β → γ) : Comb β → Comb γ
  | tt => tt
  | ff => ff
  | zero p => zero (p.rename f)
  | pos p => pos (p.rename f)
  | and c d => and (c.map f) (d.map f)
  | or c d => or (c.map f) (d.map f)

section Holds
variable {R : Type*} [CommRing R]

lemma holds_map [LT R] (f : β → γ) (v : γ → R) (c : Comb β) :
    (c.map f).Holds v ↔ c.Holds (v ∘ f) := by
  induction c <;> simp_all [map, Holds, Poly.eval_rename]

variable [LinearOrder R] (v : β → R)

lemma realize_toFormula (c : Comb β) : c.toFormula.Realize v ↔ c.Holds v := by
  have h : ∀ p : Poly β, (up (p.toTerm.relabel (Sum.inl : β → β ⊕ Fin 0))).realize
      (Sum.elim v default) = p.eval v := by
    intro p
    let _ := compatibleRingOfRing R
    rw [realize_up, ← Poly.realize_toTerm, realize_up]
    exact Term.realize_relabel
  have h0 : (up (0 : Language.ring.Term (β ⊕ Fin 0))).realize (Sum.elim v default) = 0 :=
    (Poly.realize_toTerm _ 0).trans (Poly.eval_zero _)
  induction c with
  | tt => simp [toFormula, Holds, Formula.Realize]
  | ff => simp [toFormula, Holds, Formula.Realize]
  | zero p => rw [toFormula, Holds, Formula.Realize, realize_eq, h, h0]
  | pos p => rw [toFormula, Holds, Formula.Realize, BoundedFormula.realize_not, realize_le, h, h0, not_le]
  | and c d hc hd => exact BoundedFormula.realize_inf.trans (and_congr hc hd)
  | or c d hc hd => exact BoundedFormula.realize_sup.trans (or_congr hc hd)

variable [IsStrictOrderedRing R]

lemma holds_neg (c : Comb β) : c.neg.Holds v ↔ ¬ c.Holds v := by
  induction c with
  | tt => simp [neg, Holds]
  | ff => simp [neg, Holds]
  | zero p => simp [neg, Holds, lt_or_lt_iff_ne, eq_comm]
  | pos p => simp [neg, Holds, le_iff_eq_or_lt]
  | and c d hc hd => simp only [neg, Holds, hc, hd, not_and_or]
  | or c d hc hd => simp only [neg, Holds, hc, hd, not_or]

end Holds

end Comb
end Arche.Lessons.RealClosed.Conditions
