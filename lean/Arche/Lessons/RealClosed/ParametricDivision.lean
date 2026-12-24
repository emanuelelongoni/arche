import Arche.Lessons.RealClosed.Conditions
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Division with parameters (for step 3 of logic.real.elimination.proof)

A polynomial in `x` whose coefficients depend on parameters is a list of coefficients, and these are
fractions of polynomials over `ℤ` in the parameters. A distinction of cases by signs is a tree. All
functions on lists and trees in this file can be computed; the values at a point are used in proofs. -/

open Polynomial
namespace Arche.Lessons.RealClosed.ParametricDivision
open Formulas Conditions

universe u
variable {β : Type u}

/-! ### Distinctions of cases -/

/-- A finite distinction of cases by the signs of polynomials in the parameters. -/
inductive Tree (β : Type u) (A : Type*)
  | leaf (a : A)
  | branch (p : Poly β) (neg zero pos : Tree β A)

namespace Tree
variable {A B : Type*}

/-- Go on with each result. -/
def bind : Tree β A → (A → Tree β B) → Tree β B
  | leaf a, k => k a
  | branch p a b c, k => branch p (a.bind k) (b.bind k) (c.bind k)

/-- The result for the parameters `v`. -/
def run {R : Type*} [CommRing R] [LinearOrder R] (v : β → R) : Tree β A → A
  | leaf a => a
  | branch p a b c => if p.eval v < 0 then a.run v else if p.eval v = 0 then b.run v else c.run v

lemma run_bind {R : Type*} [CommRing R] [LinearOrder R] (v : β → R) (t : Tree β A)
    (k : A → Tree β B) : (t.bind k).run v = (k (t.run v)).run v := by
  induction t with
  | leaf a => rfl
  | branch p a b c ha hb hc => simp only [bind, run]; split_ifs <;> assumption

/-- Distinguish the three cases for the sign of `p`. If `p` is an integer, the case is known. -/
def cases (p : Poly β) (a b c : Unit → Tree β A) : Tree β A :=
  match p with
  | .int n => if n < 0 then a () else if n = 0 then b () else c ()
  | p => branch p (a ()) (b ()) (c ())

lemma run_cases {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (v : β → R)
    (p : Poly β) (a b c : Unit → Tree β A) : (cases p a b c).run v =
      if p.eval v < 0 then (a ()).run v else if p.eval v = 0 then (b ()).run v else (c ()).run v := by
  unfold cases
  split
  · rw [Poly.eval_int]
    simp only [Int.cast_lt_zero, Int.cast_eq_zero]
    split_ifs <;> rfl
  · rfl

/-- "`p` has this sign, and `c`". -/
def both (s c : Comb β) : Comb β :=
  match c with
  | .ff => .ff
  | .tt => s
  | c => .and s c

/-- "`c` or `d`". -/
def either (c d : Comb β) : Comb β :=
  match c, d with
  | .ff, d => d
  | c, .ff => c
  | c, d => .or c d

lemma holds_both {R : Type*} [CommRing R] [LT R] (v : β → R) (c d : Comb β) :
    (both c d).Holds v ↔ c.Holds v ∧ d.Holds v := by
  unfold both; split <;> simp [Comb.Holds]

lemma holds_either {R : Type*} [CommRing R] [LT R] (v : β → R) (c d : Comb β) :
    (either c d).Holds v ↔ c.Holds v ∨ d.Holds v := by
  unfold either; split <;> simp [Comb.Holds]

/-- The condition under which the answer is "yes". -/
def toComb : Tree β Bool → Comb β
  | leaf true => .tt
  | leaf false => .ff
  | branch p a b c =>
    either (both (.pos (-p)) a.toComb) (either (both (.zero p) b.toComb) (both (.pos p) c.toComb))

lemma holds_toComb {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (v : β → R)
    (t : Tree β Bool) : t.toComb.Holds v ↔ t.run v = true := by
  induction t with
  | leaf a => cases a <;> simp [toComb, run, Comb.Holds]
  | branch p a b c ha hb hc =>
    simp only [toComb, run, holds_either, holds_both, Comb.Holds, ha, hb, hc, Poly.eval_neg, neg_pos]
    rcases lt_trichotomy (p.eval v) 0 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]

end Tree

/-! ### Fractions -/

/-- A fraction of two polynomials in the parameters. -/
structure Frac (β : Type u) where
  num : Poly β
  den : Poly β

namespace Frac
variable {R : Type*} [Field R] (v : β → R)

/-- The value; it is used if the denominator is not `0`. -/
def val (a : Frac β) : R := a.num.eval v / a.den.eval v

/-- The denominator is not `0`. -/
def Good (a : Frac β) : Prop := a.den.eval v ≠ 0

/-- `a - c b`. -/
def subMul (c a b : Frac β) : Frac β :=
  ⟨a.num * (c.den * b.den) + -(c.num * b.num * a.den), a.den * (c.den * b.den)⟩

def div (a b : Frac β) : Frac β := ⟨a.num * b.den, a.den * b.num⟩

def neg (a : Frac β) : Frac β := ⟨-a.num, a.den⟩

/-- A fraction `p/q` has the sign of `pq`. -/
def signPoly (a : Frac β) : Poly β := a.num * a.den

variable {v}

lemma good_subMul {c a b : Frac β} (hc : c.Good v) (ha : a.Good v) (hb : b.Good v) :
    (subMul c a b).Good v := by
  simpa [Good, subMul] using ⟨ha, hc, hb⟩

lemma val_subMul {c a b : Frac β} (hc : c.Good v) (ha : a.Good v) (hb : b.Good v) :
    (subMul c a b).val v = a.val v - c.val v * b.val v := by
  unfold Good at hc ha hb
  simp only [val, subMul, Poly.eval_add, Poly.eval_mul, Poly.eval_neg]
  field_simp
  ring

lemma val_div (a b : Frac β) : (div a b).val v = a.val v / b.val v := by
  simp only [val, div, Poly.eval_mul, div_div_div_eq]

lemma val_neg (a : Frac β) : (neg a).val v = - a.val v := by
  simp only [val, neg, Poly.eval_neg, neg_div]

lemma num_ne_zero {a : Frac β} (h : a.val v ≠ 0) : a.num.eval v ≠ 0 :=
  fun h' => h (by rw [val, h', zero_div])

variable [LinearOrder R] [IsStrictOrderedRing R]

lemma sign_signPoly {a : Frac β} (ha : a.Good v) :
    SignType.sign (a.signPoly.eval v) = SignType.sign (a.val v) := by
  have h : a.signPoly.eval v = a.val v * a.den.eval v ^ 2 := by
    rw [signPoly, Poly.eval_mul, val]; unfold Good at ha; field_simp
  have : 0 < a.den.eval v ^ 2 := by have : a.den.eval v ≠ 0 := ha; positivity
  rw [h, sign_mul, sign_pos this, mul_one]

end Frac

/-! ### Polynomials in `x` as lists, with the highest coefficient first -/

section Lists
variable {R : Type*} [Field R] (v : β → R)

/-- The polynomial with the coefficients `l`. -/
noncomputable def toPoly : List (Frac β) → R[X]
  | [] => 0
  | a :: l => C (a.val v) * X ^ l.length + toPoly l

/-- No denominator in the list is `0`. -/
def AllGood (l : List (Frac β)) : Prop := ∀ a ∈ l, a.Good v

lemma degree_toPoly_lt (l : List (Frac β)) : (toPoly v l).degree < l.length := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih =>
    refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_)
      (ih.trans ?_)) <;> exact_mod_cast Nat.lt_succ_self _

lemma toPoly_neg (l : List (Frac β)) : toPoly v (l.map Frac.neg) = - toPoly v l := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih => simp only [List.map_cons, toPoly, ih, List.length_map, Frac.val_neg, C_neg]; ring

variable {v}

lemma natDegree_toPoly {b : Frac β} {q : List (Frac β)} (hb : b.val v ≠ 0) :
    (toPoly v (b :: q)).natDegree = q.length := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [toPoly, degree_add_eq_left_of_degree_lt] <;> rw [degree_C_mul_X_pow _ hb]
  exact degree_toPoly_lt v q

lemma leadingCoeff_toPoly {b : Frac β} {q : List (Frac β)} (hb : b.val v ≠ 0) :
    (toPoly v (b :: q)).leadingCoeff = b.val v := by
  rw [leadingCoeff, natDegree_toPoly hb, toPoly, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl,
    coeff_eq_zero_of_degree_lt (degree_toPoly_lt v q), add_zero]

lemma toPoly_ne_zero {b : Frac β} {q : List (Frac β)} (hb : b.val v ≠ 0) :
    toPoly v (b :: q) ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_toPoly hb]; exact hb

/-- `p - c q x^k`, where `k` is the difference of the lengths. -/
def subTop (c : Frac β) : List (Frac β) → List (Frac β) → List (Frac β)
  | a :: p, b :: q => Frac.subMul c a b :: subTop c p q
  | [], _ => []
  | a :: p, [] => a :: p

lemma length_subTop (c : Frac β) : ∀ p q : List (Frac β), (subTop c p q).length = p.length
  | a :: p, b :: q => by simp [subTop, length_subTop c p q]
  | [], _ => by simp [subTop]
  | a :: p, [] => by simp [subTop]

lemma allGood_subTop {c : Frac β} (hc : c.Good v) : ∀ {p q : List (Frac β)}, AllGood v p →
    AllGood v q → AllGood v (subTop c p q)
  | a :: p, b :: q, hp, hq => by
    rw [AllGood, subTop, List.forall_mem_cons]
    exact ⟨Frac.good_subMul hc (hp a (by simp)) (hq b (by simp)),
      allGood_subTop hc (fun x h => hp x (by simp [h])) fun x h => hq x (by simp [h])⟩
  | [], _, hp, _ => by simpa [subTop] using hp
  | a :: p, [], hp, _ => by simpa [subTop] using hp

lemma toPoly_subTop {c : Frac β} (hc : c.Good v) : ∀ {p q : List (Frac β)}, AllGood v p →
    AllGood v q → q.length ≤ p.length →
    toPoly v (subTop c p q) = toPoly v p - C (c.val v) * X ^ (p.length - q.length) * toPoly v q
  | a :: p, b :: q, hp, hq, h => by
    have hl : q.length ≤ p.length := by simpa using h
    rw [subTop, toPoly, toPoly_subTop hc (fun x h => hp x (by simp [h]))
      (fun x h => hq x (by simp [h])) hl, toPoly, toPoly, length_subTop,
      Frac.val_subMul hc (hp a (by simp)) (hq b (by simp)), List.length_cons, List.length_cons,
      Nat.add_sub_add_right, C_sub, C_mul]
    have : (X : R[X]) ^ p.length = X ^ (p.length - q.length) * X ^ q.length := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    rw [this]; ring
  | [], q, _, _, h => by
    obtain rfl : q = [] := by simpa using h
    simp [subTop, toPoly]
  | a :: p, [], _, _, _ => by simp [subTop, toPoly]

/-- The remainder of `p` for the division by `b x^m + q`, where `m` is the length of `q`. -/
def remainder (b : Frac β) (q : List (Frac β)) : List (Frac β) → List (Frac β)
  | [] => []
  | a :: p => if p.length < q.length then a :: p else remainder b q (subTop (a.div b) p q)
termination_by p => p.length
decreasing_by simp [length_subTop]

lemma length_remainder (b : Frac β) (q p : List (Frac β)) :
    (remainder b q p).length ≤ q.length := by
  induction p using remainder.induct b q with
  | case1 => simp [remainder]
  | case2 a p h => rw [remainder, ite_eq_left h]; exact h
  | case3 a p h ih => rwa [remainder, ite_eq_right h]

lemma remainder_spec {b : Frac β} {q : List (Frac β)} (hb : b.val v ≠ 0) (hq : AllGood v (b :: q))
    (p : List (Frac β)) (hp : AllGood v p) : AllGood v (remainder b q p) ∧
      ∃ d, toPoly v p = toPoly v (b :: q) * d + toPoly v (remainder b q p) := by
  induction p using remainder.induct b q with
  | case1 => exact ⟨by simpa [remainder] using hp, 0, by simp [remainder]⟩
  | case2 a p h => rw [remainder, ite_eq_left h]; exact ⟨hp, 0, by simp⟩
  | case3 a p h ih =>
    have hc : (a.div b).Good v := by
      simpa [Frac.Good, Frac.div] using ⟨hp a (by simp), Frac.num_ne_zero hb⟩
    have hp' : AllGood v p := fun x h => hp x (by simp [h])
    have hq' : AllGood v q := fun x h => hq x (by simp [h])
    obtain ⟨h1, d, h2⟩ := ih (allGood_subTop hc hp' hq')
    rw [remainder, ite_eq_right h]
    refine ⟨h1, d + C ((a.div b).val v) * X ^ (p.length - q.length), ?_⟩
    rw [toPoly_subTop hc hp' hq' (not_lt.1 h)] at h2
    have hl : (X : R[X]) ^ p.length = X ^ (p.length - q.length) * X ^ q.length := by
      rw [← pow_add, Nat.sub_add_cancel (not_lt.1 h)]
    have hab : C (a.val v) = C ((a.div b).val v) * C (b.val v) := by
      rw [← C_mul, Frac.val_div, div_mul_cancel₀ _ hb]
    rw [mul_add, add_right_comm, ← h2, toPoly, toPoly, hl, hab]
    ring

/-- It is the remainder of the division in `R[X]`. -/
lemma toPoly_remainder {b : Frac β} {q p : List (Frac β)} (hb : b.val v ≠ 0)
    (hq : AllGood v (b :: q)) (hp : AllGood v p) :
    toPoly v (remainder b q p) = toPoly v p % toPoly v (b :: q) := by
  obtain ⟨-, d, hd⟩ := remainder_spec hb hq p hp
  have hlt : (toPoly v (remainder b q p)).degree < (toPoly v (b :: q)).degree := by
    rw [degree_eq_natDegree (toPoly_ne_zero hb), natDegree_toPoly hb]
    exact (degree_toPoly_lt v _).trans_le (by exact_mod_cast length_remainder b q p)
  rw [hd, add_mod, EuclideanDomain.mod_eq_zero.2 (dvd_mul_right _ _), zero_add,
    (mod_eq_self_iff (toPoly_ne_zero hb)).2 hlt]

end Lists
end Arche.Lessons.RealClosed.ParametricDivision
