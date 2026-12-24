import Arche.Lessons.RealClosed.ParametricDivision
import Arche.Lessons.RealClosed.CountSigns

/-! # Sturm's chains with parameters (step 3 of logic.real.elimination.proof)

The definitions of trees and lists in this file can be computed. -/

open Polynomial
namespace Arche.Lessons.RealClosed.ParametricChains
open Formulas Conditions ParametricDivision

universe u
variable {β : Type u}

/-! ### The coefficients of a polynomial in `x` and the parameters -/

/-- The sum of two lists of coefficients, here with the lowest coefficient first. -/
def addL : List (Poly β) → List (Poly β) → List (Poly β)
  | a :: p, b :: q => (a + b) :: addL p q
  | [], q => q
  | a :: p, [] => a :: p

/-- The product. -/
def mulL : List (Poly β) → List (Poly β) → List (Poly β)
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (0 :: mulL p q)

/-- The coefficients of a polynomial in the variable `x = none`. -/
def coeffs : Poly (Option β) → List (Poly β)
  | .var none => [0, 1]
  | .var (some b) => [.var b]
  | .int n => [.int n]
  | .add p q => addL (coeffs p) (coeffs q)
  | .mul p q => mulL (coeffs p) (coeffs q)
  | .neg p => (coeffs p).map (- ·)

/-- The same as a list of fractions, with the highest coefficient first. -/
def fracs (F : Poly (Option β)) : List (Frac β) := ((coeffs F).map (⟨·, 1⟩)).reverse

/-- The derivative with respect to `x`. -/
def deriv : Poly (Option β) → Poly (Option β)
  | .var none => 1
  | .var (some _) => 0
  | .int _ => 0
  | .add p q => deriv p + deriv q
  | .mul p q => deriv p * q + p * deriv q
  | .neg p => - deriv p

section Values
variable {R : Type*} [Field R] (v : β → R)

/-- The polynomial in `R[X]` for the parameters `v`. -/
noncomputable def asPoly (F : Poly (Option β)) : R[X] := F.eval fun o => o.elim X fun b => C (v b)

lemma eval_asPoly (F : Poly (Option β)) (c : R) :
    (asPoly v F).eval c = F.eval fun o => o.elim c v := by
  refine (Poly.map_eval _ (evalRingHom c) F).trans (congrArg (Poly.eval · F) (funext fun o => ?_))
  cases o <;> simp

lemma asPoly_deriv (F : Poly (Option β)) : asPoly v (deriv F) = derivative (asPoly v F) := by
  induction F with
  | var b => cases b <;> simp [deriv, asPoly, Poly.eval]
  | int n => simp [deriv, asPoly, Poly.eval]
  | add p q hp hq => simp_all [deriv, asPoly, Poly.eval]
  | mul p q hp hq => simp_all [deriv, asPoly, Poly.eval]
  | neg p hp => simp_all [deriv, asPoly, Poly.eval]

/-- The polynomial with the coefficients `l`, the lowest first. -/
noncomputable def low (l : List (Poly β)) : R[X] := horner X (l.map fun a => C (a.eval v))

lemma low_addL : ∀ p q : List (Poly β), low v (addL p q) = low v p + low v q
  | a :: p, b :: q => by
    have := low_addL p q
    simp only [low, addL, List.map_cons, horner, Poly.eval_add, C_add] at this ⊢
    rw [this]; ring
  | [], q => by simp [addL, low, horner]
  | a :: p, [] => by simp [addL, low, horner]

lemma low_map (φ : Poly β → Poly β) (d : R) (h : ∀ a, (φ a).eval v = d * a.eval v)
    (q : List (Poly β)) : low v (q.map φ) = C d * low v q := by
  induction q with
  | nil => simp [low, horner]
  | cons b q ih =>
    simp only [low, List.map_cons, horner, h, C_mul] at ih ⊢
    rw [ih]; ring

lemma low_mulL (p q : List (Poly β)) : low v (mulL p q) = low v p * low v q := by
  induction p with
  | nil => simp [mulL, low, horner]
  | cons a p ih =>
    rw [mulL, low_addL, low_map v _ (a.eval v) fun b => Poly.eval_mul v a b]
    have : low v (0 :: mulL p q) = X * low v (mulL p q) := by simp [low, horner]
    rw [this, ih]
    simp only [low, List.map_cons, horner]
    ring

lemma low_coeffs (F : Poly (Option β)) : low v (coeffs F) = asPoly v F := by
  induction F with
  | var b => cases b <;> simp [coeffs, low, horner, asPoly, Poly.eval]
  | int n => simp [coeffs, low, horner, asPoly, Poly.eval]
  | add p q hp hq => rw [coeffs, low_addL, hp, hq]; rfl
  | mul p q hp hq => rw [coeffs, low_mulL, hp, hq]; rfl
  | neg p hp =>
    rw [coeffs, low_map v _ (-1) fun a => by rw [Poly.eval_neg, neg_one_mul], hp]
    simp [asPoly, Poly.eval]

lemma toPoly_append (l : List (Frac β)) (a : Frac β) :
    toPoly v (l ++ [a]) = toPoly v l * X + C (a.val v) := by
  induction l with
  | nil => simp [toPoly]
  | cons b l ih =>
    simp only [List.cons_append, toPoly, ih, List.length_append, List.length_singleton]; ring

lemma toPoly_fracs (F : Poly (Option β)) : toPoly v (fracs F) = asPoly v F := by
  rw [← low_coeffs, fracs]
  induction coeffs F with
  | nil => simp [toPoly, low, horner]
  | cons a l ih =>
    rw [List.map_cons, List.reverse_cons, toPoly_append, ih]
    simp only [low, List.map_cons, horner, Frac.val, Poly.eval_one, div_one]
    ring

lemma allGood_fracs (F : Poly (Option β)) : AllGood v (fracs F) := by
  intro a ha
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
  simp [Frac.Good]

end Values

/-! ### The chain -/

/-- Leave out the highest coefficients that are `0`. -/
def strip : List (Frac β) → Tree β (List (Frac β))
  | [] => .leaf []
  | b :: q =>
    .cases b.signPoly (fun _ => .leaf (b :: q)) (fun _ => strip q) (fun _ => .leaf (b :: q))

/-- The members after `p` of the chain that starts with `p, q`. The case that the highest coefficient
of `q` is `0` is a case of its own. -/
def after (p : List (Frac β)) : List (Frac β) → Tree β (List (List (Frac β)))
  | [] => .leaf []
  | b :: q =>
    let rest := fun _ : Unit =>
      (after (b :: q) ((remainder b q p).map .neg)).bind fun l => .leaf ((b :: q) :: l)
    .cases b.signPoly rest (fun _ => after p q) rest
termination_by q => q.length
decreasing_by
  · simpa [Nat.lt_succ_iff] using length_remainder b q p
  · simp

/-- The signs of the highest coefficients, and the degrees. -/
def signs : List (List (Frac β)) → Tree β (List (SignType × ℕ))
  | [] => .leaf []
  | [] :: l => signs l
  | (b :: q) :: l => (signs l).bind fun t =>
      .cases b.signPoly (fun _ => .leaf ((-1, q.length) :: t)) (fun _ => .leaf ((0, q.length) :: t))
        (fun _ => .leaf ((1, q.length) :: t))

/-- `V(-∞) - V(∞)` from the signs of the highest coefficients and the degrees. -/
def difference (l : List (SignType × ℕ)) : ℤ :=
  SturmChain.changes (0 : ℚ) (l.map fun s => (-1) ^ s.2 * (s.1 : ℚ)) -
    SturmChain.changes (0 : ℚ) (l.map fun s => (s.1 : ℚ))

/-- `Q(F, g)`, where `f` is the list of the coefficients of `F` without the highest zeros. -/
def number (F : Poly (Option β)) (f : List (Frac β)) (g : Poly (Option β)) : Tree β ℤ :=
  (after f (fracs (deriv F * g))).bind fun l => (signs (f :: l)).bind fun s => .leaf (difference s)

/-! ### The chain is computed correctly -/

section Correct
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {v : β → R}

/-- No denominator is `0`, and the highest coefficient exists and is not `0`. -/
def Proper (v : β → R) (l : List (Frac β)) : Prop :=
  AllGood v l ∧ ∃ b q, l = b :: q ∧ b.val v ≠ 0

lemma run_cases {A : Type*} {b : Frac β} (hb : b.Good v) (t₁ t₂ t₃ : Unit → Tree β A) :
    (Tree.cases b.signPoly t₁ t₂ t₃).run v = if b.val v < 0 then (t₁ ()).run v else
      if b.val v = 0 then (t₂ ()).run v else (t₃ ()).run v := by
  have h := Frac.sign_signPoly hb
  have h1 : b.signPoly.eval v < 0 ↔ b.val v < 0 := by
    rw [← sign_eq_neg_one_iff, h, sign_eq_neg_one_iff]
  have h2 : b.signPoly.eval v = 0 ↔ b.val v = 0 := by rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  simp only [Tree.run_cases, h1, h2]

lemma run_strip {l : List (Frac β)} (hl : AllGood v l) :
    toPoly v ((strip l).run v) = toPoly v l ∧
      ((strip l).run v = [] ∨ Proper v ((strip l).run v)) := by
  induction l with
  | nil => simp [strip, Tree.run]
  | cons b q ih =>
    obtain ⟨h1, h2⟩ := ih fun x h => hl x (by simp [h])
    rw [strip, run_cases (hl b (by simp))]
    rcases lt_trichotomy (b.val v) 0 with h | h | h
    · rw [ite_eq_left h]; exact ⟨rfl, .inr ⟨hl, b, q, rfl, h.ne⟩⟩
    · rw [ite_eq_right h.not_lt, ite_eq_left h, toPoly, h]; simpa using ⟨h1, h2⟩
    · rw [ite_eq_right h.not_gt, ite_eq_right h.ne']; exact ⟨rfl, .inr ⟨hl, b, q, rfl, h.ne'⟩⟩

lemma run_after (p q : List (Frac β)) (hp : AllGood v p) (hq : AllGood v q) :
    ((after p q).run v).map (toPoly v) = SturmChain.after (toPoly v p) (toPoly v q) ∧
      ∀ l ∈ (after p q).run v, Proper v l := by
  match q with
  | [] => simp [after, Tree.run, toPoly, SturmChain.after_zero]
  | b :: q =>
    rw [after, run_cases (hq b (by simp))]
    have hq' : AllGood v q := fun x h => hq x (by simp [h])
    by_cases h : b.val v = 0
    · rw [ite_eq_right h.not_lt, ite_eq_left h, toPoly, h, C_0, zero_mul, zero_add]
      exact run_after p q hp hq'
    · have hneg : AllGood v ((remainder b q p).map .neg) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (remainder_spec h hq p hp).1 y hy
      obtain ⟨h1, h2⟩ := run_after (b :: q) ((remainder b q p).map .neg) hq hneg
      rw [ite_eq_right h, ite_self, Tree.run_bind]
      refine ⟨?_, ?_⟩
      · rw [Tree.run, List.map_cons, h1, SturmChain.after_of_ne (toPoly_ne_zero h), toPoly_neg,
          toPoly_remainder h hq hp]
      · rw [Tree.run, List.forall_mem_cons]
        exact ⟨⟨hq, b, q, rfl, h⟩, h2⟩
termination_by q.length
decreasing_by
  · simp
  · simpa [Nat.lt_succ_iff] using length_remainder b q p

lemma run_signs (l : List (List (Frac β))) (hl : ∀ m ∈ l, Proper v m) : (signs l).run v =
    (l.map (toPoly v)).map fun p => (SignType.sign p.leadingCoeff, p.natDegree) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨hgood, b, q, rfl, hb⟩ := hl m (by simp)
    rw [signs, Tree.run_bind, ih fun m h => hl m (by simp [h]), run_cases (hgood b (by simp)),
      List.map_cons, List.map_cons, leadingCoeff_toPoly hb, natDegree_toPoly hb]
    rcases hb.lt_or_gt with h | h
    · rw [ite_eq_left h, sign_neg h]; rfl
    · rw [ite_eq_right h.not_gt, ite_eq_right hb, sign_pos h]; rfl

lemma difference_eq (l : List R[X]) :
    difference (l.map fun p => (SignType.sign p.leadingCoeff, p.natDegree)) =
      (SturmChain.changes 0 (l.map fun p => (-1) ^ p.natDegree * p.leadingCoeff) : ℤ) -
        SturmChain.changes 0 (l.map leadingCoeff) := by
  have hs : ∀ a : R, SignType.sign ((SignType.sign a : SignType) : ℚ) = SignType.sign a := by
    intro a; cases SignType.sign a <;> simp
  rw [difference, List.map_map, List.map_map]
  congr 2
  · refine SturmChain.changes_congr _ _ _ (fun p _ => ?_) (by simp)
    simp only [Function.comp_apply, sign_mul, hs, sign_pow, Left.sign_neg, sign_one]
  · exact SturmChain.changes_congr _ _ _ (fun p _ => hs _) (by simp)

/-- The numbers `Q(f, g)` are computed with parameters. -/
theorem run_number (F g : Poly (Option β)) {f : List (Frac β)} (hf : Proper v f)
    (hF : toPoly v f = asPoly v F) :
    (number F f g).run v = SturmChain.Q (asPoly v F) (asPoly v g) := by
  obtain ⟨h1, h2⟩ := run_after f (fracs (deriv F * g)) hf.1 (allGood_fracs v _)
  have hm : asPoly v (deriv F * g) = derivative (asPoly v F) * asPoly v g := by
    rw [← asPoly_deriv]; exact Poly.eval_mul _ _ _
  rw [number, Tree.run_bind, Tree.run_bind, run_signs _ (List.forall_mem_cons.2 ⟨hf, h2⟩), Tree.run,
    difference_eq, List.map_cons, h1, hF, toPoly_fracs, hm]
  rfl

end Correct
end Arche.Lessons.RealClosed.ParametricChains
