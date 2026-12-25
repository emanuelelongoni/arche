import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.quotient.kill.adjoin-root.yaml`.

`_root_.AdjoinRoot f` is Mathlib's name for the quotient `R[X] / (f)`. In it `root f` is the coset of `X`,
`of f a` is the coset of the constant `a`, and `mk f p` is the coset of the polynomial `p`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.AdjoinRoot

open Polynomial
open _root_.AdjoinRoot (root of mk)

/-! ### Normal forms -/

/-- If the leading coefficient of `f` is `1`, each coset contains exactly one polynomial of smaller degree
than `f` (the polynomial `0` counts as one, its degree is `⊥`). -/
theorem one_remainder {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (z : _root_.AdjoinRoot f) : ∃! r : R[X], r.degree < f.degree ∧ mk f r = z := by
  obtain ⟨p, rfl⟩ := _root_.AdjoinRoot.mk_surjective z
  refine ⟨p %ₘ f, ⟨degree_modByMonic_lt p hf, ?_⟩, ?_⟩
  · rw [_root_.AdjoinRoot.mk_eq_mk]
    exact ⟨-(p /ₘ f), by linear_combination modByMonic_add_div p f⟩
  · rintro r ⟨hr, e⟩
    obtain ⟨q, hq⟩ := _root_.AdjoinRoot.mk_eq_mk.1 e
    exact (div_modByMonic_unique (-q) r hf ⟨by linear_combination hq, hr⟩).2.symm

/-- The quotient by a polynomial of degree `n` with leading coefficient `1` has `|R| ^ n` elements. -/
theorem card_quotient {R : Type*} [CommRing R] [Nontrivial R] [Finite R] {f : R[X]} (hf : f.Monic) :
    Nat.card (_root_.AdjoinRoot f) = Nat.card R ^ f.natDegree := by
  rw [Nat.card_congr (_root_.AdjoinRoot.powerBasis' hf).basis.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
    _root_.AdjoinRoot.powerBasis'_dim]

/-- For a polynomial of degree two with leading coefficient `1`, over any commutative ring with `1 ≠ 0`,
each element of the quotient is `a + bx` for exactly one pair `a, b`. -/
theorem one_pair {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (h2 : f.natDegree = 2) (z : _root_.AdjoinRoot f) :
    ∃! p : R × R, z = of f p.1 + of f p.2 * root f := by
  have lt : ∀ a b : R, (C a + C b * X).degree < f.degree := fun a b => by
    rw [degree_eq_natDegree hf.ne_zero, h2, add_comm]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have val : ∀ a b : R, mk f (C a + C b * X) = of f a + of f b * root f := fun a b => by
    rw [map_add, map_mul, _root_.AdjoinRoot.mk_C, _root_.AdjoinRoot.mk_C, _root_.AdjoinRoot.mk_X]
  obtain ⟨r, ⟨hr, rfl⟩, un⟩ := one_remainder hf z
  have hr1 : r.natDegree ≤ 1 := by
    rw [degree_eq_natDegree hf.ne_zero, h2] at hr
    exact natDegree_le_of_degree_le (Order.le_of_lt_succ hr)
  obtain ⟨b, a, e⟩ := exists_eq_X_add_C_of_natDegree_le_one hr1
  refine ⟨(a, b), ?_, ?_⟩
  · change mk f r = of f a + of f b * root f
    rw [← val, e, add_comm]
  · rintro ⟨c, d⟩ h
    have h' := un (C c + C d * X) ⟨lt c d, by rw [val]; exact h.symm⟩
    rw [e] at h'
    have h0 := congrArg (fun q : R[X] => q.coeff 0) h'
    have h1 := congrArg (fun q : R[X] => q.coeff 1) h'
    simp [coeff_C] at h0 h1
    rw [h0, h1]

/-- Two elements `a + bx` and `c + dx` are equal only if `a = c` and `b = d`. -/
theorem pair_ext {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (h2 : f.natDegree = 2) {a b c d : R} :
    of f a + of f b * root f = of f c + of f d * root f ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have := (one_pair hf h2 _).unique (y₁ := (a, b)) (y₂ := (c, d)) rfl h
  exact Prod.ext_iff.1 this

/-! ### Reduce -/

/-- `dev.ring.quotient.kill.adjoin-root/powers-of-x`. In `ℤ[X] / (X² - X - 1)` the integers with
`x³ = a + bx` and `x⁵ = c + dx` are `1, 2, 3, 5` and no others. Also `x² = 1 + x`, `x⁴ = 2 + 3x`, the rule
`(a + bx)x = b + (a + b)x`, and that all powers have Fibonacci numbers as coefficients. -/
theorem powers_of_x :
    let f : ℤ[X] := X ^ 2 - X - 1
    let x := root f
    (∀ a b c d : ℤ, (x ^ 3 = of f a + of f b * x ∧ x ^ 5 = of f c + of f d * x) ↔
      a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 5) ∧
    x ^ 2 = 1 + x ∧ x ^ 4 = 2 + 3 * x ∧
    (∀ a b : ℤ, (of f a + of f b * x) * x = of f b + of f (a + b) * x) ∧
    ∀ n : ℕ, x ^ (n + 1) = of f (Nat.fib n) + of f (Nat.fib (n + 1)) * x := by
  intro f x
  have hd : f.natDegree = 2 := by unfold f; compute_degree!
  have hm : f.Monic := by unfold f; monicity!
  have sq : x ^ 2 = 1 + x := by
    have h := _root_.AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
    linear_combination h
  have step : ∀ a b : ℤ, (of f a + of f b * x) * x = of f b + of f (a + b) * x := fun a b => by
    rw [map_add]
    linear_combination of f b * sq
  refine ⟨fun a b c d => ?_, sq, by linear_combination (x ^ 2 + x + 2) * sq, step, fun n => ?_⟩
  · have e3 : x ^ 3 = of f 1 + of f 2 * x := by
      simp only [map_one, map_ofNat]
      linear_combination (x + 1) * sq
    have e5 : x ^ 5 = of f 3 + of f 5 * x := by
      simp only [map_ofNat]
      linear_combination (x ^ 3 + x ^ 2 + 2 * x + 3) * sq
    rw [e3, e5, pair_ext hm hd, pair_ext hm hd]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, step, Nat.fib_add_two, Nat.cast_add]

/-- `dev.ring.quotient.kill.adjoin-root/how-many-elements`. The four quotients have 9, 8, 5 and 16 elements.
Also the reason, over every commutative ring with `1 ≠ 0`: if the leading coefficient of `f` is `1`, each
coset contains exactly one polynomial of smaller degree than `f`, so over a finite ring with `m` elements
there are `m ^ n` cosets, where `n` is the degree of `f`. And `ℤ/4` is no field. -/
theorem how_many_elements :
    (Nat.card (_root_.AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) = 9 ∧
      Nat.card (_root_.AdjoinRoot (X ^ 3 + X + 1 : (ZMod 2)[X])) = 8 ∧
      Nat.card (_root_.AdjoinRoot (X + 2 : (ZMod 5)[X])) = 5 ∧
      Nat.card (_root_.AdjoinRoot (X ^ 2 + 1 : (ZMod 4)[X])) = 16) ∧
    (∀ (R : Type*) [CommRing R] [Nontrivial R] (f : R[X]), f.Monic →
      (∀ z : _root_.AdjoinRoot f, ∃! r : R[X], r.degree < f.degree ∧ mk f r = z) ∧
      (Finite R → Nat.card (_root_.AdjoinRoot f) = Nat.card R ^ f.natDegree)) ∧
    ¬ IsField (ZMod 4) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun R _ _ f hf => ⟨one_remainder hf, fun _ => card_quotient hf⟩, fun h => ?_⟩
  · have d : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [card_quotient (by monicity!), d, Nat.card_zmod]; rfl
  · have d : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    rw [card_quotient (by monicity!), d, Nat.card_zmod]; rfl
  · have d : (X + 2 : (ZMod 5)[X]).natDegree = 1 := by compute_degree!
    rw [card_quotient (by monicity!), d, Nat.card_zmod]; rfl
  · have d : (X ^ 2 + 1 : (ZMod 4)[X]).natDegree = 2 := by compute_degree!
    rw [card_quotient (by monicity!), d, Nat.card_zmod]; rfl
  · obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := 2) (by decide)
    revert b
    decide

/-! ### Can one divide? -/

/-- The quotient by an irreducible polynomial over a field is a field. -/
theorem isField_of_irreducible {F : Type*} [Field F] {f : F[X]} (h : Irreducible f) :
    IsField (_root_.AdjoinRoot f) :=
  have : Fact (Irreducible f) := ⟨h⟩
  Field.toIsField _

/-- Over a field, let `f` have degree two. If `f` has no root, it is irreducible and the quotient is a
field. If it has a root, it is a product of two polynomials of degree one, two elements other than `0`
have the product `0`, and the quotient is not a field. -/
theorem degree_two {F : Type*} [Field F] {f : F[X]} (h2 : f.natDegree = 2) :
    ((∀ a, f.eval a ≠ 0) → Irreducible f ∧ IsField (_root_.AdjoinRoot f)) ∧
    ((∃ a, f.eval a = 0) → (∃ g h : F[X], g.natDegree = 1 ∧ h.natDegree = 1 ∧ f = g * h) ∧
      (∃ u v : _root_.AdjoinRoot f, u ≠ 0 ∧ v ≠ 0 ∧ u * v = 0) ∧ ¬ IsField (_root_.AdjoinRoot f)) := by
  have f0 : f ≠ 0 := by rintro rfl; simp at h2
  constructor
  · intro no
    have irr : Irreducible f := by
      rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by omega)]
      refine Multiset.eq_zero_of_forall_notMem fun a ha => no a ?_
      exact (mem_roots f0).1 ha
    exact ⟨irr, isField_of_irreducible irr⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 ha
    have g0 : g ≠ 0 := by rintro rfl; exact f0 (by rw [hg, mul_zero])
    have dg : g.natDegree = 1 := by
      have := natDegree_mul (X_sub_C_ne_zero a) g0
      rw [← hg, h2, natDegree_X_sub_C] at this
      omega
    have ne : ∀ p : F[X], p.natDegree = 1 → mk f p ≠ 0 := fun p hp h => by
      have p0 : p ≠ 0 := by rintro rfl; simp at hp
      have := natDegree_le_of_dvd (_root_.AdjoinRoot.mk_eq_zero.1 h) p0
      omega
    have z : mk f (X - C a) * mk f g = 0 := by rw [← map_mul, ← hg, _root_.AdjoinRoot.mk_self]
    refine ⟨⟨_, g, natDegree_X_sub_C a, dg, hg⟩,
      ⟨_, _, ne _ (natDegree_X_sub_C a), ne g dg, z⟩, fun hF => ?_⟩
    let := hF.toField
    rcases mul_eq_zero.1 z with h | h
    · exact ne _ (natDegree_X_sub_C a) h
    · exact ne g dg h

/-- `dev.ring.quotient.kill.adjoin-root/is-it-a-field`. The first, fourth and sixth quotient are fields, the
second, third and fifth are not. Also the reasons: over every field, a polynomial of degree two without a
root is irreducible and gives a field, and one with a root is a product of two factors of degree one and
gives a quotient in which two elements other than `0` have the product `0`; the squares in `ℤ/3` are `0` and
`1`; the roots that the notes name; `2` has no rational square root; `X² + X + 1` is positive on `ℝ`. -/
theorem is_it_a_field :
    (IsField (_root_.AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) ∧
      ¬ IsField (_root_.AdjoinRoot (X ^ 2 + 1 : (ZMod 5)[X])) ∧
      ¬ IsField (_root_.AdjoinRoot (X ^ 2 + 1 : (ZMod 2)[X])) ∧
      IsField (_root_.AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ∧
      ¬ IsField (_root_.AdjoinRoot (X ^ 2 - 2 : (ZMod 7)[X])) ∧
      IsField (_root_.AdjoinRoot (X ^ 2 + X + 1 : ℝ[X]))) ∧
    (∀ (F : Type*) [Field F] (f : F[X]), f.natDegree = 2 →
      ((∀ a, f.eval a ≠ 0) → Irreducible f ∧ IsField (_root_.AdjoinRoot f)) ∧
      ((∃ a, f.eval a = 0) → (∃ g h : F[X], g.natDegree = 1 ∧ h.natDegree = 1 ∧ f = g * h) ∧
        (∃ u v : _root_.AdjoinRoot f, u ≠ 0 ∧ v ≠ 0 ∧ u * v = 0) ∧
        ¬ IsField (_root_.AdjoinRoot f))) ∧
    (∀ s : ZMod 3, (∃ a, a ^ 2 = s) ↔ s = 0 ∨ s = 1) ∧
    ((2 : ZMod 5) ^ 2 = -1 ∧ (1 : ZMod 2) ^ 2 = -1 ∧ (3 : ZMod 7) ^ 2 = 2) ∧
    (∀ q : ℚ, q ^ 2 ≠ 2) ∧
    (∀ t : ℝ, t ^ 2 + t + 1 = (t + 1 / 2) ^ 2 + 3 / 4 ∧ 0 < t ^ 2 + t + 1) := by
  have e3 : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 := by decide
  have e5 : (2 : ZMod 5) ^ 2 + 1 = 0 := by decide
  have e7 : (3 : ZMod 7) ^ 2 - 2 = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have rat : ∀ q : ℚ, q ^ 2 ≠ 2 := fun q hq => by
    refine irrational_sqrt_two ⟨|q|, ?_⟩
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : (|q| * |q| : ℚ) = 2 := by rw [abs_mul_abs_self, ← sq, hq]
    exact_mod_cast this.symm
  have pos : ∀ t : ℝ, t ^ 2 + t + 1 = (t + 1 / 2) ^ 2 + 3 / 4 ∧ 0 < t ^ 2 + t + 1 := fun t =>
    ⟨by ring, by nlinarith [sq_nonneg (t + 1 / 2)]⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun F _ f h => degree_two h, by decide, by decide, rat, pos⟩
  · refine ((degree_two (by compute_degree!)).1 fun a => ?_).2
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact e3 a
  · refine ((degree_two (by compute_degree!)).2 ⟨2, ?_⟩).2.2
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact e5
  · refine ((degree_two (by compute_degree!)).2 ⟨1, ?_⟩).2.2
    simp only [eval_add, eval_pow, eval_X, eval_one]
    decide
  · refine ((degree_two (by compute_degree!)).1 fun a => ?_).2
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
    exact sub_ne_zero.2 (rat a)
  · refine ((degree_two (by compute_degree!)).2 ⟨3, ?_⟩).2.2
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
    exact e7
  · refine ((degree_two (by compute_degree!)).1 fun a => ?_).2
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact (pos a).2.ne'

/-- `dev.ring.quotient.kill.adjoin-root/inverses-with-nine-elements`. In `(ℤ/3)[X] / (X² + 1)` the element
`a + bx` is inverse to `1 + x` and `c + dx` is inverse to `x` exactly for `a, b, c, d = 2, 1, 0, 2`. Also the
calculations of the explanation, and that `1 - x` is not the inverse of `1 + x`. -/
theorem inverses_with_nine_elements :
    let f : (ZMod 3)[X] := X ^ 2 + 1
    let x := root f
    (∀ a b c d : ZMod 3, ((1 + x) * (of f a + of f b * x) = 1 ∧ x * (of f c + of f d * x) = 1) ↔
      a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∧
    x ^ 2 = -1 ∧ (1 + x) * (1 - x) = 2 ∧ (2 * 2 : _root_.AdjoinRoot f) = 1 ∧
    2 * (1 - x) = 2 + x ∧ x * -x = 1 ∧ -x = 2 * x ∧ (1 + x) * (1 - x) ≠ 1 := by
  intro f x
  have hd : f.natDegree = 2 := by unfold f; compute_degree!
  have hm : f.Monic := by unfold f; monicity!
  have sq : x ^ 2 = -1 := by
    have h := _root_.AdjoinRoot.eval₂_root f
    simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
    linear_combination h
  have three : (3 : _root_.AdjoinRoot f) = 0 := by
    rw [← map_ofNat (of f) 3, show (OfNat.ofNat 3 : ZMod 3) = 0 from by decide, map_zero]
  have one : (1 : _root_.AdjoinRoot f) = of f 1 + of f 0 * x := by simp
  have l : (1 + x) * (1 - x) = 2 := by linear_combination -sq
  refine ⟨fun a b c d => ?_, sq, l, by linear_combination three, by linear_combination -x * three,
    by linear_combination -sq, by linear_combination -x * three, fun h => ?_⟩
  · have e1 : (1 + x) * (of f a + of f b * x) = of f (a - b) + of f (a + b) * x := by
      rw [map_add, map_sub]
      linear_combination of f b * sq
    have e2 : x * (of f c + of f d * x) = of f (-d) + of f c * x := by
      rw [map_neg]
      linear_combination of f d * sq
    rw [e1, e2, one, pair_ext hm hd, pair_ext hm hd]
    clear e1 e2
    revert a b c d
    decide
  · have h' : of f 2 + of f 0 * x = of f 1 + of f 0 * x := by
      rw [map_ofNat, map_one, map_zero, ← l, h]
    exact absurd ((pair_ext hm hd).1 h').1 (by decide)

/-! ### What has a root now? -/

/-- `dev.ring.quotient.kill.adjoin-root/roots-among-four`. Let `F` be `(ℤ/2)[X] / (X² + X + 1)`. It is a
field, and its elements are the four different ones `0, 1, x, x + 1`. The first, second and fifth polynomial
have a root in `F` other than `0` and `1`, the third and the fourth have none. Also `x² = x + 1`, `x³ = 1`,
`x⁴ = x`; `T² + 1 = (T + 1)²`, and only `1` is a root of it; and the values of the fourth polynomial at `x`
and `x + 1` are `x` and `1 + x`. -/
theorem roots_among_four :
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    let x := root f
    let other : (ZMod 2)[X] → Prop := fun p => ∃ z : _root_.AdjoinRoot f, z ≠ 0 ∧ z ≠ 1 ∧ aeval z p = 0
    (IsField (_root_.AdjoinRoot f) ∧ (∀ z : _root_.AdjoinRoot f, z = 0 ∨ z = 1 ∨ z = x ∨ z = x + 1) ∧
      [0, 1, x, x + 1].Nodup) ∧
    (other (X ^ 2 + X + 1) ∧ other (X ^ 3 + 1) ∧ ¬ other (X ^ 2 + 1) ∧ ¬ other (X ^ 3 + X + 1) ∧
      other (X ^ 4 + X)) ∧
    (x ^ 2 = x + 1 ∧ x ^ 3 = 1 ∧ x ^ 4 = x) ∧
    (aeval x (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 ∧ aeval x (X ^ 3 + 1 : (ZMod 2)[X]) = 0 ∧
      aeval x (X ^ 4 + X : (ZMod 2)[X]) = 0) ∧
    (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) ^ 2 ∧
    (∀ z : _root_.AdjoinRoot f, aeval z (X ^ 2 + 1 : (ZMod 2)[X]) = 0 ↔ z = 1) ∧
    aeval x (X ^ 3 + X + 1 : (ZMod 2)[X]) = x ∧
    aeval (x + 1) (X ^ 3 + X + 1 : (ZMod 2)[X]) = 1 + x := by
  intro f x other
  have hd : f.natDegree = 2 := by unfold f; compute_degree!
  have hm : f.Monic := by unfold f; monicity!
  have two : (2 : _root_.AdjoinRoot f) = 0 := by
    rw [← map_ofNat (of f) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from by decide, map_zero]
  have h0 : x ^ 2 + x + 1 = 0 := by
    have h := _root_.AdjoinRoot.eval₂_root f
    simpa only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h
  have fld : IsField (_root_.AdjoinRoot f) := by
    refine ((degree_two hd).1 fun a => ?_).2
    simp only [f, eval_add, eval_pow, eval_X, eval_one]
    revert a
    decide
  have all : ∀ z : _root_.AdjoinRoot f, z = 0 ∨ z = 1 ∨ z = x ∨ z = x + 1 := fun z => by
    obtain ⟨⟨a, b⟩, h, -⟩ := one_pair hm hd z
    have cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    change z = of f a + of f b * x at h
    rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero, zero_add] at h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (h.trans (add_comm _ _))))
  have ne : ∀ (a b c d : ZMod 2) {u v : _root_.AdjoinRoot f}, ¬ (a = c ∧ b = d) →
      u = of f a + of f b * x → v = of f c + of f d * x → u ≠ v := by
    rintro a b c d u v h rfl rfl e
    exact h ((pair_ext hm hd).1 e)
  have n01 : (0 : _root_.AdjoinRoot f) ≠ 1 := ne 0 0 1 0 (by decide) (by simp) (by simp)
  have n0x : 0 ≠ x := ne 0 0 0 1 (by decide) (by simp) (by simp)
  have n0y : 0 ≠ x + 1 := ne 0 0 1 1 (by decide) (by simp) (by simp [add_comm])
  have n1x : 1 ≠ x := ne 1 0 0 1 (by decide) (by simp) (by simp)
  have n1y : 1 ≠ x + 1 := ne 1 0 1 1 (by decide) (by simp) (by simp [add_comm])
  have nxy : x ≠ x + 1 := by simpa using n01.symm
  have x2 : x ^ 2 = x + 1 := by linear_combination h0 - (x + 1) * two
  have x3 : x ^ 3 = 1 := by linear_combination (x - 1) * h0
  have x4 : x ^ 4 = x := by linear_combination x * x3
  have a1 : aeval x (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by simpa using h0
  have a2 : aeval x (X ^ 3 + 1 : (ZMod 2)[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_one]
    linear_combination x3 + two
  have a5 : aeval x (X ^ 4 + X : (ZMod 2)[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X]
    linear_combination x4 + x * two
  have b1 : aeval x (X ^ 3 + X + 1 : (ZMod 2)[X]) = x := by
    simp only [map_add, map_pow, aeval_X, map_one]
    linear_combination x3 + two
  have b2 : aeval (x + 1) (X ^ 3 + X + 1 : (ZMod 2)[X]) = 1 + x := by
    simp only [map_add, map_pow, aeval_X, map_one]
    linear_combination x3 + 3 * h0 + (0 : _root_.AdjoinRoot f) * two
  have c : ∀ z : _root_.AdjoinRoot f, aeval z (X ^ 2 + 1 : (ZMod 2)[X]) = 0 ↔ z = 1 := fun z => by
    simp only [map_add, map_pow, aeval_X, map_one]
    constructor
    · intro h
      let := fld.toField
      have h' : (z - 1) ^ 2 = 0 := by linear_combination h - z * two
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h')
    · rintro rfl
      linear_combination two
  refine ⟨⟨fld, all, ?_⟩, ⟨⟨x, n0x.symm, n1x.symm, a1⟩, ⟨x, n0x.symm, n1x.symm, a2⟩, ?_, ?_,
    ⟨x, n0x.symm, n1x.symm, a5⟩⟩, ⟨x2, x3, x4⟩, ⟨a1, a2, a5⟩, ?_, c, b1, b2⟩
  · simp [n01, n0x, n0y, n1x, n1y, nxy]
  · rintro ⟨z, -, z1, h⟩
    exact z1 ((c z).1 h)
  · rintro ⟨z, z0, z1, h⟩
    rcases all z with rfl | rfl | rfl | rfl
    · exact z0 rfl
    · exact z1 rfl
    · exact n0x (h.symm.trans b1)
    · exact n0y ((h.symm.trans b2).trans (add_comm _ _))
  · have t : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from by decide, map_zero]
    linear_combination -X * t

/-! ### Can one tell them apart? -/

/-- Let `a` in a field that contains `F` be a root of an irreducible polynomial `f` over `F`. Then `p(a) = 0`
exactly when `p` is a multiple of `f`. -/
theorem zero_iff_multiple {F L : Type*} [Field F] [Field L] [Algebra F L] {f : F[X]}
    (hf : Irreducible f) {a : L} (ha : aeval a f = 0) (p : F[X]) : aeval a p = 0 ↔ f ∣ p := by
  constructor
  · intro h
    by_contra no
    obtain ⟨u, v, e⟩ := (hf.coprime_iff_not_dvd).2 no
    have := congrArg (aeval a) e
    simp [ha, h] at this
  · rintro ⟨q, rfl⟩
    rw [map_mul, ha, zero_mul]

/-- `dev.ring.quotient.kill.adjoin-root/exchange-the-roots`. If a polynomial with rational coefficients
vanishes at `1 + √2`, it vanishes at `1 - √2`. Also the first reason: both numbers are roots of `X² - 2X - 1`,
which has no rational root and is irreducible over `ℚ`, and `p(1 + √2) = 0` exactly when `p` is a multiple of
it. And the second: for rational `a, b` the number `a + b√2` determines `a` and `b`, so one can send it to
`a - b√2`, and this rule respects sums and products and fixes the rational numbers (`b = 0`). -/
theorem exchange_the_roots :
    (∀ p : ℚ[X], aeval (1 + √2) p = 0 → aeval (1 - √2) p = 0) ∧
    (aeval (1 + √2) (X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 ∧ aeval (1 - √2) (X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 ∧
      (∀ q : ℚ, (X ^ 2 - 2 * X - 1 : ℚ[X]).eval q ≠ 0) ∧ Irreducible (X ^ 2 - 2 * X - 1 : ℚ[X]) ∧
      ∀ p : ℚ[X], aeval (1 + √2) p = 0 ↔ (X ^ 2 - 2 * X - 1 : ℚ[X]) ∣ p) ∧
    ((∀ a b c d : ℚ, (a + b * √2 : ℝ) = c + d * √2 → a = c ∧ b = d) ∧
      ∃ s : ℝ → ℝ, (∀ a b : ℚ, s (a + b * √2) = a - b * √2) ∧ (∀ a : ℚ, s a = a) ∧
        ∀ a b c d : ℚ,
          s ((a + b * √2) + (c + d * √2)) = s (a + b * √2) + s (c + d * √2) ∧
          s ((a + b * √2) * (c + d * √2)) = s (a + b * √2) * s (c + d * √2)) := by
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have irr := irrational_sqrt_two
  have z1 : aeval (1 + √2) (X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination r2
  have z2 : aeval (1 - √2) (X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination r2
  have no : ∀ q : ℚ, (X ^ 2 - 2 * X - 1 : ℚ[X]).eval q ≠ 0 := fun q h => by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h
    refine irr ⟨|q - 1|, ?_⟩
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : (|q - 1| * |q - 1| : ℚ) = 2 := by rw [abs_mul_abs_self]; linear_combination h
    exact_mod_cast this.symm
  have ir : Irreducible (X ^ 2 - 2 * X - 1 : ℚ[X]) := ((degree_two (by compute_degree!)).1 no).1
  have un : ∀ a b c d : ℚ, (a + b * √2 : ℝ) = c + d * √2 → a = c ∧ b = d := fun a b c d h => by
    have hb : b = d := by
      by_contra ne
      have ne' : (b - d : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 ne
      refine irr ⟨(c - a) / (b - d), ?_⟩
      push_cast
      rw [div_eq_iff ne']
      linear_combination -h
    subst hb
    exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩
  refine ⟨fun p h => (zero_iff_multiple ir z2 p).2 ((zero_iff_multiple ir z1 p).1 h),
    ⟨z1, z2, no, ir, zero_iff_multiple ir z1⟩, un, ?_⟩
  classical
  let s : ℝ → ℝ := fun t =>
    if h : ∃ p : ℚ × ℚ, t = p.1 + p.2 * √2 then h.choose.1 - h.choose.2 * √2 else t
  have hs : ∀ a b : ℚ, s (a + b * √2) = a - b * √2 := fun a b => by
    have h : ∃ p : ℚ × ℚ, (a + b * √2 : ℝ) = p.1 + p.2 * √2 := ⟨(a, b), rfl⟩
    obtain ⟨h1, h2⟩ := un _ _ _ _ h.choose_spec
    simp only [s, dite_eq_left h, ← h1, ← h2]
  refine ⟨s, hs, fun a => by simpa using hs a 0, fun a b c d => ⟨?_, ?_⟩⟩
  · rw [show (a + b * √2 + (c + d * √2) : ℝ) = ((a + c : ℚ) : ℝ) + ((b + d : ℚ) : ℝ) * √2 by
      push_cast; ring, hs, hs, hs]
    push_cast
    ring
  · rw [show ((a + b * √2) * (c + d * √2) : ℝ) =
      ((a * c + 2 * b * d : ℚ) : ℝ) + ((a * d + b * c : ℚ) : ℝ) * √2 by
        push_cast; linear_combination (b * d : ℝ) * r2, hs, hs, hs]
    push_cast
    linear_combination -(b * d : ℝ) * r2

/-- `X³ - 2` is irreducible over `ℚ`. -/
theorem cube_irreducible : Irreducible (X ^ 3 - 2 : ℚ[X]) := by
  have key : ∀ q : ℚ, q ^ 3 ≠ 2 := fun q h => by
    have hi : Irrational (q : ℝ) := by
      refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast h) ?_ (by decide)
      rintro ⟨n, hn⟩
      have hn' : q = n := by exact_mod_cast hn
      rw [hn'] at h
      have h' : n ^ 3 = 2 := by exact_mod_cast h
      have l : 1 < n := by by_contra c; nlinarith [sq_nonneg n, sq_nonneg (n + 1)]
      nlinarith [sq_nonneg n]
    exact hi ⟨q, rfl⟩
  have d : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) d.le]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => key q ?_
  have := isRoot_of_mem_roots hq
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_ofNat] at this
  exact sub_eq_zero.1 this

open IntermediateField in
/-- `dev.ring.quotient.kill.adjoin-root/real-and-not-real`. Let `a` be the real cube root of `2` and `b`
another complex cube root of `2`. All five statements are true of `a`. Of `b` the first, third and fourth are
true, and the second and fifth are false. Also the reasons: `X³ - 2` is irreducible over `ℚ`; there is an
isomorphism from `ℚ(a)` to `ℚ(b)` that fixes `ℚ` and sends `a` to `b`; the same rational polynomials vanish at
`a` and at `b`; and if `b` were a rational number, `a` would be the same one. There is exactly one real cube
root of `2`, and there are exactly two other complex ones. -/
theorem real_and_not_real :
    (∀ (a : ℝ) (b : ℂ), a ^ 3 = 2 → b ^ 3 = 2 → b ≠ a →
      ((a : ℂ) ^ 4 = 2 * a ∧ (∃ r : ℝ, (r : ℂ) = a) ∧ (1 + a : ℂ) * (1 - a + a ^ 2) = 3 ∧
        (¬ ∃ q : ℚ, (q : ℂ) = a) ∧ ‖(a : ℂ) - 1‖ < 1) ∧
      (b ^ 4 = 2 * b ∧ (¬ ∃ r : ℝ, (r : ℂ) = b) ∧ (1 + b) * (1 - b + b ^ 2) = 3 ∧
        (¬ ∃ q : ℚ, (q : ℂ) = b) ∧ ¬ ‖b - 1‖ < 1) ∧
      (∃ e : ℚ⟮(a : ℂ)⟯ ≃ₐ[ℚ] ℚ⟮b⟯, e (AdjoinSimple.gen ℚ (a : ℂ)) = AdjoinSimple.gen ℚ b) ∧
      (∀ p : ℚ[X], aeval (a : ℂ) p = 0 ↔ aeval b p = 0) ∧
      ∀ q : ℚ, (q : ℂ) = b → (q : ℂ) = a) ∧
    Irreducible (X ^ 3 - 2 : ℚ[X]) ∧
    (∃! a : ℝ, a ^ 3 = 2) ∧
    ∀ a : ℝ, a ^ 3 = 2 → ∃ b c : ℂ, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ ∀ z : ℂ, z ^ 3 = 2 ↔ z = a ∨ z = b ∨ z = c := by
  have root : ∀ z : ℂ, z ^ 3 = 2 → aeval z (X ^ 3 - 2 : ℚ[X]) = 0 := fun z h => by
    simp only [map_sub, map_pow, aeval_X, map_ofNat, h, sub_self]
  have notrat : ∀ z : ℂ, z ^ 3 = 2 → ¬ ∃ q : ℚ, (q : ℂ) = z := by
    rintro z h ⟨q, rfl⟩
    have h1 := (zero_iff_multiple cube_irreducible (root _ h) (X - C q)).1 (by simp)
    have h2 := natDegree_le_of_dvd h1 (X_sub_C_ne_zero q)
    rw [natDegree_X_sub_C, show (X ^ 3 - 2 : ℚ[X]).natDegree = 3 by compute_degree!] at h2
    omega
  have range : ∀ a : ℝ, a ^ 3 = 2 → 1 < a ∧ a < 2 := fun a h => by
    have l : 1 < a := by by_contra c; nlinarith [sq_nonneg a, sq_nonneg (a + 1)]
    exact ⟨l, by by_contra c; nlinarith [sq_nonneg a, sq_nonneg (a - 2)]⟩
  have uniq : ∀ a b : ℝ, a ^ 3 = 2 → b ^ 3 = 2 → a = b := fun a b ha hb =>
    (Odd.strictMono_pow (by decide : Odd 3)).injective (ha.trans hb.symm)
  refine ⟨fun a b ha hb ne => ?_, cube_irreducible, ?_, fun a ha => ?_⟩
  · have hac : (a : ℂ) ^ 3 = 2 := by exact_mod_cast ha
    obtain ⟨a1, a2⟩ := range a ha
    have same : ∀ p : ℚ[X], aeval (a : ℂ) p = 0 ↔ aeval b p = 0 := fun p =>
      (zero_iff_multiple cube_irreducible (root _ hac) p).trans
        (zero_iff_multiple cube_irreducible (root _ hb) p).symm
    have notreal : ¬ ∃ r : ℝ, (r : ℂ) = b := by
      rintro ⟨r, rfl⟩
      exact ne (by rw [uniq r a (by exact_mod_cast hb) ha])
    refine ⟨⟨by linear_combination (a : ℂ) * hac, ⟨a, rfl⟩, by linear_combination hac, notrat _ hac, ?_⟩,
      ⟨by linear_combination b * hb, notreal, by linear_combination hb, notrat _ hb, ?_⟩, ?_, same, ?_⟩
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · have q : b ^ 2 + a * b + a ^ 2 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 ne)
        linear_combination hb - hac
      have im0 : b.im ≠ 0 := fun h => notreal ⟨b.re, Complex.ext rfl h.symm⟩
      have qr := congrArg Complex.re q
      have qi := congrArg Complex.im q
      simp [pow_two] at qr qi
      have u : 2 * b.re + a = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left im0
        linear_combination qi
      rw [not_lt, ← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith
    · have mon : (X ^ 3 - 2 : ℚ[X]).Monic := by monicity!
      have ma := minpoly.eq_of_irreducible_of_monic cube_irreducible (root _ hac) mon
      have mb := minpoly.eq_of_irreducible_of_monic cube_irreducible (root _ hb) mon
      have ia : IsIntegral ℚ (a : ℂ) := ⟨_, mon, root _ hac⟩
      have ib : IsIntegral ℚ b := ⟨_, mon, root _ hb⟩
      let e := (adjoinRootEquivAdjoin ℚ ia).symm.trans
        ((_root_.AdjoinRoot.algEquivOfEq ℚ _ _ (ma.symm.trans mb)).trans (adjoinRootEquivAdjoin ℚ ib))
      refine ⟨e, ?_⟩
      simp only [e, AlgEquiv.trans_apply, adjoinRootEquivAdjoin_symm_apply_gen,
        _root_.AdjoinRoot.algEquivOfEq_root, adjoinRootEquivAdjoin_apply_root]
    · intro q h
      have := (same (X - C q)).2 (by simp [h])
      simp only [map_sub, aeval_X, aeval_C, eq_ratCast] at this
      exact (sub_eq_zero.1 this).symm
  · refine ⟨(2 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow (by norm_num) (by decide),
      fun b hb => uniq _ _ hb (Real.rpow_inv_natCast_pow (by norm_num) (by decide))⟩
  · have hac : (a : ℂ) ^ 3 = 2 := by exact_mod_cast ha
    have a0 : (a : ℂ) ≠ 0 := by rintro h; simp [h] at hac
    have s3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have s0 : ((√3 : ℝ) : ℂ) ≠ 0 := by rintro h; simp [h] at s3
    have i2 := Complex.I_sq
    have w2 : (((√3 : ℝ) : ℂ) * Complex.I) ^ 2 = -3 := by rw [mul_pow, s3, i2]; ring
    have w0 : ((√3 : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero s0 Complex.I_ne_zero
    generalize ((√3 : ℝ) : ℂ) * Complex.I = w at w2 w0
    have n3 : ∀ u : ℂ, u ^ 2 = -3 → a * ((-1 + u) / 2) ≠ (a : ℂ) := fun u hu h => by
      have h1 : u = 3 := by
        have := mul_left_cancel₀ a0 (h.trans (mul_one _).symm)
        linear_combination 2 * this
      rw [h1] at hu
      norm_num at hu
    refine ⟨a * ((-1 + w) / 2), a * ((-1 + -w) / 2), n3 w w2, n3 (-w) (by rw [neg_sq, w2]), ?_, ?_⟩
    · intro h
      have := mul_left_cancel₀ a0 h
      exact w0 (by linear_combination this)
    · intro z
      have fac : z ^ 3 - 2 = (z - a) * ((z - a * ((-1 + w) / 2)) * (z - a * ((-1 + -w) / 2))) := by
        linear_combination hac + (z - a) * a ^ 2 / 4 * w2
      rw [← sub_eq_zero, fac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

end Arche.Drills.Items.AdjoinRoot
