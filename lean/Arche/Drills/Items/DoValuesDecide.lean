import Arche.Developments.DoValuesDecide.Claim4
import Arche.Developments.DoValuesDecide.Claim6
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.free.values.do-values-decide.yaml`.

`R[X]` is the polynomial ring over the commutative ring `R`, `p.eval a` is the value of `p` at `a`, and `ZMod n`
is the ring of remainders on division by `n`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.DoValuesDecide

open Polynomial
open Arche.Lessons.First.W6Polynomials
open Arche.Developments.DoValuesDecide (Claim4.three Claim6.dvd)

/-! ### Count the zeros -/

/-- `dev.ring.free.values.do-values-decide/how-many-roots`. The sets of roots, which have `4, 2, 3, 2` elements.
For every prime `p` a polynomial of degree `2` over `ℤ/p` has at most two roots. -/
theorem how_many_roots :
    ({a : ZMod 12 | (X ^ 2 - 1 : (ZMod 12)[X]).eval a = 0}.ncard = 4 ∧
      {a : ZMod 7 | (X ^ 2 - 1 : (ZMod 7)[X]).eval a = 0}.ncard = 2 ∧
      {a : ZMod 9 | (X ^ 2 : (ZMod 9)[X]).eval a = 0}.ncard = 3 ∧
      {a : ZMod 5 | (X ^ 2 + 1 : (ZMod 5)[X]).eval a = 0}.ncard = 2) ∧
    ({a : ZMod 12 | (X ^ 2 - 1 : (ZMod 12)[X]).eval a = 0} = ({1, 5, 7, 11} : Finset (ZMod 12)) ∧
      {a : ZMod 7 | (X ^ 2 - 1 : (ZMod 7)[X]).eval a = 0} = ({1, 6} : Finset (ZMod 7)) ∧
      {a : ZMod 9 | (X ^ 2 : (ZMod 9)[X]).eval a = 0} = ({0, 3, 6} : Finset (ZMod 9)) ∧
      {a : ZMod 5 | (X ^ 2 + 1 : (ZMod 5)[X]).eval a = 0} = ({2, 3} : Finset (ZMod 5))) ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]), f.degree = 2 →
      {a | f.eval a = 0}.Finite ∧ {a | f.eval a = 0}.ncard ≤ 2 := by
  have h12 : {a : ZMod 12 | (X ^ 2 - 1 : (ZMod 12)[X]).eval a = 0} = ({1, 5, 7, 11} : Finset (ZMod 12)) := by
    ext a
    simp only [Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_one, Finset.mem_coe]
    revert a; decide
  have h7 : {a : ZMod 7 | (X ^ 2 - 1 : (ZMod 7)[X]).eval a = 0} = ({1, 6} : Finset (ZMod 7)) := by
    ext a
    simp only [Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_one, Finset.mem_coe]
    revert a; decide
  have h9 : {a : ZMod 9 | (X ^ 2 : (ZMod 9)[X]).eval a = 0} = ({0, 3, 6} : Finset (ZMod 9)) := by
    ext a
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, Finset.mem_coe]
    revert a; decide
  have h5 : {a : ZMod 5 | (X ^ 2 + 1 : (ZMod 5)[X]).eval a = 0} = ({2, 3} : Finset (ZMod 5)) := by
    ext a
    simp only [Set.mem_ofPred_eq, eval_add, eval_pow, eval_X, eval_one, Finset.mem_coe]
    revert a; decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨h12, h7, h9, h5⟩, fun p _ f hf => ?_⟩
  · rw [h12, Set.ncard_coe_finset]; decide
  · rw [h7, Set.ncard_coe_finset]; decide
  · rw [h9, Set.ncard_coe_finset]; decide
  · rw [h5, Set.ncard_coe_finset]; decide
  · have h0 : f ≠ 0 := by rintro rfl; simp at hf
    have := Roots.roots_card h0
    rwa [natDegree_eq_of_degree_eq_some hf] at this

/-- `dev.ring.free.values.do-values-decide/two-roots-at-most`. In `ℤ/6` the first two lines hold, the third does
not follow, as `b = 2` shows, and the fourth follows from the third. The roots are `0, 2, 3, 5`, so the claim is
false. -/
theorem two_roots_at_most :
    let f : (ZMod 6)[X] := X ^ 2 + X
    -- the first two lines
    (f.eval 0 = 0 ∧ f = X * (X + 1)) ∧
    (∀ b : ZMod 6, b ≠ 0 → f.eval b = 0 → b * (b + 1) = 0) ∧
    -- the third line
    (¬ ∀ b : ZMod 6, b ≠ 0 → b * (b + 1) = 0 → b + 1 = 0) ∧
    -- the fourth line follows from the third
    ((∀ b : ZMod 6, b + 1 = 0 → b = 5) ∧
      ((∀ b : ZMod 6, b ≠ 0 → f.eval b = 0 → b + 1 = 0) → ∀ b : ZMod 6, f.eval b = 0 ↔ b = 0 ∨ b = 5)) ∧
    -- the example and the roots
    ((2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) + 1 = 3 ∧ (3 : ZMod 6) ≠ 0 ∧ f.eval 2 = 0) ∧
    {b : ZMod 6 | f.eval b = 0} = ({0, 2, 3, 5} : Finset (ZMod 6)) ∧
    {b : ZMod 6 | f.eval b = 0}.ncard = 4 := by
  intro f
  have v : ∀ b, f.eval b = b ^ 2 + b := fun b => by simp [f]
  have r : {b : ZMod 6 | f.eval b = 0} = ({0, 2, 3, 5} : Finset (ZMod 6)) := by
    ext a
    simp only [Set.mem_ofPred_eq, v, Finset.mem_coe]
    revert a; decide
  refine ⟨⟨by rw [v]; decide, by ring⟩, ?_, by decide, ⟨by decide, ?_⟩, ⟨by decide, by decide, by decide,
    by decide, by rw [v]; decide⟩, r, by rw [r, Set.ncard_coe_finset]; decide⟩
  · simp only [v]; decide
  · simp only [v]; decide

/-! ### Choose the values -/

section Quadratic

variable {R : Type*} [CommRing R]

/-- The polynomial `c₀ + c₁X + c₂X²`. -/
noncomputable def quad (c : R × R × R) : R[X] := C c.1 + C c.2.1 * X + C c.2.2 * X ^ 2

theorem quad_eval (c : R × R × R) (a : R) : (quad c).eval a = c.1 + c.2.1 * a + c.2.2 * a ^ 2 := by
  simp [quad]

theorem quad_injective : Function.Injective (quad : R × R × R → R[X]) := by
  intro c d h
  have h0 := congrArg (fun p : R[X] => p.coeff 0) h
  have h1 := congrArg (fun p : R[X] => p.coeff 1) h
  have h2 := congrArg (fun p : R[X] => p.coeff 2) h
  simp [quad, coeff_X, coeff_C] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- The polynomials `c₀ + c₁X + c₂X²` are those that are `0` or of degree less than `3`. -/
theorem quad_iff (p : R[X]) : p.degree < 3 ↔ ∃ c, p = quad c := by
  constructor
  · intro h
    have hn : p.natDegree < 3 := by
      rcases eq_or_ne p 0 with rfl | h0
      · simp
      · exact (natDegree_lt_iff_degree_lt h0).2 h
    refine ⟨(p.coeff 0, p.coeff 1, p.coeff 2), ?_⟩
    have := p.as_sum_range_C_mul_X_pow' hn
    simpa [Finset.sum_range_succ, quad] using this
  · rintro ⟨c, rfl⟩
    have : quad c = C c.2.2 * X ^ 2 + C c.2.1 * X + C c.1 := by rw [quad]; ring
    rw [this]
    exact degree_quadratic_lt

/-- To count the polynomials `c₀ + c₁X + c₂X²` with a property, count the rows of coefficients. -/
theorem count [Fintype R] [DecidableEq R] (P : R[X] → Prop) (Q : R × R × R → Prop) [DecidablePred Q]
    (h : ∀ c, P (quad c) ↔ Q c) :
    {p : R[X] | (∃ c, p = quad c) ∧ P p}.ncard = (Finset.univ.filter Q).card := by
  have e : {p : R[X] | (∃ c, p = quad c) ∧ P p} = quad '' (Finset.univ.filter Q : Finset (R × R × R)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, rfl⟩, hp⟩
      exact ⟨c, (h c).1 hp, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, (h c).2 hc⟩
  rw [e, Set.ncard_image_of_injective _ quad_injective, Set.ncard_coe_finset]

end Quadratic

/-- `dev.ring.free.values.do-values-decide/find-the-coefficients`. Over `ℤ/5` the polynomial `c₀ + c₁X + c₂X²` has
the values `2, 0, 1` at `0, 1, 2` exactly if `c₀, c₁, c₂` are `2, 4, 4`. The equations of the explanation are
given too. -/
theorem find_the_coefficients :
    (∀ c₀ c₁ c₂ : ZMod 5, (quad (c₀, c₁, c₂)).eval 0 = 2 ∧ (quad (c₀, c₁, c₂)).eval 1 = 0 ∧
        (quad (c₀, c₁, c₂)).eval 2 = 1 ↔ c₀.val = 2 ∧ c₁.val = 4 ∧ c₂.val = 4) ∧
    (∀ c₀ c₁ c₂ : ZMod 5, (quad (c₀, c₁, c₂)).eval 0 = 2 ∧ (quad (c₀, c₁, c₂)).eval 1 = 0 ∧
        (quad (c₀, c₁, c₂)).eval 2 = 1 →
      c₁ + c₂ = 3 ∧ 2 * c₁ + 4 * c₂ = 4 ∧ 2 * c₁ + 2 * c₂ = 1 ∧ 2 * c₂ = 3) ∧
    (-2 : ZMod 5) = 3 ∧ (-1 : ZMod 5) = 4 ∧ (2 : ZMod 5) * 4 = 3 := by
  simp only [quad_eval]
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide⟩

/-- `dev.ring.free.values.do-values-decide/how-many-are-left`. The numbers `343, 49, 7, 1`. For any given value at `1`
there are `49`, and for any given values at both `1` and `2` there are `7`. In every field three values at three different places belong to exactly one of
these polynomials; for a prime `n` this applies to `ℤ/n`. -/
theorem how_many_are_left :
    ({p : (ZMod 7)[X] | ∃ c, p = quad c}.ncard = 343 ∧
      {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = 3}.ncard = 49 ∧
      {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = 3 ∧ p.eval 2 = 5}.ncard = 7 ∧
      {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = 3 ∧ p.eval 2 = 5 ∧ p.eval 4 = 0}.ncard = 1) ∧
    (∀ u v : ZMod 7, {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = u}.ncard = 49 ∧
      {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = u ∧ p.eval 2 = v}.ncard = 7) ∧
    ∀ (F : Type*) [Field F] (a b c : F), a ≠ b → a ≠ c → b ≠ c → ∀ u v t : F,
      ∃! p : F[X], (∃ c, p = quad c) ∧ p.eval a = u ∧ p.eval b = v ∧ p.eval c = t := by
  have one : ∀ u : ZMod 7, {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = u}.ncard = 49 := fun u => by
    rw [count _ (fun c => c.1 + c.2.1 * 1 + c.2.2 * 1 ^ 2 = u) fun c => by rw [quad_eval]]
    revert u; decide +kernel
  have two : ∀ u v : ZMod 7,
      {p : (ZMod 7)[X] | (∃ c, p = quad c) ∧ p.eval 1 = u ∧ p.eval 2 = v}.ncard = 7 := fun u v => by
    rw [count _ (fun c => c.1 + c.2.1 * 1 + c.2.2 * 1 ^ 2 = u ∧ c.1 + c.2.1 * 2 + c.2.2 * 2 ^ 2 = v)
      fun c => by rw [quad_eval, quad_eval]]
    revert u v; decide +kernel
  refine ⟨⟨?_, one 3, two 3 5, ?_⟩, fun u v => ⟨one u, two u v⟩, fun F _ a b c hab hac hbc u v t => ?_⟩
  · have := count (R := ZMod 7) (fun _ => True) (fun _ => True) fun _ => Iff.rfl
    simp only [and_true] at this
    rw [this]
    decide +kernel
  · rw [count _ (fun c => c.1 + c.2.1 * 1 + c.2.2 * 1 ^ 2 = 3 ∧ c.1 + c.2.1 * 2 + c.2.2 * 2 ^ 2 = 5 ∧
      c.1 + c.2.1 * 4 + c.2.2 * 4 ^ 2 = 0) fun c => by rw [quad_eval, quad_eval, quad_eval]]
    decide +kernel
  · simpa only [quad_iff] using Claim4.three hab hac hbc u v t

/-! ### The same values everywhere -/

/-- `dev.ring.free.values.do-values-decide/lower-the-degree`. Over `ℤ/3` the polynomial `c₀ + c₁X + c₂X²` has the
same values as `X⁵ + X⁴ + 2` exactly if `c₀, c₁, c₂` are `2, 1, 1`. The rules for the powers and the test at `2`
are given too. -/
theorem lower_the_degree :
    (∀ c₀ c₁ c₂ : ZMod 3, (∀ a, (quad (c₀, c₁, c₂)).eval a = (X ^ 5 + X ^ 4 + 2 : (ZMod 3)[X]).eval a) ↔
      c₀.val = 2 ∧ c₁.val = 1 ∧ c₂.val = 1) ∧
    (∀ a : ZMod 3, a ^ 3 = a ∧ a ^ 4 = a ^ 2 ∧ a ^ 5 = a ^ 3) ∧
    ((X ^ 5 + X ^ 4 + 2 : (ZMod 3)[X]).eval 2 = 50 ∧ (50 : ZMod 3) = 2) ∧
    (X ^ 2 + X + 2 : (ZMod 3)[X]).eval 2 = 8 ∧ (8 : ZMod 3) = 2 := by
  simp only [quad_eval, eval_add, eval_pow, eval_X, eval_ofNat]
  refine ⟨by decide +kernel, by decide, by decide, by decide⟩

/-- `dev.ring.free.values.do-values-decide/which-vanish`. Over `ℤ/5` the polynomials `X⁶ - X²` and `X⁹ - X` have
the value `0` everywhere, `X⁴ - 1` and `X⁴ - X²` do not. Vanishing everywhere means to be a multiple of `X⁵ - X`.
The factorisations, the values at `0` and at `2`, and the degree of the last polynomial are given too. -/
theorem which_vanish :
    let Zero : (ZMod 5)[X] → Prop := fun f => ∀ a, f.eval a = 0
    (¬ Zero (X ^ 4 - 1) ∧ Zero (X ^ 6 - X ^ 2) ∧ Zero (X ^ 9 - X) ∧ ¬ Zero (X ^ 4 - X ^ 2)) ∧
    (∀ f, Zero f ↔ X ^ 5 - X ∣ f) ∧
    ((X ^ 6 - X ^ 2 : (ZMod 5)[X]) = X * (X ^ 5 - X) ∧
      (X ^ 9 - X : (ZMod 5)[X]) = (X ^ 4 + 1) * (X ^ 5 - X)) ∧
    (X ^ 4 - 1 : (ZMod 5)[X]).eval 0 = -1 ∧
    ((X ^ 4 - X ^ 2 : (ZMod 5)[X]).degree = 4 ∧ (X ^ 4 - X ^ 2 : (ZMod 5)[X]).eval 2 = 12 ∧
      (12 : ZMod 5) = 2) ∧
    ∀ f : (ZMod 5)[X], f.degree = 4 → {a | f.eval a = 0}.ncard ≤ 4 := by
  intro Zero
  have v0 : (X ^ 4 - 1 : (ZMod 5)[X]).eval 0 = -1 := by simp
  have v2 : (X ^ 4 - X ^ 2 : (ZMod 5)[X]).eval 2 = 12 := by
    simp only [eval_sub, eval_pow, eval_X]; decide
  have n0 : (-1 : ZMod 5) ≠ 0 := by decide
  have n2 : (12 : ZMod 5) ≠ 0 := by decide
  have h12 : (12 : ZMod 5) = 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : ∀ f, Zero f ↔ X ^ 5 - X ∣ f := fun f => by
    have := Values.vanish_iff f
    rwa [ZMod.card] at this
  have e6 : (X ^ 6 - X ^ 2 : (ZMod 5)[X]) = X * (X ^ 5 - X) := by ring
  have e9 : (X ^ 9 - X : (ZMod 5)[X]) = (X ^ 4 + 1) * (X ^ 5 - X) := by ring
  refine ⟨⟨fun h => ?_, (hz _).2 ⟨X, by rw [e6, mul_comm]⟩, (hz _).2 ⟨X ^ 4 + 1, by rw [e9, mul_comm]⟩,
    fun h => ?_⟩, hz, ⟨e6, e9⟩, v0, ⟨?_, v2, h12⟩, fun f hf => ?_⟩
  · exact n0 (v0.symm.trans (h 0))
  · exact n2 (v2.symm.trans (h 2))
  · rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · rfl
    · rw [degree_X_pow, degree_X_pow]; decide
  · have h0 : f ≠ 0 := by rintro rfl; simp at hf
    have := (Roots.roots_card h0).2
    rwa [natDegree_eq_of_degree_eq_some hf] at this

/-! ### Is there a polynomial? -/

/-- `dev.ring.free.values.do-values-decide/two-values-modulo-six`. Over `ℤ/6` the first and the third pair of values
belong to a polynomial, `X` and `2X`, and the other two pairs do not. In every commutative ring there is a
polynomial with `p(a) = u` and `p(b) = v` exactly if `v - u` is a multiple of `b - a`, and then there is one
of the form `u + k(X - a)`. -/
theorem two_values_modulo_six :
    ((∃ p : (ZMod 6)[X], p.eval 0 = 0 ∧ p.eval 3 = 3) ∧ (¬ ∃ p : (ZMod 6)[X], p.eval 0 = 0 ∧ p.eval 3 = 1) ∧
      (∃ p : (ZMod 6)[X], p.eval 0 = 0 ∧ p.eval 2 = 4) ∧ ¬ ∃ p : (ZMod 6)[X], p.eval 1 = 0 ∧ p.eval 3 = 1) ∧
    ((X : (ZMod 6)[X]).eval 0 = 0 ∧ (X : (ZMod 6)[X]).eval 3 = 3 ∧
      (2 * X : (ZMod 6)[X]).eval 0 = 0 ∧ (2 * X : (ZMod 6)[X]).eval 2 = 4) ∧
    (∀ p : (ZMod 6)[X], p.eval 0 = 0 → p.eval 3 = 0 ∨ p.eval 3 = 3) ∧
    (∀ p : (ZMod 6)[X], 2 ∣ p.eval 3 - p.eval 1) ∧
    ∀ (R : Type*) [CommRing R] (a b u v : R),
      ((∃ p : R[X], p.eval a = u ∧ p.eval b = v) ↔ b - a ∣ v - u) ∧
      (b - a ∣ v - u → ∃ k : R, (C u + C k * (X - C a)).eval a = u ∧ (C u + C k * (X - C a)).eval b = v) := by
  have line : ∀ (R : Type _) [CommRing R] (a b u v : R), b - a ∣ v - u →
      ∃ k : R, (C u + C k * (X - C a)).eval a = u ∧ (C u + C k * (X - C a)).eval b = v := by
    rintro R _ a b u v ⟨k, hk⟩
    refine ⟨k, by simp, ?_⟩
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    linear_combination -hk
  have three : ∀ p : (ZMod 6)[X], p.eval 0 = 0 → p.eval 3 = 0 ∨ p.eval 3 = 3 := fun p h => by
    obtain ⟨k, hk⟩ := Claim6.dvd p 0 3
    rw [h] at hk
    generalize p.eval 3 = y at hk ⊢
    revert y k; decide
  have diff : ∀ p : (ZMod 6)[X], 2 ∣ p.eval 3 - p.eval 1 := fun p => by
    have := Claim6.dvd p 1 3
    rwa [show (3 : ZMod 6) - 1 = 2 by decide] at this
  have x4 : (2 * X : (ZMod 6)[X]).eval 2 = 4 := by
    simp only [eval_mul, eval_X, eval_ofNat]; decide
  refine ⟨⟨⟨X, eval_X, eval_X⟩, ?_, ⟨2 * X, by simp, x4⟩, ?_⟩, ⟨eval_X, eval_X, by simp, x4⟩, three, diff,
    fun R _ a b u v => ⟨⟨?_, fun h => let ⟨_, hk⟩ := line R a b u v h; ⟨_, hk⟩⟩, line R a b u v⟩⟩
  · rintro ⟨p, h0, h3⟩
    have := three p h0
    rw [h3] at this
    revert this; decide
  · rintro ⟨p, h1, h3⟩
    obtain ⟨k, hk⟩ := diff p
    rw [h3, h1] at hk
    revert k; decide
  · rintro ⟨p, rfl, rfl⟩
    exact Claim6.dvd p a b

end Arche.Drills.Items.DoValuesDecide
