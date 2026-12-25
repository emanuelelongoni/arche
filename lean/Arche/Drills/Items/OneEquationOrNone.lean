import Arche.Drills.Items.RoomToDivide
import Arche.Lessons.First.W7Extensions.SamePolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.fld.extensions.one-element.one-equation-or-none.yaml`.

`Generates a m` says that `m` is monic and that the polynomials over the small field that vanish at
`a` are exactly the multiples of `m`: `m` is the minimal polynomial of `a`. `K⟮a⟯` is the smallest
field that contains `K` and `a`, `ring K a` is the ring of all `f(a)`, and `finrank K K⟮a⟯` is the
degree of `a` over `K`. Mathlib's `finrank` is `0` for an infinite dimension.
-/

namespace Arche.Drills.Items.OneEquationOrNone

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions
open Arche.Lessons.First.W7Extensions.OneElement (Generates ring)
open Arche.Lessons.First.W7Extensions.FourNumbers (Q2 sq2)
open Arche.Drills.Items.RoomToDivide (cbrt cbrt_cube adjoin_affine sq5 sq5' ns5)

universe u v

noncomputable section

/-! ### Tools -/

section Tools

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A monic irreducible polynomial is the minimal polynomial of each of its roots. -/
theorem generates_of_irreducible {a : L} {p : K[X]} (hp : p.Monic) (hi : Irreducible p)
    (h0 : aeval a p = 0) : Generates a p := by
  have g := MinimalPolynomial.generates_minpoly (K := K) (a := a) ⟨p, hp.ne_zero, h0⟩
  rwa [← MinimalPolynomial.eq_of_irreducible hp h0 g hi] at g

/-- If `a` is a root of `X² + pX + q` and not in `K`, this is its minimal polynomial. -/
theorem generates_quadratic {a : L} {p q : K}
    (h : a ^ 2 + algebraMap K L p * a + algebraMap K L q = 0)
    (ha : a ∉ Set.range (algebraMap K L)) : Generates a (X ^ 2 + C p * X + C q) := by
  have hd : (X ^ 2 + C p * X + C q : K[X]).natDegree = 2 := by compute_degree!
  have hm : (X ^ 2 + C p * X + C q : K[X]).Monic := by monicity!
  refine generates_of_irreducible hm ?_ (by simpa using h)
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hx' := (mem_roots hm.ne_zero).1 hx
  have h1 : x ^ 2 + p * x + q = 0 := by simpa [IsRoot] using hx'
  have h2 := congrArg (algebraMap K L) h1
  simp only [map_add, map_mul, map_pow, map_zero] at h2
  have h3 : (a - algebraMap K L x) * (a + algebraMap K L x + algebraMap K L p) = 0 := by
    linear_combination h - h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact ha ⟨x, by linear_combination -h4⟩
  · exact ha ⟨-x - p, by rw [map_sub, map_neg]; linear_combination -h4⟩

theorem degree_quadratic {a : L} {p q : K}
    (h : a ^ 2 + algebraMap K L p * a + algebraMap K L q = 0)
    (ha : a ∉ Set.range (algebraMap K L)) : finrank K K⟮a⟯ = 2 := by
  rw [OneElement.degree_eq (generates_quadratic h ha)]
  compute_degree!

/-- An element of the small field has the minimal polynomial `X - x`. -/
theorem generates_linear (x : K) : Generates (algebraMap K L x) (X - C x) :=
  generates_of_irreducible (monic_X_sub_C x) (irreducible_X_sub_C x) (by simp)

theorem degree_linear (x : K) : finrank K K⟮algebraMap K L x⟯ = 1 := by
  rw [OneElement.degree_eq (generates_linear x), natDegree_X_sub_C]

end Tools

/-- A monic polynomial of degree `3` over `ℚ` without a rational root is irreducible. -/
theorem irreducible_cubic {p : ℚ[X]} (hm : p.Monic) (hd : p.natDegree = 3)
    (h : ∀ q : ℚ, p.eval q ≠ 0) : Irreducible p := by
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  exact fun x hx => h x ((mem_roots hm.ne_zero).1 hx)

/-- A rational root of a monic polynomial with whole coefficients and the constant term `1` is `1`
or `-1`. -/
theorem rational_root (b c : ℤ) (q : ℚ) (h : q ^ 3 + b * q ^ 2 + c * q + 1 = 0) :
    q = 1 ∨ q = -1 := by
  have hm : (X ^ 3 + C b * X ^ 2 + C c * X + C 1 : ℤ[X]).Monic := by monicity!
  obtain ⟨r, rfl, hr⟩ := exists_integer_of_is_root_of_monic (K := ℚ) hm (r := q) (by simpa using h)
  have hr' : r ∣ 1 := by simpa using hr
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hr') with rfl | rfl <;> simp

theorem trinomial_monic : (X ^ 3 - X + 1 : ℚ[X]).Monic := by monicity!

theorem trinomial_no_root (q : ℚ) : q ^ 3 - q + 1 ≠ 0 := by
  intro h
  rcases rational_root 0 (-1) q (by push_cast; linear_combination h) with rfl | rfl <;>
    norm_num at h

theorem trinomial_irreducible : Irreducible (X ^ 3 - X + 1 : ℚ[X]) :=
  irreducible_cubic trinomial_monic (by compute_degree!)
    fun q => by simpa using trinomial_no_root q

theorem ns2' : ¬ IsSquare (2 : ℚ) := FourNumbers.ns2

/-- A complex number with the cube `2` has the minimal polynomial `X³ - 2` over `ℚ`. -/
theorem generates_cube {L : Type v} [Field L] [Algebra ℚ L] {a : L} (ha : a ^ 3 = 2) :
    Generates a (X ^ 3 - C 2 : ℚ[X]) :=
  generates_of_irreducible SamePolynomial.monic SamePolynomial.irred (by simp [ha])

theorem degree_cube {L : Type v} [Field L] [Algebra ℚ L] {a : L} (ha : a ^ 3 = 2) :
    finrank ℚ ℚ⟮a⟯ = 3 := by
  rw [OneElement.degree_eq (generates_cube ha), natDegree_X_pow_sub_C]

/-- No polynomial of degree `2` over `ℚ` vanishes at a root of an irreducible one of degree `3`. -/
theorem no_quadratic {L : Type v} [Field L] [Algebra ℚ L] {a : L} {m : ℚ[X]}
    (hm : Generates a m) (h3 : m.natDegree = 3) (f : ℚ[X]) (hf : f.natDegree = 2) :
    aeval a f ≠ 0 := by
  intro h
  have := OneElement.smallest hm (by rintro rfl; simp at hf) h
  omega

/-- If `c` is real, all elements of `ℚ(c)` are real. -/
theorem real_of_mem {c : ℝ} {x : ℂ} (hx : x ∈ ℚ⟮(c : ℂ)⟯) : ∃ r : ℝ, (r : ℂ) = x := by
  let R : IntermediateField ℚ ℂ := (Complex.ofRealAm.restrictScalars ℚ).fieldRange
  have h : ℚ⟮(c : ℂ)⟯ ≤ R := adjoin_simple_le_iff.2 ⟨c, rfl⟩
  exact h hx

/-- Only one real number has the cube `2`. -/
theorem real_cube_unique {r c : ℝ} (hr : r ^ 3 = 2) (hc : c ^ 3 = 2) : r = c :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (hr.trans hc.symm)

/-! ### Consequences of one equation -/

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/true-for-every-cube-root`. For every
complex number `a` with `a³ = 2` the first, the third and the fourth equation hold. The second is
not true for every such number, and not even for one. The last option is not true for every one:
there are three such numbers, and exactly one is real. Then the calculations and the reason: `X³ -
2` is irreducible over `ℚ`, and no polynomial of degree `2` over `ℚ` vanishes at `a`. -/
theorem true_for_every_cube_root :
    ((∀ a : ℂ, a ^ 3 = 2 → a ^ 6 = 4) ∧ (¬ ∀ a : ℂ, a ^ 3 = 2 → a ^ 2 + a + 1 = 0) ∧
      (∀ a : ℂ, a ^ 3 = 2 → a ^ 4 + a = 3 * a) ∧
      (∀ a : ℂ, a ^ 3 = 2 → (a + 1) * (a ^ 2 - a + 1) = 3) ∧
      ¬ ∀ a : ℂ, a ^ 3 = 2 → ∃ r : ℝ, (r : ℂ) = a) ∧
    (∀ a : ℂ, a ^ 3 = 2 → a ^ 2 + a + 1 ≠ 0) ∧
    (∀ a : ℂ, a ^ 6 = (a ^ 3) ^ 2 ∧ (a + 1) * (a ^ 2 - a + 1) = a ^ 3 + 1 ∧
      (a ^ 3 = 2 → a ^ 4 + a = 2 * a + a)) ∧
    Irreducible (X ^ 3 - C 2 : ℚ[X]) ∧
    (∀ a : ℂ, a ^ 3 = 2 → ∀ f : ℚ[X], f.natDegree = 2 → aeval a f ≠ 0) ∧
    {a : ℂ | a ^ 3 = 2}.ncard = 3 ∧ ∃! a : ℂ, a ^ 3 = 2 ∧ ∃ r : ℝ, (r : ℂ) = a := by
  have two (a : ℂ) (ha : a ^ 3 = 2) (f : ℚ[X]) (hf : f.natDegree = 2) : aeval a f ≠ 0 :=
    no_quadratic (generates_cube ha) (natDegree_X_pow_sub_C _) f hf
  have ne (a : ℂ) (ha : a ^ 3 = 2) : a ^ 2 + a + 1 ≠ 0 := by
    have := two a ha (X ^ 2 + X + 1) (by compute_degree!)
    simpa using this
  refine ⟨⟨fun a h => by linear_combination (a ^ 3 + 2) * h,
    fun h => ne _ SamePolynomial.a_cube (h _ SamePolynomial.a_cube),
    fun a h => by linear_combination a * h, fun a h => by linear_combination h, fun h => ?_⟩, ne,
    fun a => ⟨by ring, by ring, fun h => by linear_combination a * h⟩, SamePolynomial.irred, two,
    ?_, SamePolynomial.a, ⟨SamePolynomial.a_cube, _, rfl⟩, ?_⟩
  · obtain ⟨r, hr⟩ := h _ SamePolynomial.b_cube
    exact SamePolynomial.b_not_real r hr
  · classical
    have hs : {a : ℂ | a ^ 3 = 2} = ((nthRoots 3 (2 : ℂ)).toFinset : Set ℂ) := by
      ext a
      simp [mem_nthRoots]
    rw [hs, Set.ncard_coe_finset,
      Multiset.toFinset_card_of_nodup (SamePolynomial.ω_primitive.nthRoots_nodup two_ne_zero),
      SamePolynomial.ω_primitive.card_nthRoots, ite_eq_left ⟨_, SamePolynomial.a_cube⟩]
  · rintro _ ⟨h, r, rfl⟩
    have hr : r ^ 3 = 2 := by exact_mod_cast h
    have ha : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := cbrt_cube
    exact congrArg _ (real_cube_unique hr ha)

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/possible-minimal-polynomials`. The
first, the fourth and the fifth polynomial are the minimal polynomial over `ℚ` of some complex
number, the three others of none. Then the explanation: a polynomial over `ℚ` is a minimal
polynomial exactly if it is monic and irreducible, and then it is that of each of its roots; `X - 7`
is that of `7`; the two factorisations; only `1` and `-1` can be a rational root of a polynomial `X³
+ bX² + cX + 1` with whole `b, c`, and `X³ - X + 1` and `X² + 4` have none; `2X² - 4` is not monic,
and `±√2`, its only complex roots, have the minimal polynomial `X² - 2`. -/
theorem possible_minimal_polynomials :
    ((∃ z : ℂ, Generates z (X - 7 : ℚ[X])) ∧ (¬ ∃ z : ℂ, Generates z (X ^ 2 - 4 : ℚ[X])) ∧
      (¬ ∃ z : ℂ, Generates z (X ^ 4 - 5 * X ^ 2 + 6 : ℚ[X])) ∧
      (∃ z : ℂ, Generates z (X ^ 3 - X + 1 : ℚ[X])) ∧ (∃ z : ℂ, Generates z (X ^ 2 + 4 : ℚ[X])) ∧
      ¬ ∃ z : ℂ, Generates z (2 * X ^ 2 - 4 : ℚ[X])) ∧
    (∀ f : ℚ[X], (∃ z : ℂ, Generates z f) ↔ f.Monic ∧ Irreducible f) ∧
    (∀ f : ℚ[X], f.Monic → Irreducible f → ∀ z : ℂ, aeval z f = 0 → Generates z f) ∧
    Generates (7 : ℂ) (X - 7 : ℚ[X]) ∧
    (X ^ 2 - 4 : ℚ[X]) = (X - 2) * (X + 2) ∧
    (X ^ 4 - 5 * X ^ 2 + 6 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 - 3) ∧
    (∀ (b c : ℤ) (q : ℚ), q ^ 3 + b * q ^ 2 + c * q + 1 = 0 → q = 1 ∨ q = -1) ∧
    (∀ q : ℚ, q ^ 3 - q + 1 ≠ 0) ∧ (∀ q : ℚ, q ^ 2 + 4 ≠ 0) ∧
    ¬ (2 * X ^ 2 - 4 : ℚ[X]).Monic ∧
    (∀ z : ℂ, 2 * z ^ 2 - 4 = 0 ↔ z = (√2 : ℝ) ∨ z = -(√2 : ℝ)) ∧
    Generates ((√2 : ℝ) : ℂ) (X ^ 2 - 2 : ℚ[X]) ∧ Generates (-(√2 : ℝ) : ℂ) (X ^ 2 - 2 : ℚ[X]) := by
  have root (f : ℚ[X]) (hm : f.Monic) (hi : Irreducible f) : ∃ z : ℂ, Generates z f := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f
      (degree_pos_of_irreducible hi).ne'
    exact ⟨z, generates_of_irreducible hm hi hz⟩
  have iff (f : ℚ[X]) : (∃ z : ℂ, Generates z f) ↔ f.Monic ∧ Irreducible f :=
    ⟨fun ⟨_, h⟩ => ⟨h.1, OneElement.irreducible h⟩, fun h => root f h.1 h.2⟩
  have seven : Generates (7 : ℂ) (X - 7 : ℚ[X]) := by
    have := generates_linear (L := ℂ) (7 : ℚ)
    rwa [map_ofNat, map_ofNat] at this
  have four (q : ℚ) : q ^ 2 + 4 ≠ 0 := by positivity
  have f1 : (X ^ 2 - 4 : ℚ[X]) = (X - 2) * (X + 2) := by ring
  have f2 : (X ^ 4 - 5 * X ^ 2 + 6 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 - 3) := by ring
  have unit {f : ℚ[X]} {n : ℕ} (h : f.natDegree = n + 1) : ¬ IsUnit f := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have nm : ¬ (2 * X ^ 2 - 4 : ℚ[X]).Monic := by
    intro h
    have hd : (2 * X ^ 2 - 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    have := h.coeff_natDegree
    rw [hd, show (2 * X ^ 2 - 4 : ℚ[X]) = C 2 * X ^ 2 - C 4 by rw [map_ofNat, map_ofNat]] at this
    norm_num [coeff_C] at this
  have irr {r : ℝ} (h : r ^ 2 = 2) : (r : ℂ) ∉ Set.range (algebraMap ℚ ℂ) := by
    rintro ⟨q, hq⟩
    refine ns2' ⟨q, ?_⟩
    have h1 : (q : ℝ) = r := by
      have : ((q : ℝ) : ℂ) = r := by simpa using hq
      exact_mod_cast this
    rw [← h1] at h
    have h2 : q ^ 2 = 2 := by exact_mod_cast h
    rw [← h2, sq]
  have gen {r : ℝ} (h : r ^ 2 = 2) : Generates (r : ℂ) (X ^ 2 - 2 : ℚ[X]) := by
    have h' : (r : ℂ) ^ 2 = 2 := by exact_mod_cast h
    have := generates_quadratic (K := ℚ) (a := (r : ℂ)) (p := 0) (q := -2)
      (by simp [h']) (irr h)
    convert this using 1
    simp [sub_eq_add_neg, show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]
  have g2 := gen (r := -√2) (by rw [neg_sq]; exact sq2)
  refine ⟨⟨⟨7, seven⟩, fun h => ?_, fun h => ?_,
    root _ trinomial_monic trinomial_irreducible, ?_, fun h => nm ((iff _).1 h).1⟩, iff,
    fun f hm hi z hz => generates_of_irreducible hm hi hz, seven, f1, f2, rational_root,
    trinomial_no_root, four, nm, fun z => ?_, gen sq2, by simpa using g2⟩
  · rcases ((iff _).1 h).2.isUnit_or_isUnit f1 with hu | hu
    · exact unit (n := 0) (by compute_degree!) hu
    · exact unit (n := 0) (by compute_degree!) hu
  · rcases ((iff _).1 h).2.isUnit_or_isUnit f2 with hu | hu
    · exact unit (n := 1) (by compute_degree!) hu
    · exact unit (n := 1) (by compute_degree!) hu
  · refine ⟨2 * Complex.I, ?_⟩
    have := generates_quadratic (K := ℚ) (a := 2 * Complex.I) (p := 0) (q := 4)
      (by simp [mul_pow]; norm_num) (by
        rintro ⟨q, hq⟩
        have := congrArg Complex.im hq
        norm_num at this)
    convert this using 1
    simp [show (C 4 : ℚ[X]) = 4 from map_ofNat C 4]
  · have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq2
    rw [← sq_eq_sq_iff_eq_or_eq_neg, h2]
    constructor <;> intro h
    · linear_combination h / 2
    · linear_combination 2 * h

/-! ### Calculate with three coordinates -/

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/fold-the-powers`, for every field
that contains the rational numbers and every `a` in it with `a³ = 2`; there are such complex
numbers. With `u = a² + a + 1` the three equations hold for a rational number `k` exactly if `k` is
`4`, `3`, `2`. Then the calculations in the explanation. -/
theorem fold_the_powers :
    (∀ (L : Type u) [Field L] [CharZero L] (a : L), a ^ 3 = 2 →
      (∀ k : ℚ, a ^ 7 = k * a ↔ k = 4) ∧
      (∀ k : ℚ, (1 + a) ^ 3 = k * (a ^ 2 + a + 1) ↔ k = 3) ∧
      (∀ k : ℚ, 2 / (a ^ 2 + a + 1) = k * (a - 1) ↔ k = 2) ∧
      (a ^ 7 = (a ^ 3) ^ 2 * a ∧ (a ^ 3) ^ 2 * a = 4 * a) ∧
      ((1 + a) ^ 3 = 1 + 3 * a + 3 * a ^ 2 + a ^ 3 ∧
        1 + 3 * a + 3 * a ^ 2 + a ^ 3 = 3 + 3 * a + 3 * a ^ 2) ∧
      ((a ^ 2 + a + 1) * (a - 1) = a ^ 3 - 1 ∧ a ^ 3 - 1 = 1) ∧
      a ^ 2 + a + 1 ≠ 0 ∧ (a ^ 2 + a + 1)⁻¹ = a - 1 ∧ 2 / (a ^ 2 + a + 1) = 2 * a - 2) ∧
    ∃ a : ℂ, a ^ 3 = 2 := by
  refine ⟨fun L _ _ a h => ?_, _, SamePolynomial.a_cube⟩
  have key : (a ^ 2 + a + 1) * (a - 1) = 1 := by linear_combination h
  have u0 : a ^ 2 + a + 1 ≠ 0 := left_ne_zero_of_mul_eq_one key
  have v0 : a - 1 ≠ 0 := right_ne_zero_of_mul_eq_one key
  have a0 : a ≠ 0 := by
    rintro rfl
    simp at h
  have cast {k : ℚ} {n : ℕ} {x y : L} (hx : x ≠ 0) (hy : y = n * x) : y = k * x ↔ k = n := by
    rw [hy, mul_left_inj' hx, eq_comm]
    exact_mod_cast Iff.rfl
  have e1 : a ^ 7 = (4 : ℕ) * a := by push_cast; linear_combination (a ^ 4 + 2 * a) * h
  have e2 : (1 + a) ^ 3 = (3 : ℕ) * (a ^ 2 + a + 1) := by push_cast; linear_combination h
  have e3 : 2 / (a ^ 2 + a + 1) = (2 : ℕ) * (a - 1) := by
    rw [div_eq_iff u0]; push_cast; linear_combination -2 * key
  refine ⟨fun k => by simpa using cast a0 e1, fun k => by simpa using cast u0 e2,
    fun k => by simpa using cast v0 e3, ⟨by ring, by rw [h]; ring⟩,
    ⟨by ring, by linear_combination h⟩, ⟨by ring, by linear_combination h⟩, u0,
    inv_eq_of_mul_eq_one_right key, by rw [e3]; push_cast; ring⟩

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/inverse-from-the-equation`, for every
extension `L` of `ℚ` and every root `a` of `X³ - X + 1` in it; there are such complex numbers. The
inverse of `a` is `1 - a²`, and it is none of the three other options. Then the explanation: the
calculations, `a·a²` is `1` only for `a = 2`, `2` is not a root, `X³ - X + 1` is irreducible, and no
polynomial of degree `2` over `ℚ` vanishes at `a`. -/
theorem inverse_from_the_equation :
    (∀ (L : Type u) [Field L] [Algebra ℚ L] (a : L), a ^ 3 - a + 1 = 0 →
      a ≠ 0 ∧ (1 / a ≠ a ^ 2 - 1 ∧ 1 / a ≠ a ^ 2 ∧ 1 / a = 1 - a ^ 2 ∧ 1 / a ≠ 1 + a) ∧
      (a - a ^ 3 = 1 ∧ a * (1 - a ^ 2) = 1) ∧ a * (a ^ 2 - 1) = -1 ∧
      (a * a ^ 2 = a ^ 3 ∧ a ^ 3 = a - 1 ∧ (a * a ^ 2 = 1 ↔ a = 2) ∧ a ≠ 2) ∧
      a * (1 + a) = a + a ^ 2 ∧
      ∀ f : ℚ[X], f.natDegree = 2 → aeval a f ≠ 0) ∧
    (2 : ℚ) ^ 3 - 2 + 1 ≠ 0 ∧ Irreducible (X ^ 3 - X + 1 : ℚ[X]) ∧
    ∃ a : ℂ, a ^ 3 - a + 1 = 0 := by
  refine ⟨fun L _ _ a h => ?_, by norm_num, trinomial_irreducible, ?_⟩
  · have : CharZero L := algebraRat.charZero L
    have a0 : a ≠ 0 := by
      rintro rfl
      simp at h
    have key : a * (1 - a ^ 2) = 1 := by linear_combination -h
    have a2 : a ≠ 2 := by
      rintro rfl
      norm_num at h
    have cube : a * a ^ 2 = 1 ↔ a = 2 :=
      ⟨fun e => by linear_combination e - h, fun e => absurd e a2⟩
    have quad (f : ℚ[X]) (hf : f.natDegree = 2) : aeval a f ≠ 0 :=
      no_quadratic (generates_of_irreducible trinomial_monic trinomial_irreducible
        (by simpa using h)) (by compute_degree!) f hf
    have test (x : L) : 1 / a = x ↔ a * x = 1 := by
      rw [div_eq_iff a0, mul_comm x, eq_comm]
    refine ⟨a0, ⟨fun e => ?_, fun e => a2 (cube.1 ((test _).1 e)), (test _).2 key, fun e => ?_⟩,
      ⟨by linear_combination -h, key⟩, by linear_combination h,
      ⟨by ring, by linear_combination h, cube, a2⟩, by ring, quad⟩
    · have h1 := (test _).1 e
      have h2 : (2 : L) = 0 := by linear_combination -h1 - key
      exact two_ne_zero h2
    · refine quad (X ^ 2 + X - 1) (by compute_degree!) ?_
      have h1 := (test _).1 e
      simp only [map_sub, map_add, map_pow, aeval_X, map_one]
      linear_combination h1
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (X ^ 3 - X + 1 : ℚ[X])
      (degree_pos_of_irreducible trinomial_irreducible).ne'
    exact ⟨z, by simpa using hz⟩

/-! ### What is the degree? -/

theorem sq2Q : √(2 : ℝ) ^ 2 = algebraMap ℚ ℝ 2 := FourNumbers.sq2'

theorem degree_sqrt {n : ℕ} (hn : ¬ IsSquare (n : ℚ)) : finrank ℚ ℚ⟮√(n : ℝ)⟯ = 2 := by
  have hs : √(n : ℝ) ^ 2 = algebraMap ℚ ℝ n := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), map_natCast]
  exact degree_quadratic (p := 0) (q := -n) (by rw [hs]; simp) (Quadratic.not_mem hn hs)

/-- `√5` is not in `ℚ(√2)`: otherwise the two fields of degree `2` would be equal. -/
theorem five_not_mem : √(5 : ℝ) ∉ Q2 := by
  intro h
  have d2 : finrank ℚ Q2 = 2 := by simpa using degree_sqrt (n := 2) (by simpa using ns2')
  have d5 : finrank ℚ ℚ⟮√(5 : ℝ)⟯ = 2 := by simpa using degree_sqrt (n := 5) (by simpa using ns5)
  have : FiniteDimensional ℚ Q2 := FiniteDimensional.of_finrank_pos (by omega)
  have e : ℚ⟮√(5 : ℝ)⟯ = Q2 :=
    eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 h) (d5.trans d2.symm)
  exact absurd (Quadratic.step4 two_ne_zero ns5 ns2' sq5' sq2Q e) (by norm_num)

/-- `ℚ(√2)(√5)`. -/
abbrev Upper5 : IntermediateField Q2 ℝ := Q2⟮√(5 : ℝ)⟯

theorem five_not_square : ¬ IsSquare (5 : Q2) := by
  rintro ⟨z, hz⟩
  have hz' : √(5 : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    rw [sq5, sq (z : ℝ)]
    exact congrArg Subtype.val hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz' with h | h
  · exact five_not_mem (h ▸ z.2)
  · exact five_not_mem (h ▸ neg_mem z.2)

theorem root10 : √(10 : ℝ) = √2 * √5 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

theorem mem_upper5 (t : ℝ) :
    t ∈ Upper5 ↔ ∃ w x y z : ℚ, t = w + x * √2 + y * √5 + z * √10 := by
  rw [Quadratic.mem_iff five_not_square (by rw [sq5, map_ofNat])]
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, rfl⟩
    obtain ⟨w, x, rfl⟩ := (Quadratic.mem_iff ns2' sq2Q _).1 hp
    obtain ⟨y, z, rfl⟩ := (Quadratic.mem_iff ns2' sq2Q _).1 hq
    refine ⟨w, x, y, z, ?_⟩
    simp only [root10, IntermediateField.algebraMap_apply, eq_ratCast]
    ring
  · rintro ⟨w, x, y, z, rfl⟩
    refine ⟨⟨_, (Quadratic.mem_iff ns2' sq2Q _).2 ⟨w, x, rfl⟩⟩,
      ⟨_, (Quadratic.mem_iff ns2' sq2Q _).2 ⟨y, z, rfl⟩⟩, ?_⟩
    simp only [root10, IntermediateField.algebraMap_apply, eq_ratCast]
    ring

theorem sum_cube : (√2 + √5) ^ 3 = 17 * √2 + 11 * √(5 : ℝ) := by
  linear_combination (√2 + 3 * √5) * sq2 + (3 * √2 + √5) * sq5

theorem roots_mem : √(2 : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯ ∧ √(5 : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯ := by
  have hs := mem_adjoin_simple_self ℚ (√2 + √(5 : ℝ))
  have rat (c : ℚ) : (c : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯ := IntermediateField.algebraMap_mem _ c
  have h2 : √(2 : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯ := by
    have := mul_mem (rat (1 / 6)) (sub_mem (pow_mem hs 3) (mul_mem (rat 11) hs))
    convert this using 1
    rw [sum_cube]
    push_cast
    ring
  exact ⟨h2, by simpa using sub_mem hs h2⟩

theorem sum_field : ℚ⟮√2 + √(5 : ℝ)⟯ = Upper5.restrictScalars ℚ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff, mem_restrictScalars, mem_upper5]
    exact ⟨0, 1, 1, 0, by simp⟩
  · intro t ht
    rw [mem_restrictScalars, mem_upper5] at ht
    obtain ⟨w, x, y, z, rfl⟩ := ht
    have rat (c : ℚ) : (c : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯ := IntermediateField.algebraMap_mem _ c
    obtain ⟨h2, h5⟩ := roots_mem
    rw [root10]
    exact add_mem (add_mem (add_mem (rat w) (mul_mem (rat x) h2)) (mul_mem (rat y) h5))
      (mul_mem (rat z) (mul_mem h2 h5))

theorem sum_degree : finrank ℚ ℚ⟮√2 + √(5 : ℝ)⟯ = 4 := by
  have d2 : finrank ℚ Q2 = 2 := by simpa using degree_sqrt (n := 2) (by simpa using ns2')
  have d5 : finrank Q2 Upper5 = 2 := by
    obtain ⟨b, -⟩ := Quadratic.step2 five_not_square (s := √(5 : ℝ)) (by rw [sq5, map_ofNat])
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  have := finrank_mul_finrank ℚ Q2 Upper5
  rw [d2, d5] at this
  rw [sum_field]
  exact this.symm

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/degrees-over-q`. The four degrees are
`1, 2, 3, 4`; `cbrt` is the real cube root of `2`. Then the explanation: `√2·√8 = 4`, the fields
generated by `1 + √5` and `1 + ∛2`, the minimal polynomial of `∛2`, the cube of `s = √2 + √5`, that
`√2` and `√5` lie in `ℚ(s)`, the elements of this field, and that `√5` is not in `ℚ(√2)`. -/
theorem degrees_over_q :
    (finrank ℚ ℚ⟮√2 * √(8 : ℝ)⟯ = 1 ∧ finrank ℚ ℚ⟮1 + √(5 : ℝ)⟯ = 2 ∧
      finrank ℚ ℚ⟮1 + cbrt⟯ = 3 ∧ finrank ℚ ℚ⟮√2 + √(5 : ℝ)⟯ = 4) ∧
    cbrt ^ 3 = 2 ∧ √2 * √8 = (4 : ℝ) ∧ ℚ⟮1 + √(5 : ℝ)⟯ = ℚ⟮√(5 : ℝ)⟯ ∧ ℚ⟮1 + cbrt⟯ = ℚ⟮cbrt⟯ ∧
    Generates cbrt (X ^ 3 - C 2 : ℚ[X]) ∧ (√2 + √5) ^ 3 = 17 * √2 + 11 * √(5 : ℝ) ∧
    (√(2 : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯ ∧ √(5 : ℝ) ∈ ℚ⟮√2 + √(5 : ℝ)⟯) ∧
    (∀ t : ℝ, t ∈ ℚ⟮√2 + √(5 : ℝ)⟯ ↔ ∃ w x y z : ℚ, t = w + x * √2 + y * √5 + z * √10) ∧
    √(5 : ℝ) ∉ ℚ⟮√(2 : ℝ)⟯ := by
  have four : √2 * √8 = (4 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num), show (2 * 8 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e5 : ℚ⟮1 + √(5 : ℝ)⟯ = ℚ⟮√(5 : ℝ)⟯ := adjoin_affine 1 1 one_ne_zero (by simp)
  have e3 : ℚ⟮1 + cbrt⟯ = ℚ⟮cbrt⟯ := adjoin_affine 1 1 one_ne_zero (by simp)
  refine ⟨⟨?_, ?_, by rw [e3, degree_cube cbrt_cube], sum_degree⟩, cbrt_cube, four, e5, e3,
    generates_cube cbrt_cube, sum_cube, roots_mem, fun t => ?_, five_not_mem⟩
  · have := degree_linear (L := ℝ) (4 : ℚ)
    rwa [map_ofNat, ← four] at this
  · rw [e5]
    simpa using degree_sqrt (n := 5) (by simpa using ns5)
  · rw [sum_field, mem_restrictScalars, mem_upper5]

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/shifted-cube-root`. The polynomial
`X³ + pX² + qX + r` with rational `p, q, r` is the minimal polynomial of `1 + ∛2` over `ℚ` exactly
for `p = -3`, `q = 3`, `r = -3`. Then the steps of the explanation. -/
theorem shifted_cube_root :
    (∀ p q r : ℚ, Generates (1 + cbrt) (X ^ 3 + C p * X ^ 2 + C q * X + C r) ↔
      p = -3 ∧ q = 3 ∧ r = -3) ∧
    cbrt ^ 3 = 2 ∧ ((1 + cbrt) - 1) ^ 3 = 2 ∧
    (1 + cbrt) ^ 3 - 3 * (1 + cbrt) ^ 2 + 3 * (1 + cbrt) - 3 = 0 ∧
    ℚ⟮1 + cbrt⟯ = ℚ⟮cbrt⟯ ∧ finrank ℚ ℚ⟮cbrt⟯ = 3 := by
  have e3 : ℚ⟮1 + cbrt⟯ = ℚ⟮cbrt⟯ := adjoin_affine 1 1 one_ne_zero (by simp)
  have eq0 : (1 + cbrt) ^ 3 - 3 * (1 + cbrt) ^ 2 + 3 * (1 + cbrt) - 3 = 0 := by
    linear_combination cbrt_cube
  have hm : (X ^ 3 + C (-3) * X ^ 2 + C 3 * X + C (-3) : ℚ[X]).Monic := by monicity!
  have h0 : aeval (1 + cbrt) (X ^ 3 + C (-3) * X ^ 2 + C 3 * X + C (-3) : ℚ[X]) = 0 := by
    simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat]
    linear_combination eq0
  have g := MinimalPolynomial.generates_minpoly (K := ℚ) (a := 1 + cbrt) ⟨_, hm.ne_zero, h0⟩
  have hp := MinimalPolynomial.eq_of_degree hm h0 g (by
    rw [e3, degree_cube cbrt_cube]; compute_degree!)
  refine ⟨fun p q r => ⟨fun h => ?_, ?_⟩, cbrt_cube, by linear_combination cbrt_cube, eq0, e3,
    degree_cube cbrt_cube⟩
  · have e := (MinimalPolynomial.eq_minpoly h).trans hp.symm
    have c0 := congrArg (fun f : ℚ[X] => f.coeff 0) e
    have c1 := congrArg (fun f : ℚ[X] => f.coeff 1) e
    have c2 := congrArg (fun f : ℚ[X] => f.coeff 2) e
    simp [coeff_X, coeff_C, coeff_X_pow] at c0 c1 c2
    exact ⟨c2, c1, c0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [hp]
    exact g

/-! ### Seen from other fields -/

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/degree-over-other-bases`, for the
real number `c` with `c³ = 2` and each complex `b ≠ c` with `b³ = 2`. The degrees are `2, 1, 2, 1`.
Then the explanation: `b` is not real; `X² + cX + c²` is its minimal polynomial over `ℝ`, and `X -
b` over `ℂ`; over `ℚ(b)` the polynomial `X³ - 2` is `(X - b)(X² + bX + b²)`, and `c` is a root of
the second factor; `c` is not in `ℚ(b)`; both have degree `3` over `ℚ`. Of two complex numbers `x,
y` with the cube `2`, if `x` is in `ℚ(y)`, then `ℚ(x) = ℚ(y)`. There are such `b` and `c`. -/
theorem degree_over_other_bases :
    (∀ (c : ℝ) (b : ℂ), c ^ 3 = 2 → b ^ 3 = 2 → b ≠ c →
      (finrank ℝ ℝ⟮b⟯ = 2 ∧ finrank ℂ ℂ⟮b⟯ = 1 ∧ finrank ℚ⟮b⟯ ℚ⟮b⟯⟮(c : ℂ)⟯ = 2 ∧
        finrank ℝ ℝ⟮(c : ℂ)⟯ = 1) ∧
      (∀ r : ℝ, (r : ℂ) ≠ b) ∧
      Generates b (X ^ 2 + C c * X + C (c ^ 2) : ℝ[X]) ∧ Generates b (X - C b : ℂ[X]) ∧
      (∃ β : ℚ⟮b⟯, (β : ℂ) = b ∧
        (X ^ 3 - C 2 : ℚ⟮b⟯[X]) = (X - C β) * (X ^ 2 + C β * X + C (β ^ 2)) ∧
        aeval (c : ℂ) (X ^ 2 + C β * X + C (β ^ 2) : ℚ⟮b⟯[X]) = 0) ∧
      (c : ℂ) ∉ ℚ⟮b⟯ ∧ finrank ℚ ℚ⟮(c : ℂ)⟯ = 3 ∧ finrank ℚ ℚ⟮b⟯ = 3) ∧
    (∀ x y : ℂ, x ^ 3 = 2 → y ^ 3 = 2 → x ∈ ℚ⟮y⟯ → ℚ⟮x⟯ = ℚ⟮y⟯) ∧
    ∃ (c : ℝ) (b : ℂ), c ^ 3 = 2 ∧ b ^ 3 = 2 ∧ b ≠ c := by
  have same (x y : ℂ) (hx : x ^ 3 = 2) (hy : y ^ 3 = 2) (h : x ∈ ℚ⟮y⟯) : ℚ⟮x⟯ = ℚ⟮y⟯ := by
    have dy := degree_cube hy
    have : FiniteDimensional ℚ ℚ⟮y⟯ := FiniteDimensional.of_finrank_pos (by omega)
    exact eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 h) ((degree_cube hx).trans dy.symm)
  refine ⟨fun c b hc hb hbc => ?_, same, cbrt, SamePolynomial.b, cbrt_cube, SamePolynomial.b_cube,
    (SamePolynomial.b_not_real _).symm⟩
  have hc' : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc
  have real (r : ℝ) : (r : ℂ) ≠ b := by
    rintro rfl
    exact hbc (congrArg _ (real_cube_unique (by exact_mod_cast hb) hc))
  have quad : b ^ 2 + c * b + (c : ℂ) ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hbc)
    linear_combination hb - hc'
  have out : (c : ℂ) ∉ ℚ⟮b⟯ := by
    intro h
    obtain ⟨r, hr⟩ := real_of_mem (c := c) (x := b)
      (same _ _ hc' hb h ▸ mem_adjoin_simple_self ℚ b)
    exact real r hr
  have notReal : b ∉ Set.range (algebraMap ℝ ℂ) := fun ⟨r, hr⟩ => real r hr
  have eqR : b ^ 2 + algebraMap ℝ ℂ c * b + algebraMap ℝ ℂ (c ^ 2) = 0 := by
    simpa using quad
  let β : ℚ⟮b⟯ := ⟨b, mem_adjoin_simple_self ℚ b⟩
  have hβ : algebraMap ℚ⟮b⟯ ℂ β = b := rfl
  have hβ3 : β ^ 3 = 2 := Subtype.ext hb
  have eqB : (c : ℂ) ^ 2 + algebraMap ℚ⟮b⟯ ℂ β * c + algebraMap ℚ⟮b⟯ ℂ (β ^ 2) = 0 := by
    rw [map_pow, hβ]
    linear_combination quad
  have outB : (c : ℂ) ∉ Set.range (algebraMap ℚ⟮b⟯ ℂ) := by
    rintro ⟨z, hz⟩
    exact out (hz ▸ z.2)
  refine ⟨⟨degree_quadratic eqR notReal, degree_linear (L := ℂ) b, degree_quadratic eqB outB,
    degree_linear (L := ℂ) c⟩, real, generates_quadratic eqR notReal, generates_linear (L := ℂ) b,
    ⟨β, rfl, ?_, by simpa using eqB⟩, out, degree_cube hc', degree_cube hb⟩
  rw [← hβ3]
  simp only [map_pow]
  ring

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/two-roots-in-degree-two`, for every
extension `L` of every field `K`. The answer is yes. If `a ≠ b` have the minimal polynomial `X² + pX
+ q`, it is `(X - a)(X - b)` over `L`, so `a + b = -p` and `b = -p - a`; so `b` is in `K(a)` and `a`
in `K(b)`. The last conjunct: a real and a non-real cube root of `2` have the same minimal
polynomial, of degree `3`, and generate different fields. -/
theorem two_roots_in_degree_two :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b : L) (m : K[X]),
      Generates a m → Generates b m → m.natDegree = 2 → K⟮a⟯ = K⟮b⟯) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b : L) (p q : K),
      Generates a (X ^ 2 + C p * X + C q) → Generates b (X ^ 2 + C p * X + C q) → a ≠ b →
      (X ^ 2 + C p * X + C q : K[X]).map (algebraMap K L) = (X - C a) * (X - C b) ∧
      a + b = -algebraMap K L p ∧ b = -algebraMap K L p - a ∧ b ∈ K⟮a⟯ ∧ a ∈ K⟮b⟯) ∧
    (∀ (c : ℝ) (b : ℂ), c ^ 3 = 2 → b ^ 3 = 2 → (∀ r : ℝ, (r : ℂ) ≠ b) →
      Generates (c : ℂ) (X ^ 3 - C 2 : ℚ[X]) ∧ Generates b (X ^ 3 - C 2 : ℚ[X]) ∧
      (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 ∧ ℚ⟮(c : ℂ)⟯ ≠ ℚ⟮b⟯) ∧
    ∃ (c : ℝ) (b : ℂ), c ^ 3 = 2 ∧ b ^ 3 = 2 ∧ ∀ r : ℝ, (r : ℂ) ≠ b := by
  refine ⟨fun K L _ _ _ a b m ha hb h2 => ?_, fun K L _ _ _ a b p q ha hb hab => ?_,
    fun c b hc hb hr => ⟨generates_cube (by exact_mod_cast hc), generates_cube hb,
      natDegree_X_pow_sub_C _, fun h => ?_⟩,
    cbrt, SamePolynomial.b, cbrt_cube, SamePolynomial.b_cube, SamePolynomial.b_not_real⟩
  · have ea := MinimalPolynomial.eq_minpoly ha
    exact SamePolynomial.same_field_of_degree_two (ea.symm.trans (MinimalPolynomial.eq_minpoly hb))
      (ea ▸ h2)
  · have ha0 : a ^ 2 + algebraMap K L p * a + algebraMap K L q = 0 := by
      simpa using OneElement.root ha
    have hb0 : b ^ 2 + algebraMap K L p * b + algebraMap K L q = 0 := by
      simpa using OneElement.root hb
    have hs : a + b + algebraMap K L p = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.2 hab)
      linear_combination ha0 - hb0
    have hp : algebraMap K L p = -a - b := by linear_combination hs
    have hq : algebraMap K L q = a * b := by linear_combination ha0 - a * hs
    have hb' : b = -algebraMap K L p - a := by linear_combination hs
    have ha' : a = -algebraMap K L p - b := by linear_combination hs
    have mem (x : L) : -algebraMap K L p - x ∈ K⟮x⟯ :=
      sub_mem (neg_mem (IntermediateField.algebraMap_mem _ p)) (mem_adjoin_simple_self K x)
    refine ⟨?_, by linear_combination hs, hb', hb'.symm ▸ mem a, ha'.symm ▸ mem b⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, hp, hq,
      map_sub, map_neg, map_mul]
    ring
  · obtain ⟨r, h'⟩ := real_of_mem (c := c) (x := b) (h ▸ mem_adjoin_simple_self ℚ b)
    exact hr r h'

/-! ### Algebraic or not? -/

/-- There is a real number that is transcendental over `ℚ`. -/
theorem exists_transcendental : ∃ t : ℝ, Transcendental ℚ t :=
  ⟨liouvilleNumber 2, fun h => (by
    exact_mod_cast transcendental_liouvilleNumber (m := 2) le_rfl :
      Transcendental ℤ (liouvilleNumber 2)) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h)⟩

/-- An equation for `u²` is an equation for `u`. -/
theorem square_equation (u : ℝ) (f : ℚ[X]) (hf : f ≠ 0) (h : aeval (u ^ 2) f = 0) :
    f.comp (X ^ 2) ≠ 0 ∧ aeval u (f.comp (X ^ 2)) = 0 := by
  refine ⟨fun h0 => hf ?_, by rw [aeval_comp]; simpa using h⟩
  rw [← expand_eq_comp_X_pow, expand_eq_zero (by norm_num)] at h0
  exact h0

/-- An equation for `1/u`, multiplied by a power of `u`, is an equation for `u`. -/
theorem inverse_equation (u : ℝ) (hu : u ≠ 0) (f : ℚ[X]) (hf : f ≠ 0) (h : aeval (1 / u) f = 0) :
    ∃ g : ℚ[X], g ≠ 0 ∧ aeval u g = u ^ f.natDegree * aeval (1 / u) f ∧ aeval u g = 0 := by
  have : Invertible (1 / u) := invertibleOfNonzero (one_div_ne_zero hu)
  have e := eval₂_reverse_mul_pow (algebraMap ℚ ℝ) (1 / u) f
  rw [invOf_eq_inv, one_div, inv_inv] at e
  have e' : aeval u f.reverse = u ^ f.natDegree * aeval (1 / u) f := by
    rw [one_div, aeval_def, aeval_def, ← e, inv_pow]
    field_simp
  exact ⟨f.reverse, mt reverse_eq_zero.1 hf, e', by rw [e', h, mul_zero]⟩

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/which-rings-are-fields`, for every
real `t` that is transcendental over `ℚ`; there are such numbers. `ring ℚ u` consists of the values
`f(u)`. The second and the fourth ring are fields, the first and the third are not. Then the
explanation: `ℚ[u]` is a field exactly if `u` is algebraic; `√2 + ∛2` is algebraic, it lies in a
field of degree at most `6`, and in any such field the powers of an element are dependent; `t/(2t) =
1/2`; an equation for `u²` gives one for `u`, and so does an equation for `1/u` with `u ≠ 0`,
multiplied by a power of `u`. -/
theorem which_rings_are_fields :
    (∀ u x : ℝ, x ∈ ring ℚ u ↔ ∃ f : ℚ[X], aeval u f = x) ∧
    (∀ t : ℝ, Transcendental ℚ t →
      (¬ IsField (ring ℚ (t ^ 2)) ∧ IsField (ring ℚ (√2 + cbrt)) ∧ ¬ IsField (ring ℚ (1 / t)) ∧
        IsField (ring ℚ (t / (2 * t)))) ∧ t / (2 * t) = 1 / 2) ∧
    (∃ t : ℝ, Transcendental ℚ t) ∧ cbrt ^ 3 = 2 ∧
    (∀ u : ℝ, IsField (ring ℚ u) ↔ IsAlgebraic ℚ u) ∧
    IsAlgebraic ℚ (√2 + cbrt) ∧
    (∃ F : IntermediateField ℚ ℝ, √2 + cbrt ∈ F ∧ FiniteDimensional ℚ F ∧ finrank ℚ F ≤ 6) ∧
    (∀ F : IntermediateField ℚ ℝ, FiniteDimensional ℚ F → ∀ u : F,
      ¬ LinearIndependent ℚ fun n : ℕ => u ^ n) ∧
    (∀ (u : ℝ) (f : ℚ[X]), f ≠ 0 → aeval (u ^ 2) f = 0 →
      f.comp (X ^ 2) ≠ 0 ∧ aeval u (f.comp (X ^ 2)) = 0) ∧
    (∀ u : ℝ, u ≠ 0 → ∀ f : ℚ[X], f ≠ 0 → aeval (1 / u) f = 0 →
      ∃ g : ℚ[X], g ≠ 0 ∧ aeval u g = u ^ f.natDegree * aeval (1 / u) f ∧ aeval u g = 0) := by
  have crit (u : ℝ) : IsField (ring ℚ u) ↔ IsAlgebraic ℚ u :=
    (OneElement.one_element (K := ℚ) u).2.2.2.2.1.symm
  have big : ∃ F : IntermediateField ℚ ℝ,
      √2 + cbrt ∈ F ∧ FiniteDimensional ℚ F ∧ finrank ℚ F ≤ 6 := by
    have d2 : finrank ℚ Q2 = 2 := by simpa using degree_sqrt (n := 2) (by simpa using ns2')
    have d3 := degree_cube cbrt_cube
    have : FiniteDimensional ℚ Q2 := FiniteDimensional.of_finrank_pos (by omega)
    have : FiniteDimensional ℚ ℚ⟮cbrt⟯ := FiniteDimensional.of_finrank_pos (by omega)
    refine ⟨Q2 ⊔ ℚ⟮cbrt⟯, add_mem ((le_sup_left : Q2 ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮cbrt⟯ ≤ _) (mem_adjoin_simple_self ℚ _)), inferInstance, ?_⟩
    have := finrank_sup_le Q2 ℚ⟮cbrt⟯
    rwa [d2, d3] at this
  have alg : IsAlgebraic ℚ (√2 + cbrt) := by
    obtain ⟨F, hF, _, -⟩ := big
    exact IntermediateField.isAlgebraic_iff.1
      ((Algebra.IsAlgebraic.of_finite ℚ F).isAlgebraic (⟨_, hF⟩ : F))
  refine ⟨fun _ _ => Iff.rfl, fun t ht => ?_, exists_transcendental, cbrt_cube, crit, alg, big,
    fun F _ u h => have := h.finite; _root_.not_finite ℕ, square_equation, inverse_equation⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have half : t / (2 * t) = 1 / 2 := by field_simp
  refine ⟨⟨fun h => ?_, (crit _).2 alg, fun h => ?_, (crit _).2 ?_⟩, half⟩
  · obtain ⟨f, hf, h0⟩ := (crit _).1 h
    obtain ⟨h1, h2⟩ := square_equation t f hf h0
    exact ht ⟨_, h1, h2⟩
  · obtain ⟨f, hf, h0⟩ := (crit _).1 h
    obtain ⟨g, h1, -, h2⟩ := inverse_equation t t0 f hf h0
    exact ht ⟨_, h1, h2⟩
  · rw [half, show (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2) by simp]
    exact isAlgebraic_algebraMap _

/-- Drill `dev.fld.extensions.one-element.one-equation-or-none/algebraic-over-what`, for every
element `t` of every extension `L` of every field `K` that is transcendental over `K`; there is one
for each `K`. The answer is yes: `t` is a root of `X² - t²`, whose coefficients are in `K(t²)`, and
the degree of `t` over `K(t²)` is finite and at most `2`. So `t` is algebraic over `K(t²)` and not
over `K`. -/
theorem algebraic_over_what :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (t : L), Transcendental K t →
      IsAlgebraic K⟮t ^ 2⟯ t ∧ ¬ IsAlgebraic K t ∧
      (∃ s : K⟮t ^ 2⟯, (s : L) = t ^ 2 ∧ aeval t (X ^ 2 - C s : K⟮t ^ 2⟯[X]) = 0) ∧
      FiniteDimensional K⟮t ^ 2⟯ K⟮t ^ 2⟯⟮t⟯ ∧ finrank K⟮t ^ 2⟯ K⟮t ^ 2⟯⟮t⟯ ≤ 2) ∧
    ∀ (K : Type u) [Field K], ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (t : L),
      Transcendental K t := by
  refine ⟨fun K L _ _ _ t ht => ?_, fun K _ =>
    ⟨RatFunc K, inferInstance, inferInstance, RatFunc.X, RatFunc.transcendental_X⟩⟩
  let s : K⟮t ^ 2⟯ := ⟨t ^ 2, mem_adjoin_simple_self K _⟩
  have h0 : aeval t (X ^ 2 - C s : K⟮t ^ 2⟯[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hm : (X ^ 2 - C s : K⟮t ^ 2⟯[X]).Monic := monic_X_pow_sub_C s two_ne_zero
  have alg : IsAlgebraic K⟮t ^ 2⟯ t := ⟨_, hm.ne_zero, h0⟩
  have g := MinimalPolynomial.generates_minpoly alg
  refine ⟨alg, ht, ⟨s, rfl, h0⟩, OneElement.finite_field g, ?_⟩
  rw [OneElement.degree_eq g]
  simpa using OneElement.smallest g hm.ne_zero h0

end

end Arche.Drills.Items.OneEquationOrNone
