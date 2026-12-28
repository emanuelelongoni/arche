import Arche.Drills.Claims.DegreesMultiply
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit false

/-!
Certificates for the claims of `library/pages/fld.extensions.minimal-polynomial.mathematics.yaml`.

`minpoly K a` is Mathlib's minimal polynomial: if some polynomial over `K`, not `0`, vanishes at `a`
(`IsIntegral K a`), it is the polynomial of least degree with leading coefficient `1` that vanishes at
`a`; otherwise it is `0`. This is defined in every ring that is an algebra over `K`, so also for
matrices. The value `f(a)` is `aeval a f`. The real cube root of `2` is the real number `s` with
`s ^ 3 = 2`.
-/

namespace Arche.Drills.Claims.ShortestEquation

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions

universe u v

noncomputable section

/-! ### Tools -/

/-- A polynomial with leading coefficient `1` that vanishes at `a` and has the degree `[K(a) : K]` is
the minimal polynomial. -/
theorem by_degree {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L} {p : K[X]}
    (monic : p.Monic) (root : aeval a p = 0) (deg : p.natDegree = finrank K K⟮a⟯) :
    minpoly K a = p := by
  have ia : IsIntegral K a := ⟨p, monic, root⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ia) monic (minpoly.dvd K a root)
    (by rw [deg, adjoin.finrank ia])).symm

/-- A polynomial with leading coefficient `1` that is irreducible and vanishes at `a` is the minimal
polynomial. -/
theorem by_irreducible {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L}
    {p : K[X]} (monic : p.Monic) (irr : Irreducible p) (root : aeval a p = 0) : minpoly K a = p :=
  (minpoly.eq_of_irreducible_of_monic irr root monic).symm

/-- In degree `2` or `3`, a polynomial without a root is irreducible. -/
theorem no_root_irreducible {K : Type u} [Field K] (p : K[X])
    (deg : p.natDegree = 2 ∨ p.natDegree = 3) (h : ∀ x : K, eval x p ≠ 0) : Irreducible p := by
  have p0 : p ≠ 0 := by rintro rfl; simp at deg
  refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_
  exact Multiset.eq_zero_of_forall_notMem fun x hx => h x ((mem_roots p0).1 hx)

/-- If `a` satisfies no equation `ua + v = 0` with `u`, `v` in `K`, except `u = v = 0`, then a quadratic
polynomial with leading coefficient `1` that vanishes at `a` is the shortest. -/
theorem quadratic {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A] {a : A} {p : K[X]}
    (monic : p.Monic) (deg : p.natDegree = 2) (root : aeval a p = 0)
    (h : ∀ x y : K, x • a + y • (1 : A) = 0 → x = 0 ∧ y = 0) : minpoly K a = p := by
  refine (minpoly.unique' K a monic root fun q hq => ?_).symm
  rw [degree_eq_natDegree monic.ne_zero, deg] at hq
  by_cases hr : aeval a q = 0
  · left
    have e := eq_X_add_C_of_degree_le_one (Order.le_of_lt_succ hq : q.degree ≤ 1)
    rw [e] at hr
    obtain ⟨h1, h0⟩ := h (q.coeff 1) (q.coeff 0) (by simpa [Algebra.smul_def] using hr)
    rw [e, h1, h0]
    simp
  · exact Or.inr hr

theorem golden_irreducible : Irreducible (X ^ 2 - X - 1 : ℚ[X]) := by
  refine no_root_irreducible _ (Or.inl (by compute_degree!)) fun x hx => ?_
  have five : ¬IsSquare (5 : ℚ) := by norm_num
  simp only [eval_sub, eval_pow, eval_X, eval_one] at hx
  exact five ⟨2 * x - 1, by linear_combination -4 * hx⟩

theorem golden {x : ℝ} (hx : x ^ 2 - x - 1 = 0) : minpoly ℚ x = X ^ 2 - X - 1 :=
  by_irreducible (by monicity!) golden_irreducible (by simpa using hx)

/-! ### The riddle -/

/-- If `a² = a + 1` for a real number `a`, then `a³ = 2a + 1`, `a⁴ = 3a + 2`, `a⁵ = 5a + 3` and
`1/a = a - 1`. The real numbers `b` with `b³ = 2b² - 1` are `1` and the roots of `X² - X - 1`, because
`X³ - 2X² + 1 = (X - 1)(X² - X - 1)`. There are exactly two such roots, both different from `1`, and
they are roots of the same polynomials over `ℚ`. -/
theorem riddle :
    (∀ a : ℝ, a ^ 2 = a + 1 →
      a ^ 3 = 2 * a + 1 ∧ a ^ 4 = 3 * a + 2 ∧ a ^ 5 = 5 * a + 3 ∧ 1 / a = a - 1) ∧
    (X ^ 3 - 2 * X ^ 2 + 1 : ℚ[X]) = (X - 1) * (X ^ 2 - X - 1) ∧
    (∀ b : ℝ, b ^ 3 = 2 * b ^ 2 - 1 ↔ b = 1 ∨ b ^ 2 - b - 1 = 0) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 1 ∧ y ≠ 1 ∧ ∀ b : ℝ, b ^ 2 - b - 1 = 0 ↔ b = x ∨ b = y) ∧
    (∀ x y : ℝ, x ^ 2 - x - 1 = 0 → y ^ 2 - y - 1 = 0 →
      ∀ f : ℚ[X], aeval x f = 0 ↔ aeval y f = 0) := by
  refine ⟨fun a h => ⟨?_, ?_, ?_, ?_⟩, by ring, fun b => ?_, ?_, fun x y hx hy f => ?_⟩
  · linear_combination (a + 1) * h
  · linear_combination (a ^ 2 + a + 2) * h
  · linear_combination (a ^ 3 + a ^ 2 + 2 * a + 3) * h
  · have a0 : a ≠ 0 := by rintro rfl; norm_num at h
    rw [div_eq_iff a0]
    linear_combination -h
  · rw [← sub_eq_zero (a := b) (b := 1), ← mul_eq_zero]
    constructor <;> intro h <;> linear_combination h
  · have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have p5 : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    refine ⟨(1 + √5) / 2, (1 - √5) / 2, fun h => by linarith, fun h => ?_, fun h => ?_, fun b => ?_⟩
    · nlinarith
    · nlinarith
    · rw [← sub_eq_zero (a := b) (b := (1 + √5) / 2), ← sub_eq_zero (a := b) (b := (1 - √5) / 2),
        ← mul_eq_zero]
      constructor <;> intro h
      · linear_combination h - h5 / 4
      · linear_combination h + h5 / 4
  · rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, golden hx, golden hy]

/-! ### The table of minimal polynomials -/

theorem C_nat (K : Type u) [Field K] (n : ℕ) [n.AtLeastTwo] :
    C ((OfNat.ofNat n : ℕ) : K) = (OfNat.ofNat n : K[X]) := by
  rw [map_natCast, Nat.cast_ofNat]

theorem root_minpoly {F : Type u} [Field F] [Algebra ℚ F] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    {x : F} (hx : x ^ n = p) : minpoly ℚ x = X ^ n - C (p : ℚ) :=
  by_irreducible (monic_X_pow_sub_C _ hn) (FalseFinite.irreducible_X_pow_sub hp hn) (by simp [hx])

/-- `ℚ(√2 + √3) = ℚ(√2, √3)`. -/
theorem sum_field : ℚ⟮√2 + √(3 : ℝ)⟯ = ℚ⟮√2, √(3 : ℝ)⟯ := by
  have h2 := FourNumbers.sq2
  have h3 := FourNumbers.sq3
  have pos : 0 < √2 + √(3 : ℝ) := by positivity
  have inv : (√2 + √(3 : ℝ))⁻¹ = √3 - √2 := by
    rw [inv_eq_one_div, div_eq_iff pos.ne']
    linear_combination h2 - h3
  have ms : √2 + √(3 : ℝ) ∈ ℚ⟮√2 + √(3 : ℝ)⟯ := mem_adjoin_simple_self ℚ _
  have mi := inv_mem ms
  rw [inv] at mi
  refine le_antisymm (adjoin_simple_le_iff.2 (add_mem (subset_adjoin ℚ _ (by simp))
    (subset_adjoin ℚ _ (by simp)))) (adjoin_le_iff.2 ?_)
  rintro x (rfl | rfl)
  · change √2 ∈ ℚ⟮√2 + √(3 : ℝ)⟯
    convert div_mem (sub_mem ms mi) (ofNat_mem _ 2) using 1
    ring
  · change √3 ∈ ℚ⟮√2 + √(3 : ℝ)⟯
    convert div_mem (add_mem ms mi) (ofNat_mem _ 2) using 1
    ring

theorem sum_minpoly : minpoly ℚ (√2 + √(3 : ℝ)) = X ^ 4 - 10 * X ^ 2 + 1 := by
  have h2 := FourNumbers.sq2
  have h3 := FourNumbers.sq3
  refine by_degree (by monicity!) ?_ ?_
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination (√2 ^ 2 + 4 * √2 * √3 + 6 * √3 ^ 2 - 8) * h2 +
      (√3 ^ 2 + 4 * √2 * √3 + 5) * h3
  · rw [sum_field]
    obtain ⟨b, -⟩ := FourNumbers.basis
    refine Eq.trans ?_ ((finrank_eq_card_basis b).trans (Fintype.card_fin 4)).symm
    compute_degree!

theorem I_minpoly (K : Type) [Field K] [Algebra K ℂ] (h : ∀ x : K, x ^ 2 + 1 ≠ 0) :
    minpoly K Complex.I = X ^ 2 + 1 :=
  by_irreducible (by monicity!)
    (no_root_irreducible _ (Or.inl (by compute_degree!)) fun x hx => h x (by simpa using hx))
    (by simp)

/-- The minimal polynomials of the table: `√2` over `ℚ` and over `ℝ`; `i` over `ℚ` and over `ℝ`; the
real cube root of `2` over `ℚ`; `√2 + √3` over `ℚ`; `ω = e^(2πi/3)` over `ℚ`, where `X³ - 1` vanishes at
`ω` but is not the minimal polynomial; and an element `c` of any field `K` over `K`. -/
theorem table :
    minpoly ℚ (√2 : ℝ) = X ^ 2 - 2 ∧
    minpoly ℝ (√2 : ℝ) = X - C √2 ∧
    minpoly ℚ Complex.I = X ^ 2 + 1 ∧ minpoly ℝ Complex.I = X ^ 2 + 1 ∧
    (∀ s : ℝ, s ^ 3 = 2 → minpoly ℚ s = X ^ 3 - 2) ∧
    minpoly ℚ (√2 + √(3 : ℝ)) = X ^ 4 - 10 * X ^ 2 + 1 ∧
    (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / 3)) = X ^ 2 + X + 1 ∧
      aeval (Complex.exp (2 * Real.pi * Complex.I / 3)) (X ^ 3 - 1 : ℚ[X]) = 0 ∧
      minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / 3)) ≠ X ^ 3 - 1) ∧
    (∀ (K : Type u) [Field K] (c : K), minpoly K c = X - C c) := by
  have prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have om : minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / 3)) = X ^ 2 + X + 1 := by
    rw [← cyclotomic_eq_minpoly_rat prim (by norm_num), cyclotomic_three]
  refine ⟨C_nat ℚ 2 ▸ root_minpoly Nat.prime_two two_ne_zero (x := √(2 : ℝ)) (by simp),
    minpoly.eq_X_sub_C _ _, I_minpoly ℚ fun x => by positivity, I_minpoly ℝ fun x => by positivity,
    fun s hs => C_nat ℚ 2 ▸ root_minpoly Nat.prime_two three_ne_zero (x := s) (by simpa using hs),
    sum_minpoly, ⟨om, by simp [prim.pow_eq_one], ?_⟩, fun K _ c => minpoly.eq_X_sub_C _ _⟩
  rw [om]
  intro h
  have := congrArg natDegree h
  rw [show (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 by compute_degree!,
    show (X ^ 3 - 1 : ℚ[X]).natDegree = 3 by compute_degree!] at this
  omega

/-! ### Remainders decide -/

/-- Let `p` be the minimal polynomial of `a` over `K`. Then `f(a) = g(a)` exactly when `f` and `g` leave
the same remainder on division by `p`. The remainder `f %ₘ p` has a smaller degree than `p`, it differs
from `f` by a multiple of `p`, and its value at `a` is `f(a)`. -/
theorem remainders (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L)
    (ha : IsIntegral K a) (f g : K[X]) :
    (aeval a f = aeval a g ↔ f %ₘ minpoly K a = g %ₘ minpoly K a) ∧
    f = (f /ₘ minpoly K a) * minpoly K a + f %ₘ minpoly K a ∧
    (f %ₘ minpoly K a).degree < (minpoly K a).degree ∧
    aeval a f = aeval a (f %ₘ minpoly K a) := by
  have monic := minpoly.monic ha
  refine ⟨?_, ?_, degree_modByMonic_lt _ monic, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, ← minpoly.dvd_iff, ← modByMonic_eq_zero_iff_dvd monic,
      sub_modByMonic, sub_eq_zero]
  · rw [mul_comm, add_comm]
    exact (modByMonic_add_div f (minpoly K a)).symm
  · exact (aeval_modByMonic_eq_self_of_root (minpoly.aeval K a)).symm

/-! ### The tests -/

theorem four_split : (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2) := by ring

/-- A polynomial of degree `2` or `3` over any field `K` without a root in `K` is irreducible. `X⁵ - 2` is
irreducible over `ℚ`. And `X⁴ + 4` has no real root, but it is `(X² + 2X + 2)(X² - 2X + 2)`, so it is not
irreducible over `ℚ`. -/
theorem tests :
    (∀ (K : Type u) [Field K] (p : K[X]), p.natDegree = 2 ∨ p.natDegree = 3 →
      (∀ x : K, eval x p ≠ 0) → Irreducible p) ∧
    Irreducible (X ^ 5 - 2 : ℚ[X]) ∧
    (∀ x : ℝ, x ^ 4 + 4 ≠ 0) ∧
    (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2) ∧
    ¬Irreducible (X ^ 4 + 4 : ℚ[X]) := by
  refine ⟨fun K _ p => no_root_irreducible p,
    C_nat ℚ 2 ▸ FalseFinite.irreducible_X_pow_sub Nat.prime_two (n := 5) (by norm_num),
    fun x => by positivity, four_split, fun h => ?_⟩
  rcases h.isUnit_or_isUnit four_split with h | h
  · have := natDegree_eq_zero_of_isUnit h
    rw [show (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 by compute_degree!] at this
    omega
  · have := natDegree_eq_zero_of_isUnit h
    rw [show (X ^ 2 - 2 * X + 2 : ℚ[X]).natDegree = 2 by compute_degree!] at this
    omega

/-! ### A matrix -/

/-- Let `a` be the diagonal matrix with the entries `1` and `2` over any field `K`. (In a field `1` and `2`
are always different.) Then `(a - 1)(a - 2) = 0`, neither factor is `0`, and the shortest polynomial with
leading coefficient `1` that vanishes at `a` is `(X - 1)(X - 2)`, which is not irreducible. -/
theorem matrix (K : Type u) [Field K] :
    (1 : K) ≠ 2 ∧
    ((!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) K) - 1) * (!![1, 0; 0, 2] - 2) = 0 ∧
    (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) K) - 1 ≠ 0 ∧
    (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) K) - 2 ≠ 0 ∧
    minpoly K (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) K) = (X - 1) * (X - 2) ∧
    ¬Irreducible ((X - 1) * (X - 2) : K[X]) := by
  have two : (2 : Matrix (Fin 2) (Fin 2) K) = !![2, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]
  have zero : ((!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) K) - 1) * (!![1, 0; 0, 2] - 2) = 0 := by
    rw [two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have ne : (1 : K) ≠ 2 := fun h => one_ne_zero (α := K) (by linear_combination -h)
  have d1 : (X - 1 : K[X]).natDegree = 1 := by compute_degree!
  have d2 : (X - 2 : K[X]).natDegree = 1 := by compute_degree!
  have m1 : (X - 1 : K[X]).Monic := by monicity!
  have m2 : (X - 2 : K[X]).Monic := by monicity!
  refine ⟨ne, zero, fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 1) 1
    simp at this
    exact ne (by linear_combination -this)
  · rw [two] at h
    have := congrFun (congrFun h 0) 0
    simp at this
    exact ne (by linear_combination this)
  · refine quadratic (m1.mul m2) (by rw [m1.natDegree_mul m2, d1, d2])
      (by simpa only [map_mul, map_sub, aeval_X, map_one, map_ofNat] using zero) ?_
    intro x y h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp at h0 h1
    have x0 : x = 0 := by linear_combination h1 - h0
    exact ⟨x0, by linear_combination h0 - x0⟩
  · rcases h.isUnit_or_isUnit rfl with h | h
    · have := natDegree_eq_zero_of_isUnit h
      omega
    · have := natDegree_eq_zero_of_isUnit h
      omega

/-! ### What irreducible means for what one can calculate -/

/-- Let `K` be a field and `A` a ring with `1 ≠ 0` that is an algebra over `K`; `A` need not be
commutative. Let `a` be in `A`, and let some polynomial over `K`, not `0`, vanish at `a`. Then there is a
`p` with leading coefficient `1` and of least degree among these polynomials. For each such `p`: the
polynomials that vanish at `a` are the multiples of `p`; and the ring `K[a]`, whose elements are the
`f(a)`, is a field exactly when `p` is irreducible. -/
theorem field_or_not (K : Type u) (A : Type v) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    (a : A) (ha : ∃ f : K[X], f ≠ 0 ∧ aeval a f = 0) :
    (∃ p : K[X], p.Monic ∧ aeval a p = 0 ∧
      ∀ f : K[X], f ≠ 0 → aeval a f = 0 → p.natDegree ≤ f.natDegree) ∧
    ∀ p : K[X], p.Monic → aeval a p = 0 →
      (∀ f : K[X], f ≠ 0 → aeval a f = 0 → p.natDegree ≤ f.natDegree) →
      (∀ f : K[X], aeval a f = 0 ↔ p ∣ f) ∧
      (∀ x : A, x ∈ Algebra.adjoin K {a} ↔ ∃ f : K[X], aeval a f = x) ∧
      (IsField (Algebra.adjoin K {a}) ↔ Irreducible p) := by
  have int : IsIntegral K a := isAlgebraic_iff_isIntegral.1 ha
  have least (f : K[X]) (f0 : f ≠ 0) (hf : aeval a f = 0) :
      (minpoly K a).natDegree ≤ f.natDegree := natDegree_le_of_dvd (minpoly.dvd K a hf) f0
  refine ⟨⟨_, minpoly.monic int, minpoly.aeval K a, least⟩, fun p monic root hp => ?_⟩
  have e : minpoly K a = p := (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) monic
    (minpoly.dvd K a root) (hp _ (minpoly.ne_zero int) (minpoly.aeval K a))).symm
  have mult (f : K[X]) : aeval a f = 0 ↔ p ∣ f := by rw [← e, minpoly.dvd_iff]
  have mem (x : A) : x ∈ Algebra.adjoin K {a} ↔ ∃ f : K[X], aeval a f = x := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  refine ⟨mult, mem, fun h => ?_, fun irr => ?_⟩
  · refine ⟨fun hu => ?_, fun g k hgk => ?_⟩
    · exact one_ne_zero (α := A) (by simpa using (mult 1).2 hu.dvd)
    · have g0 : g ≠ 0 := by rintro rfl; exact monic.ne_zero (by simpa using hgk)
      have k0 : k ≠ 0 := by rintro rfl; exact monic.ne_zero (by simpa using hgk)
      have deg : p.natDegree = g.natDegree + k.natDegree := by rw [hgk, natDegree_mul g0 k0]
      let := h.toField
      have prod : (⟨aeval a g, (mem _).2 ⟨g, rfl⟩⟩ : Algebra.adjoin K {a}) *
          ⟨aeval a k, (mem _).2 ⟨k, rfl⟩⟩ = 0 := Subtype.ext (by
        change aeval a g * aeval a k = 0
        rw [← map_mul, ← hgk, root])
      rcases mul_eq_zero.1 prod with h0 | h0
      · have := hp g g0 (congrArg Subtype.val h0)
        exact Or.inr (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree k0]; norm_cast; omega))
      · have := hp k k0 (congrArg Subtype.val h0)
        exact Or.inl (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree g0]; norm_cast; omega))
  · refine ⟨⟨0, 1, fun h => one_ne_zero (α := A) (congrArg Subtype.val h).symm⟩, ?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨f, rfl⟩ := (mem x).1 hx
      obtain ⟨g, rfl⟩ := (mem y).1 hy
      refine Subtype.ext ?_
      change aeval a f * aeval a g = aeval a g * aeval a f
      rw [← map_mul, ← map_mul, mul_comm]
    · rintro ⟨x, hx⟩ x0
      obtain ⟨f, rfl⟩ := (mem x).1 hx
      have nd : ¬p ∣ f := fun h => x0 (Subtype.ext ((mult f).2 h))
      obtain ⟨r, s, hrs⟩ := irr.coprime_iff_not_dvd.2 nd
      refine ⟨⟨aeval a s, (mem _).2 ⟨s, rfl⟩⟩, Subtype.ext ?_⟩
      change aeval a f * aeval a s = 1
      have := congrArg (aeval a) hrs
      rw [map_add, map_mul, root, mul_zero, zero_add, mul_comm, map_mul, map_one] at this
      exact this

/-! ### The table of changes -/

/-- Three rows. Let `a` be an element of a ring over the field `K`, and `p` its minimal polynomial. The
polynomials over `K`, not `0`, that vanish at `a` and have the least degree are the `c · p` with `c ≠ 0` in
`K`. The minimal polynomial of the real cube root `s` of `2` over `ℝ` is `X - s`, and over `ℝ` the polynomial
`X³ - 2` is not irreducible. If only `0` vanishes at `a`, then `f(a) = g(a)` only if `f = g`. -/
theorem changes :
    (∀ (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] (a : A), IsIntegral K a →
      ∀ f : K[X], (f ≠ 0 ∧ aeval a f = 0 ∧
        ∀ g : K[X], g ≠ 0 → aeval a g = 0 → f.natDegree ≤ g.natDegree) ↔
        ∃ c : K, c ≠ 0 ∧ f = C c * minpoly K a) ∧
    (∀ s : ℝ, s ^ 3 = 2 → minpoly ℝ s = X - C s ∧ ¬Irreducible (X ^ 3 - 2 : ℝ[X])) ∧
    (∀ (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] (a : A),
      (∀ f : K[X], aeval a f = 0 → f = 0) → ∀ f g : K[X], aeval a f = aeval a g → f = g) := by
  refine ⟨fun K A _ _ _ a ha f => ⟨?_, ?_⟩, fun s hs => ⟨minpoly.eq_X_sub_C _ _, fun h => ?_⟩,
    fun K A _ _ _ a h f g hfg => sub_eq_zero.1 (h _ (by rw [map_sub, hfg, sub_self]))⟩
  · rintro ⟨f0, root, least⟩
    obtain ⟨q, hq⟩ := minpoly.dvd K a root
    have m0 := minpoly.ne_zero ha
    have q0 : q ≠ 0 := by rintro rfl; exact f0 (by simpa using hq)
    have := least _ m0 (minpoly.aeval K a)
    rw [hq, natDegree_mul m0 q0] at this
    have e := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
    refine ⟨q.coeff 0, fun h => q0 (by rw [e, h, C_0]), ?_⟩
    rw [← e, hq, mul_comm]
  · rintro ⟨c, c0, rfl⟩
    refine ⟨mul_ne_zero (C_ne_zero.2 c0) (minpoly.ne_zero ha), by simp, fun g g0 hg => ?_⟩
    rw [natDegree_C_mul c0]
    exact natDegree_le_of_dvd (minpoly.dvd K a hg) g0
  · have e := by_irreducible (K := ℝ) (a := s) (by monicity!) h (by simp [hs])
    have := congrArg natDegree ((minpoly.eq_X_sub_C ℝ s).symm.trans e)
    rw [natDegree_X_sub_C, show (X ^ 3 - 2 : ℝ[X]).natDegree = 3 by compute_degree!] at this
    omega

/-! ### The equation of the inverse -/

/-- Let `a ≠ 0` have the minimal polynomial `Xⁿ + c₍ₙ₋₁₎Xⁿ⁻¹ + … + c₀` over `K`. Then `c₀ ≠ 0`, and the
minimal polynomial of `1/a` is `Xⁿ + (c₁/c₀)Xⁿ⁻¹ + … + (c₍ₙ₋₁₎/c₀)X + 1/c₀`: the coefficient of `Xⁿ⁻ⁱ` is
`cᵢ/c₀` for `0 < i < n`. -/
theorem reverse (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L) (ha : a ≠ 0)
    (n : ℕ) (c : ℕ → K) (h : minpoly K a = X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i) :
    c 0 ≠ 0 ∧
    minpoly K a⁻¹ = X ^ n + ∑ i ∈ Finset.Ico 1 n, C (c i / c 0) * X ^ (n - i) + C (1 / c 0) := by
  obtain _ | m := n
  · exact absurd (by simpa using h) (minpoly.ne_one K a)
  have low : (∑ i ∈ Finset.range (m + 1), C (c i) * X ^ i : K[X]).degree < (m + 1 : ℕ) := by
    refine mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  have monic := monic_X_pow_add low
  rw [← h] at monic
  have ia : IsIntegral K a := ⟨_, monic, minpoly.aeval K a⟩
  have deg : (minpoly K a).natDegree = m + 1 := by
    rw [h, natDegree_eq_of_degree_eq_some]
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have c0 : c 0 ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero ia ha
    rw [h] at this
    simpa [Polynomial.finsetSum_coeff, coeff_X_pow, Finset.sum_range_succ'] using this
  refine ⟨c0, ?_⟩
  have low' : (∑ i ∈ Finset.Ico 1 (m + 1), C (c i / c 0) * X ^ (m + 1 - i) + C (1 / c 0) : K[X]).degree
      < (m + 1 : ℕ) := by
    refine mem_degreeLT.1 (Submodule.add_mem _ (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 ?_)
      (mem_degreeLT.2 (degree_C_le.trans_lt (by exact_mod_cast m.succ_pos))))
    have := Finset.mem_Ico.1 hi
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : m + 1 - i < m + 1))
  have same : K⟮a⁻¹⟯ = K⟮a⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K a)))
      (adjoin_simple_le_iff.2 ?_)
    simpa using inv_mem (mem_adjoin_simple_self K a⁻¹)
  rw [add_assoc]
  refine by_degree (monic_X_pow_add low') ?_ ?_
  · have root := minpoly.aeval K a
    rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot m.succ_pos] at root
    simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, pow_zero, mul_one] at root ⊢
    have c0' : algebraMap K L (c 0) ≠ 0 := by simpa using c0
    refine (mul_eq_zero_iff_left (mul_ne_zero c0' (pow_ne_zero (m + 1) ha))).1 ?_
    rw [← root, mul_add, mul_add, Finset.mul_sum]
    have t1 : algebraMap K L (c 0) * a ^ (m + 1) * a⁻¹ ^ (m + 1) = algebraMap K L (c 0) := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]
    have t2 : algebraMap K L (c 0) * a ^ (m + 1) * algebraMap K L (1 / c 0) = a ^ (m + 1) := by
      rw [map_div₀, map_one]
      field_simp
    have t3 : ∀ i ∈ Finset.Ico 1 (m + 1), algebraMap K L (c 0) * a ^ (m + 1) *
        (algebraMap K L (c i / c 0) * a⁻¹ ^ (m + 1 - i)) = algebraMap K L (c i) * a ^ i := by
      intro i hi
      have hi := Finset.mem_Ico.1 hi
      have e : a ^ (m + 1) = a ^ i * a ^ (m + 1 - i) := by rw [← pow_add]; congr 1; omega
      have o : a ^ (m + 1 - i) * a⁻¹ ^ (m + 1 - i) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
      have q : algebraMap K L (c 0) * algebraMap K L (c i / c 0) = algebraMap K L (c i) := by
        rw [← map_mul, mul_div_cancel₀ _ c0]
      rw [e, ← q]
      linear_combination algebraMap K L (c 0) * algebraMap K L (c i / c 0) * a ^ i * o
    rw [t1, t2, Finset.sum_congr rfl t3]
    ring
  · rw [same, adjoin.finrank ia, deg, natDegree_eq_of_degree_eq_some]
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

end

end Arche.Drills.Claims.ShortestEquation
