import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/basis.yaml` assert. -/

namespace Arche.Drills.Claims.Bases

open Polynomial

/-! ### The right basis for a question -/

/-- The space of the polynomials of degree at most `3` with rational coefficients, with `0` among them. -/
abbrev Cubics : Type := degreeLE ℚ 3

theorem mem_cubics {p : ℚ[X]} (h : p.natDegree ≤ 3) : p ∈ degreeLE ℚ 3 :=
  mem_degreeLE.2 (natDegree_le_iff_degree_le.1 h)

/-- A polynomial of degree at most `3`, written with its four coefficients. -/
theorem cubic_form (p : Cubics) : ∃ a b c d : ℚ,
    (p : ℚ[X]) = C a + C b * X + C c * X ^ 2 + C d * X ^ 3 := by
  have h : (p : ℚ[X]).natDegree < 4 :=
    Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 p.2))
  refine ⟨(p : ℚ[X]).coeff 0, (p : ℚ[X]).coeff 1, (p : ℚ[X]).coeff 2, (p : ℚ[X]).coeff 3,
    (as_sum_range_C_mul_X_pow' (p : ℚ[X]) h).trans ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]

/-- Let four linear maps to the numbers be given that are together injective on `Cubics`, and four
polynomials on which they have the values `1` and `0` of the identity matrix. Then the polynomials are a
basis, and the linear maps give the coordinates. -/
theorem basis_of_coordinates (φ : ℚ[X] →ₗ[ℚ] (Fin 4 → ℚ)) (b : Fin 4 → ℚ[X])
    (hb : ∀ i, (b i).natDegree ≤ 3) (hφ : ∀ i, φ (b i) = Pi.single i 1)
    (inj : ∀ p : Cubics, φ p = 0 → p = 0) :
    ∃ B : Module.Basis (Fin 4) ℚ Cubics, (∀ i, (B i : ℚ[X]) = b i) ∧ ∀ p i, B.repr p i = φ p i := by
  let ψ : Cubics →ₗ[ℚ] (Fin 4 → ℚ) := φ.domRestrict _
  have hi : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 inj
  have hs : Function.Surjective ψ := fun c => by
    refine ⟨∑ i, c i • ⟨b i, mem_cubics (hb i)⟩, ?_⟩
    rw [map_sum]
    have : ∀ i, ψ (c i • ⟨b i, mem_cubics (hb i)⟩) = c i • Pi.single i 1 := fun i => by
      rw [map_smul]
      exact congrArg _ (hφ i)
    simp only [this]
    exact (pi_eq_sum_univ' c).symm
  let e := LinearEquiv.ofBijective ψ ⟨hi, hs⟩
  refine ⟨Module.Basis.ofEquivFun e, fun i => ?_, fun p i => rfl⟩
  have : (Module.Basis.ofEquivFun e) i = ⟨b i, mem_cubics (hb i)⟩ := by
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
    exact (hφ i).symm
  rw [this]

/-- The polynomials `1`, `x`, `x(x-1)/2`, `x(x-1)(x-2)/6` of the note. -/
noncomputable def binomials : Fin 4 → ℚ[X] :=
  ![1, X, C (1 / 2) * (X * (X - 1)), C (1 / 6) * (X * (X - 1) * (X - 2))]

/-- The first number, and the first members of the rows of differences, for the values at `0, 1, 2, 3`. -/
noncomputable def differences : ℚ[X] →ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearMap.pi ![leval 0, leval 1 - leval 0, leval 2 - (2 : ℚ) • leval 1 + leval 0,
    leval 3 - (3 : ℚ) • leval 2 + (3 : ℚ) • leval 1 - leval 0]

theorem two_dvd (k : ℤ) : ∃ m : ℤ, k * (k - 1) = 2 * m :=
  (Int.even_mul_pred_self k).two_dvd

theorem six_dvd (k : ℤ) : ∃ m : ℤ, k * (k - 1) * (k - 2) = 6 * m := by
  have h : ∀ a : ZMod 6, a * (a - 1) * (a - 2) = 0 := by decide
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 ?_
  push_cast
  exact h k

theorem choose_three (n : ℕ) : (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 2, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

/-- Assignment `good-names`, its note. The polynomials `1`, `x`, `x(x-1)/2`, `x(x-1)(x-2)/6` are a basis of
the space of the polynomials of degree at most `3` over the rational numbers. In this basis:
`x ^ 3` has the coordinates `0, 1, 6, 6`.
A polynomial has whole values at all whole numbers, negative ones too, if and only if its four coordinates
are whole numbers. It makes no difference if one asks this only for the numbers `0, 1, 2, …`.
If the coordinates of `p` are `c₀, c₁, c₂, c₃`, then `p(1) + … + p(n)` is
`c₀ n + c₁ (n+1 choose 2) + c₂ (n+1 choose 3) + c₃ (n+1 choose 4)`. So the basis is good for the last two
questions of the first part. -/
theorem binomial_basis :
    ∃ B : Module.Basis (Fin 4) ℚ Cubics,
      (∀ i, (B i : ℚ[X]) =
        (![1, X, C (1 / 2) * (X * (X - 1)), C (1 / 6) * (X * (X - 1) * (X - 2))] : Fin 4 → ℚ[X]) i) ∧
      (∀ p : Cubics, (p : ℚ[X]) = X ^ 3 → ⇑(B.repr p) = ![0, 1, 6, 6]) ∧
      (∀ p : Cubics, (∀ k : ℤ, ∃ m : ℤ, (p : ℚ[X]).eval (k : ℚ) = m) ↔
        ∀ i, ∃ m : ℤ, B.repr p i = m) ∧
      (∀ p : Cubics, (∀ k : ℕ, ∃ m : ℤ, (p : ℚ[X]).eval (k : ℚ) = m) ↔
        ∀ i, ∃ m : ℤ, B.repr p i = m) ∧
      ∀ (p : Cubics) (n : ℕ), ∑ j ∈ Finset.Icc 1 n, (p : ℚ[X]).eval (j : ℚ) =
        B.repr p 0 * n + B.repr p 1 * (n + 1).choose 2 + B.repr p 2 * (n + 1).choose 3 +
          B.repr p 3 * (n + 1).choose 4 := by
  obtain ⟨B, hB, hr⟩ := basis_of_coordinates differences binomials
    (fun i => by
      fin_cases i <;> simp only [binomials] <;> simp <;> compute_degree!)
    (fun i => by
      ext j
      fin_cases i <;> fin_cases j <;> simp [binomials, differences] <;> norm_num)
    (fun p hp => by
      obtain ⟨a, b, c, d, h⟩ := cubic_form p
      have h0 := congrFun hp 0
      have h1 := congrFun hp 1
      have h2 := congrFun hp 2
      have h3 := congrFun hp 3
      simp [differences, h] at h0 h1 h2 h3
      have hd : d = 0 := by linarith
      have hc : c = 0 := by linarith
      have hb : b = 0 := by linarith
      ext1
      rw [h, h0, hb, hc, hd]
      simp)
  -- the value of a polynomial, from its coordinates
  have val : ∀ (p : Cubics) (x : ℚ), (p : ℚ[X]).eval x = B.repr p 0 + B.repr p 1 * x +
      B.repr p 2 * (x * (x - 1) / 2) + B.repr p 3 * (x * (x - 1) * (x - 2) / 6) := by
    intro p x
    obtain ⟨a, b, c, d, h⟩ := cubic_form p
    simp only [hr]
    simp [differences, h]
    ring
  have back : ∀ p : Cubics, (∀ i, ∃ m : ℤ, B.repr p i = m) →
      ∀ k : ℤ, ∃ m : ℤ, (p : ℚ[X]).eval (k : ℚ) = m := by
    intro p h k
    obtain ⟨c0, h0⟩ := h 0
    obtain ⟨c1, h1⟩ := h 1
    obtain ⟨c2, h2⟩ := h 2
    obtain ⟨c3, h3⟩ := h 3
    obtain ⟨u, hu⟩ := two_dvd k
    obtain ⟨v, hv⟩ := six_dvd k
    have hu' : (k : ℚ) * (k - 1) = 2 * u := by exact_mod_cast hu
    have hv' : (k : ℚ) * (k - 1) * (k - 2) = 6 * v := by exact_mod_cast hv
    refine ⟨c0 + c1 * k + c2 * u + c3 * v, ?_⟩
    rw [val, h0, h1, h2, h3, hv', hu']
    push_cast
    ring
  have forth : ∀ p : Cubics, (∀ k : ℕ, ∃ m : ℤ, (p : ℚ[X]).eval (k : ℚ) = m) →
      ∀ i, ∃ m : ℤ, B.repr p i = m := by
    intro p h i
    obtain ⟨v0, h0⟩ := h 0
    obtain ⟨v1, h1⟩ := h 1
    obtain ⟨v2, h2⟩ := h 2
    obtain ⟨v3, h3⟩ := h 3
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
    rw [hr]
    fin_cases i
    · exact ⟨v0, by simp [differences, h0]⟩
    · exact ⟨v1 - v0, by simp [differences, h0, h1]⟩
    · exact ⟨v2 - 2 * v1 + v0, by simp [differences, h0, h1, h2]⟩
    · exact ⟨v3 - 3 * v2 + 3 * v1 - v0, by simp [differences, h0, h1, h2, h3]⟩
  refine ⟨B, hB, fun p hp => ?_, fun p => ⟨fun h => forth p fun k => h k, back p⟩,
    fun p => ⟨forth p, fun h k => back p h k⟩, fun p n => ?_⟩
  · ext i
    rw [hr, hp]
    fin_cases i <;> simp [differences] <;> norm_num
  · induction n with
    | zero => simp [show Nat.choose 1 3 = 0 from rfl, show Nat.choose 1 4 = 0 from rfl]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, val, Nat.choose_succ_succ' (n + 1) 1,
        Nat.choose_succ_succ' (n + 1) 2, Nat.choose_succ_succ' (n + 1) 3, Nat.choose_one_right]
      push_cast [choose_three, Nat.cast_choose_two]
      ring

/-- Assignment `good-names`, the first three questions of its first part. For each of them there is a basis
of the kind that is asked for. In the first the coordinates of `p` are the values at `0, 1, 2, 3`. In the
second, `(x - 5) ^ k / k!`, they are the value and the first three derivatives at `5`. For the third the
usual basis `1, x, x ^ 2, x ^ 3` is good: `p` is even exactly if the coordinates at `x` and `x ^ 3` are
`0`. -/
theorem other_bases :
    (∃ B : Module.Basis (Fin 4) ℚ Cubics, ∀ (p : Cubics) (i : Fin 4),
      B.repr p i = (p : ℚ[X]).eval ((i : ℕ) : ℚ)) ∧
    (∃ B : Module.Basis (Fin 4) ℚ Cubics,
      (∀ i : Fin 4, (B i : ℚ[X]) = C (1 / ((i : ℕ).factorial : ℚ)) * (X - 5) ^ (i : ℕ)) ∧
      ∀ (p : Cubics) (i : Fin 4), B.repr p i = (derivative^[i] (p : ℚ[X])).eval 5) ∧
    (∃ B : Module.Basis (Fin 4) ℚ Cubics, (∀ i : Fin 4, (B i : ℚ[X]) = X ^ (i : ℕ)) ∧
      ∀ p : Cubics, (∀ x : ℚ, (p : ℚ[X]).eval (-x) = (p : ℚ[X]).eval x) ↔
        B.repr p 1 = 0 ∧ B.repr p 3 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, -, hr⟩ := basis_of_coordinates
      (LinearMap.pi fun i : Fin 4 => leval ((i : ℕ) : ℚ))
      ![C (-1 / 6) * ((X - 1) * (X - 2) * (X - 3)), C (1 / 2) * (X * (X - 2) * (X - 3)),
        C (-1 / 2) * (X * (X - 1) * (X - 3)), C (1 / 6) * (X * (X - 1) * (X - 2))]
      (fun i => by fin_cases i <;> simp <;> compute_degree)
      (fun i => by
        ext j
        fin_cases i <;> fin_cases j <;> simp <;> norm_num)
      (fun p hp => by
        obtain ⟨a, b, c, d, h⟩ := cubic_form p
        have h0 := congrFun hp 0
        have h1 := congrFun hp 1
        have h2 := congrFun hp 2
        have h3 := congrFun hp 3
        simp [h] at h0 h1 h2 h3
        have hd : d = 0 := by linarith
        have hc : c = 0 := by linarith
        have hb : b = 0 := by linarith
        ext1
        rw [h, h0, hb, hc, hd]
        simp)
    exact ⟨B, fun p i => by rw [hr]; simp⟩
  · obtain ⟨B, hB, hr⟩ := basis_of_coordinates
      (LinearMap.pi fun i : Fin 4 => leval 5 ∘ₗ (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) ^ (i : ℕ))
      (fun i : Fin 4 => C (1 / ((i : ℕ).factorial : ℚ)) * (X - 5) ^ (i : ℕ))
      (fun i => by fin_cases i <;> simp <;> compute_degree <;> norm_num)
      (fun i => by
        ext j
        fin_cases i <;> fin_cases j <;>
          simp [pow_succ, Nat.factorial] <;> norm_num)
      (fun p hp => by
        obtain ⟨a, b, c, d, h⟩ := cubic_form p
        have h0 := congrFun hp 0
        have h1 := congrFun hp 1
        have h2 := congrFun hp 2
        have h3 := congrFun hp 3
        simp [h, pow_succ] at h0 h1 h2 h3
        have hd : d = 0 := h3.resolve_right (by norm_num)
        subst hd
        have hc : c = 0 := by linarith
        subst hc
        have hb : b = 0 := by linarith
        subst hb
        ext1
        rw [h]
        simpa using h0)
    exact ⟨B, hB, fun p i => by rw [hr]; simp [pow_apply_eq_iterate]⟩
  · obtain ⟨B, hB, hr⟩ := basis_of_coordinates
      (LinearMap.pi fun i : Fin 4 => lcoeff ℚ (i : ℕ)) (fun i : Fin 4 => X ^ (i : ℕ))
      (fun i => by rw [natDegree_X_pow]; omega)
      (fun i => by
        ext j
        simp [coeff_X_pow, Pi.single_apply, Fin.ext_iff])
      (fun p hp => by
        obtain ⟨a, b, c, d, h⟩ := cubic_form p
        have h0 := congrFun hp 0
        have h1 := congrFun hp 1
        have h2 := congrFun hp 2
        have h3 := congrFun hp 3
        simp [h, coeff_X, coeff_C] at h0 h1 h2 h3
        ext1
        rw [h, h0, h1, h2, h3]
        simp)
    refine ⟨B, hB, fun p => ?_⟩
    obtain ⟨a, b, c, d, h⟩ := cubic_form p
    have e1 : B.repr p 1 = b := by rw [hr]; simp [h, coeff_C]
    have e3 : B.repr p 3 = d := by rw [hr]; simp [h]
    rw [e1, e3, h]
    constructor
    · intro H
      have h1 := H 1
      have h2 := H 2
      simp at h1 h2
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ x
      simp

/-! ### Two bases of one grid -/

/-- The points of the grid that one reaches from `v` and `w`, if one may multiply by whole numbers, negative
ones too, and add. -/
def reach (v w : ℤ × ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {p | ∃ m n : ℤ, p = m • v + n • w}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by rw [add_smul, add_smul]; abel⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by rw [neg_smul, neg_smul, neg_add]⟩

theorem mem_reach {a b c d x y : ℤ} :
    (x, y) ∈ reach (a, b) (c, d) ↔ ∃ m n : ℤ, x = m * a + n * c ∧ y = m * b + n * d := by
  change (∃ m n : ℤ, (x, y) = m • (a, b) + n • (c, d)) ↔ _
  simp [Prod.ext_iff]

/-- Assignment `same-grid`, the rule of its second part. The pair `(a, b)`, `(c, d)` reaches every point of
the grid if and only if `ad - bc` is `1` or `-1`. And exactly then each point is reached in one way only,
that is, the pair is a basis of the grid in the sense of independent and spanning, with whole numbers as
scalars. -/
theorem grid_basis (a b c d : ℤ) :
    (reach (a, b) (c, d) = ⊤ ↔ a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    ((∀ p : ℤ × ℤ, ∃! m : ℤ × ℤ, p = m.1 • (a, b) + m.2 • (c, d)) ↔
      a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    ((∃ B : Module.Basis (Fin 2) ℤ (ℤ × ℤ), B 0 = (a, b) ∧ B 1 = (c, d)) ↔
      a * d - b * c = 1 ∨ a * d - b * c = -1) := by
  have only : (∀ x y : ℤ, (x, y) ∈ reach (a, b) (c, d)) →
      a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    intro h
    obtain ⟨p, q, h1, h2⟩ := mem_reach.1 (h 1 0)
    obtain ⟨r, s, h3, h4⟩ := mem_reach.1 (h 0 1)
    refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (p * s - q * r) ?_)
    calc (a * d - b * c) * (p * s - q * r)
        = (p * a + q * c) * (r * b + s * d) - (p * b + q * d) * (r * a + s * c) := by ring
      _ = 1 := by rw [← h1, ← h2, ← h3, ← h4]; ring
  have one : (a * d - b * c = 1 ∨ a * d - b * c = -1) →
      ∀ p : ℤ × ℤ, ∃! m : ℤ × ℤ, p = m.1 • (a, b) + m.2 • (c, d) := by
    rintro h ⟨x, y⟩
    have sq : (a * d - b * c) * (a * d - b * c) = 1 := by rcases h with h | h <;> rw [h] <;> rfl
    refine ⟨((a * d - b * c) * (x * d - y * c), (a * d - b * c) * (y * a - x * b)), ?_, ?_⟩
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
      constructor
      · linear_combination (-x) * sq
      · linear_combination (-y) * sq
    · rintro ⟨m, n⟩ hm
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      ext
      · change m = _
        linear_combination (-m) * sq
      · change n = _
        linear_combination (-n) * sq
  refine ⟨⟨fun h => only fun x y => h ▸ AddSubgroup.mem_top _, fun h => ?_⟩,
    ⟨fun h => only fun x y => ?_, one⟩, ⟨?_, fun h => ?_⟩⟩
  · refine (AddSubgroup.eq_top_iff' _).2 fun p => ?_
    obtain ⟨m, hm, -⟩ := one h p
    exact ⟨m.1, m.2, hm⟩
  · obtain ⟨m, hm, -⟩ := h (x, y)
    exact ⟨m.1, m.2, hm⟩
  · rintro ⟨B, h0, h1⟩
    refine only fun x y => ⟨B.repr (x, y) 0, B.repr (x, y) 1, ?_⟩
    rw [← h0, ← h1, ← Fin.sum_univ_two (fun i => B.repr (x, y) i • B i), B.sum_repr]
  · have li : LinearIndependent ℤ ![(a, b), (c, d)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have := (one h 0).unique (y₁ := (s, t)) (y₂ := (0, 0)) hst.symm (by simp)
      simpa using this
    have sp : ⊤ ≤ Submodule.span ℤ (Set.range ![(a, b), (c, d)]) := by
      intro p _
      obtain ⟨m, hm, -⟩ := one h p
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      exact ⟨m.1, m.2, hm.symm⟩
    exact ⟨Module.Basis.mk li sp, by simp, by simp⟩

/-- Assignment `same-grid`, its question and its note. The pair `(1, 0)`, `(0, 1)` and the pair `(2, 1)`,
`(1, 1)` reach every point with whole coordinates. The points `(2, 1)` and `(1, 2)` are independent, over the
real numbers and also with whole numbers as scalars. They do not reach `(1, 0)`. They reach `(x, y)` exactly
if `x + y` is a multiple of `3`. These points are a subgroup of index `3`. In each row, and in each column,
exactly one of any three neighbouring points is reached. -/
theorem grid_examples :
    reach (1, 0) (0, 1) = ⊤ ∧ reach (2, 1) (1, 1) = ⊤ ∧
    LinearIndependent ℝ ![((2, 1) : ℝ × ℝ), (1, 2)] ∧
    LinearIndependent ℤ ![((2, 1) : ℤ × ℤ), (1, 2)] ∧
    (1, 0) ∉ reach (2, 1) (1, 2) ∧
    (∀ x y : ℤ, (x, y) ∈ reach (2, 1) (1, 2) ↔ 3 ∣ x + y) ∧
    (reach (2, 1) (1, 2)).index = 3 ∧
    (∀ x y : ℤ, ∃! i : Fin 3, (x + (i : ℕ), y) ∈ reach (2, 1) (1, 2)) ∧
    ∀ x y : ℤ, ∃! i : Fin 3, (x, y + (i : ℕ)) ∈ reach (2, 1) (1, 2) := by
  have key : ∀ x y : ℤ, (x, y) ∈ reach (2, 1) (1, 2) ↔ 3 ∣ x + y := by
    intro x y
    rw [mem_reach]
    constructor
    · rintro ⟨m, n, rfl, rfl⟩
      exact ⟨m + n, by ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨x - k, 2 * k - x, by ring, by linarith⟩
  have three : ∀ s : ℤ, ∃! i : Fin 3, 3 ∣ s + (i : ℕ) := by
    intro s
    have : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases this with h | h | h
    · refine ⟨0, by simp; omega, fun j hj => ?_⟩
      ext; simp at hj ⊢; omega
    · refine ⟨2, by simp; omega, fun j hj => ?_⟩
      ext; simp at hj ⊢; omega
    · refine ⟨1, by simp; omega, fun j hj => ?_⟩
      ext; simp at hj ⊢; omega
  refine ⟨(grid_basis 1 0 0 1).1.2 (by norm_num), (grid_basis 2 1 1 1).1.2 (by norm_num), ?_, ?_,
    fun h => ?_, key, ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    constructor <;> linarith [h.1, h.2]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  · have := (key 1 0).1 h
    omega
  · let f : ℤ × ℤ →+ ZMod 3 :=
      (Int.castAddHom (ZMod 3)).comp (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)
    have hf : Function.Surjective f := fun z => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨(k, 0), by simp [f]⟩
    have hk : reach (2, 1) (1, 2) = f.ker := by
      ext ⟨x, y⟩
      rw [key, AddMonoidHom.mem_ker]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 3).symm
    rw [hk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hf]
    simp
  · simp only [key, add_right_comm x _ y]
    exact three (x + y)
  · simp only [key, ← add_assoc]
    exact three (x + y)

/-! ### Functions that respect something -/

/-- Assignment `respecting`, its second part and its note. The functions on the real numbers that respect
sums and products are exactly the zero function and the identity. These are two different functions, and
both are continuous, which was not assumed. -/
theorem sums_and_products :
    (∀ f : ℝ → ℝ, ((∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, f (x * y) = f x * f y) ↔
      f = (fun _ => 0) ∨ f = fun x => x) ∧
    {f : ℝ → ℝ | (∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, f (x * y) = f x * f y}.ncard = 2 ∧
    ∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → (∀ x y, f (x * y) = f x * f y) →
      Continuous f := by
  have key : ∀ f : ℝ → ℝ, ((∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, f (x * y) = f x * f y) ↔
      f = (fun _ => 0) ∨ f = fun x => x := by
    refine fun f => ⟨fun ⟨ha, hm⟩ => ?_, ?_⟩
    · have h1 : f 1 * (f 1 - 1) = 0 := by
        have := hm 1 1
        rw [mul_one] at this
        linarith
      rcases mul_eq_zero.1 h1 with h | h
      · left
        ext x
        rw [← mul_one x, hm, h, mul_zero]
      · right
        ext x
        let g : ℝ →+* ℝ :=
          { toFun := f
            map_one' := by linarith
            map_mul' := hm
            map_zero' := by have := ha 0 0; rw [add_zero] at this; linarith
            map_add' := ha }
        exact Real.ringHom_apply g x
    · rintro (rfl | rfl) <;> simp
  refine ⟨key, ?_, fun f ha hm => ?_⟩
  · have : {f : ℝ → ℝ | (∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, f (x * y) = f x * f y} =
        {(fun _ => 0), fun x => x} := by
      ext f
      exact key f
    rw [this, Set.ncard_pair]
    intro h
    exact zero_ne_one (congrFun h 1)
  · rcases (key f).1 ⟨ha, hm⟩ with rfl | rfl
    · exact continuous_const
    · exact continuous_id

/-- Assignment `respecting`, its first sentence. There are functions on the real numbers that respect sums
and do not have the form `c x`. And the graph of every such function comes as near as one likes to every
point of the plane: it is dense. This is the sense in which nobody can draw it. -/
theorem strange_functions :
    (∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧ ¬ ∃ c : ℝ, ∀ x, f x = c * x) ∧
    ∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → (¬ ∃ c : ℝ, ∀ x, f x = c * x) →
      Dense {p : ℝ × ℝ | p.2 = f p.1} := by
  constructor
  · have hli : LinearIndependent ℚ ![(1 : ℝ), √2] := by
      rw [LinearIndependent.pair_iff' one_ne_zero]
      intro r hr
      refine irrational_sqrt_two ⟨r, ?_⟩
      rw [← hr, Rat.smul_def, mul_one]
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr ℚ ![(1 : ℝ), 0])
    have key : ∀ i, g (![(1 : ℝ), √2] i) = ![(1 : ℝ), 0] i := fun i => by
      have h := LinearMap.congr_fun hg (Module.Basis.span hli i)
      rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
        Module.Basis.span_apply] at h
      exact h
    refine ⟨g, map_add g, ?_⟩
    rintro ⟨c, hc⟩
    have h1 : g 1 = 1 := key 0
    have h2 : g √2 = 0 := key 1
    rw [hc] at h1 h2
    have : c = 1 := by linarith
    rw [this, one_mul] at h2
    exact (Real.sqrt_pos.2 two_pos).ne' h2
  · intro f hf hn
    have rat : ∀ (r : ℚ) (x : ℝ), f (r * x) = r * f x := fun r x => by
      simpa [Rat.smul_def] using map_rat_smul (AddMonoidHom.mk' f hf) r x
    -- a number at which `f` differs from `f 1 * x`
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ f 1 * u := by
      by_contra h
      push Not at h
      exact hn ⟨f 1, h⟩
    have hD : f u - f 1 * u ≠ 0 := sub_ne_zero.2 hu
    -- the combinations of `(1, f 1)` and `(u, f u)` fill the plane, those with rational numbers lie on
    -- the graph
    let S : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + q.2 * u, q.1 * f 1 + q.2 * f u)
    have hS : Continuous S := by fun_prop
    have sur : Function.Surjective S := by
      rintro ⟨x, y⟩
      refine ⟨(x - (y - f 1 * x) / (f u - f 1 * u) * u, (y - f 1 * x) / (f u - f 1 * u)), ?_⟩
      ext
      · simp [S]
      · simp only [S]
        field_simp
        ring
    have dense : DenseRange (S ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      sur.denseRange.comp (Rat.denseRange_cast.prodMap Rat.denseRange_cast) hS
    refine dense.mono ?_
    rintro _ ⟨⟨r, s⟩, rfl⟩
    change (r : ℝ) * f 1 + s * f u = f (r + s * u)
    rw [hf, rat, ← rat r 1, mul_one]

end Arche.Drills.Claims.Bases
