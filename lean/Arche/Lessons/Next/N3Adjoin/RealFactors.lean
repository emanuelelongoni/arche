import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Real quadratics inside a real quartic

Certifies `x.fld.adjoin.real-factors.solution`.
-/

namespace Arche.Lessons.Next.N3Adjoin.RealFactors

open Polynomial IntermediateField
open scoped ComplexConjugate

/-! ### Step 1 -/

/-- The factorisation of (a). -/
theorem factors : (X ^ 4 + X ^ 2 + 2 * X + 6 : ℝ[X]) =
    (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 3) := by ring

/-- The equations between the coefficients of `(X² - yX + u)(X² + yX + v)`. -/
theorem compare {y u v : ℝ} (h : (X ^ 4 + X ^ 2 + 2 * X + 6 : ℝ[X]) =
    (X ^ 2 - C y * X + C u) * (X ^ 2 + C y * X + C v)) :
    u + v = 1 + y ^ 2 ∧ y * (u - v) = 2 ∧ u * v = 6 := by
  have e (x : ℝ) : x ^ 4 + x ^ 2 + 2 * x + 6 = (x ^ 2 - y * x + u) * (x ^ 2 + y * x + v) := by
    simpa using congrArg (eval x) h
  have h0 := e 0
  have h1 := e 1
  have h2 := e (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- How the factorisation is found: `z = y²` is a solution of `z³ + 2z² - 23z - 4 = 0`, `z = 4` is
one, and `y = -2` gives `u = 2` and `v = 3`. -/
theorem find : (∀ y u v : ℝ, u + v = 1 + y ^ 2 → y * (u - v) = 2 → u * v = 6 →
      24 = (1 + y ^ 2) ^ 2 - 4 / y ^ 2 ∧
      (y ^ 2) ^ 3 + 2 * (y ^ 2) ^ 2 - 23 * y ^ 2 - 4 = 0) ∧
    (4 : ℝ) ^ 3 + 2 * 4 ^ 2 - 23 * 4 - 4 = 0 ∧
    ∀ u v : ℝ, u + v = 1 + (-2) ^ 2 → (-2) * (u - v) = 2 → u = 2 ∧ v = 3 := by
  refine ⟨fun y u v h1 h2 h3 => ?_, by norm_num, fun u v h1 h2 => ⟨by linarith, by linarith⟩⟩
  have hy : y ≠ 0 := by rintro rfl; norm_num at h2
  have h4 : 24 = (1 + y ^ 2) ^ 2 - 4 / y ^ 2 := by
    have h5 : u - v = 2 / y := by field_simp; linarith
    have h6 : (4 : ℝ) / y ^ 2 = (u - v) ^ 2 := by rw [h5]; ring
    rw [h6, ← h1]
    linear_combination -4 * h3
  refine ⟨h4, ?_⟩
  field_simp at h4
  linear_combination -h4

/-! ### Step 2 -/

/-- Step 2. Every irreducible polynomial over `ℝ` has degree 1 or 2: it is a constant multiple of
`X - z` for a real root `z`, or of `(X - z)(X - z̄)`. -/
theorem step2 {f : ℝ[X]} (hf : Irreducible f) : f.natDegree = 1 ∨ f.natDegree = 2 := by
  have hd : 0 < (f.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map]; exact degree_pos_of_irreducible hf
  obtain ⟨z, hz⟩ := Complex.exists_root hd
  by_cases hr : ∃ x : ℝ, (x : ℂ) = z
  · obtain ⟨x, rfl⟩ := hr
    left
    have hx : f.IsRoot x := (algebraMap ℝ ℂ).injective (by
      rw [map_zero, ← eval_map_apply]; exact hz)
    have := (irreducible_X_sub_C x).associated_of_dvd hf (dvd_iff_isRoot.mpr hx)
    rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated this), natDegree_X_sub_C]
  · right
    -- the real polynomial `(X - z)(X - z̄)`
    let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
    have hq : q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (conj z)) := by
      have h1 : ((2 * z.re : ℝ) : ℂ) = z + conj z := by rw [Complex.add_conj]
      have h2 : ((Complex.normSq z : ℝ) : ℂ) = z * conj z := by rw [Complex.mul_conj]
      simp only [q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, map_C, Complex.coe_algebraMap, h1, h2]
      rw [C_add, C_mul]
      ring
    have hq2 : q.natDegree = 2 := by
      rw [← natDegree_map (algebraMap ℝ ℂ), hq,
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hne : z ≠ conj z := fun h => hr ⟨z.re, Complex.conj_eq_iff_re.mp h.symm⟩
    -- the conjugate is a root too
    have hz' : (f.map (algebraMap ℝ ℂ)).IsRoot (conj z) := by
      have h1 : aeval z f = 0 := by rw [aeval_def, ← eval_map]; exact hz
      have h2 := aeval_algHom_apply Complex.conjAe.toAlgHom z f
      rw [h1, map_zero] at h2
      rw [IsRoot, eval_map, ← aeval_def]
      exact h2
    have hdvd : q ∣ f := by
      rw [← Polynomial.map_dvd_map' (algebraMap ℝ ℂ), hq]
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).mul_dvd
        (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hz')
    -- `f` is a constant multiple of `q`
    obtain ⟨g, rfl⟩ := hdvd
    have hu : IsUnit g := (hf.isUnit_or_isUnit rfl).resolve_left fun h => by
      rw [natDegree_eq_zero_of_isUnit h] at hq2; norm_num at hq2
    have hq0 : q ≠ 0 := by rintro h; rw [h] at hq2; simp at hq2
    rw [natDegree_mul hq0 hu.ne_zero, hq2, natDegree_eq_zero_of_isUnit hu]

/-! ### Step 3 -/

/-- `X³ - 2` has odd degree and no rational root. -/
theorem no_cube_root : Odd (X ^ 3 - C 2 : ℚ[X]).natDegree ∧
    ∀ x : ℚ, (X ^ 3 - C 2 : ℚ[X]).eval x ≠ 0 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; decide, fun x hx => ?_⟩
  have hx3 : x ^ 3 = 2 := by
    rw [eval_sub, eval_pow, eval_X, eval_C] at hx; exact sub_eq_zero.mp hx
  -- a rational cube root of an integer is an integer
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = x := by
    have : IsIntegral ℤ x := ⟨X ^ 3 - C 2, monic_X_pow_sub_C _ (by norm_num), by
      simp [hx3]⟩
    simpa using IsIntegrallyClosed.isIntegral_iff.mp this
  have h3 : n ^ 3 = 2 := by exact_mod_cast hn ▸ hx3
  have hpos : 1 ≤ n := by
    by_contra h
    nlinarith [sq_nonneg n]
  have hlt : n < 2 := by
    by_contra h
    nlinarith [sq_nonneg n]
  interval_cases n
  norm_num at h3

/-- Every element of `ℚ(i)` is `a + b i` with rational `a` and `b`. -/
theorem elements {w : ℂ} (hw : w ∈ ℚ⟮Complex.I⟯) : ∃ a b : ℚ, w = a + b * Complex.I := by
  have hI : IsAlgebraic ℚ Complex.I :=
    ⟨X ^ 2 + 1, (by monicity! : (X ^ 2 + 1 : ℚ[X]).Monic).ne_zero, by simp⟩
  have : w ∈ Algebra.adjoin ℚ {Complex.I} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hI]; exact hw
  induction this using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by rw [Set.mem_singleton_iff.mp hx]; simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y hx hy h1 h2 =>
    obtain ⟨a, b, rfl⟩ := h1 (algebra_adjoin_le_adjoin _ _ hx)
    obtain ⟨c, d, rfl⟩ := h2 (algebra_adjoin_le_adjoin _ _ hy)
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y hx hy h1 h2 =>
    obtain ⟨a, b, rfl⟩ := h1 (algebra_adjoin_le_adjoin _ _ hx)
    obtain ⟨c, d, rfl⟩ := h2 (algebra_adjoin_le_adjoin _ _ hy)
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    push_cast
    linear_combination (b * d : ℂ) * Complex.I_sq

/-- The number 2 is not a square in `ℚ(i)`: `(a + bi)² = 2` gives `ab = 0` and `a² - b² = 2`. -/
theorem no_square_root {w : ℂ} (hw : w ∈ ℚ⟮Complex.I⟯) : w ^ 2 ≠ 2 := by
  intro h
  obtain ⟨a, b, rfl⟩ := elements hw
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have h1 : a * b = 0 := by
    have : (a : ℝ) * b = 0 := by linarith
    exact_mod_cast this
  have h2 : a * a - b * b = 2 := by
    have : (a : ℝ) * a - b * b = 2 := hre
    exact_mod_cast this
  rcases mul_eq_zero.mp h1 with rfl | rfl
  · nlinarith [mul_self_nonneg b]
  · have h3 : a * a = 2 := by linarith
    refine irrational_sqrt_two ⟨|a|, ?_⟩
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by exact_mod_cast abs_nonneg a)]
    exact_mod_cast ((abs_mul_abs_self a).trans h3).symm

/-- `x.fld.adjoin.real-factors.solution`. (a) The factorisation, and that every one of the form
`(X² - yX + u)(X² + yX + v)` comes from a solution `z = y²` of the cubic equation, of which `z = 4`
is one. (b) Irreducible real polynomials have degree 1 or 2. (c) Over `ℚ` a polynomial of odd degree
need not have a root, and in `ℚ(i)` the element 2 is not a square. -/
theorem solution :
    ((X ^ 4 + X ^ 2 + 2 * X + 6 : ℝ[X]) = (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 3) ∧
      (∀ y u v : ℝ, (X ^ 4 + X ^ 2 + 2 * X + 6 : ℝ[X]) =
          (X ^ 2 - C y * X + C u) * (X ^ 2 + C y * X + C v) →
        u + v = 1 + y ^ 2 ∧ y * (u - v) = 2 ∧ u * v = 6 ∧
        24 = (1 + y ^ 2) ^ 2 - 4 / y ^ 2 ∧
        (y ^ 2) ^ 3 + 2 * (y ^ 2) ^ 2 - 23 * y ^ 2 - 4 = 0) ∧
      (4 : ℝ) ^ 3 + 2 * 4 ^ 2 - 23 * 4 - 4 = 0 ∧
      ∀ u v : ℝ, u + v = 1 + (-2) ^ 2 → (-2) * (u - v) = 2 → u = 2 ∧ v = 3) ∧
    (∀ f : ℝ[X], Irreducible f → f.natDegree = 1 ∨ f.natDegree = 2) ∧
    ((Odd (X ^ 3 - C 2 : ℚ[X]).natDegree ∧ ∀ x : ℚ, (X ^ 3 - C 2 : ℚ[X]).eval x ≠ 0) ∧
      ∀ w : ℚ⟮Complex.I⟯, w ^ 2 ≠ 2) := by
  refine ⟨⟨factors, fun y u v h => ?_, find.2⟩, fun f => step2, no_cube_root, fun w h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := compare h
    exact ⟨h1, h2, h3, find.1 y u v h1 h2 h3⟩
  · exact no_square_root w.2 (congrArg Subtype.val h)

end Arche.Lessons.Next.N3Adjoin.RealFactors
