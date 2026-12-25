import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FourZeros

/-!
Certificates for the drills of `library/drills/dev.lin.annihilate.own.four-zeros.yaml`.

`A.charpoly` is `det (t I - A)`, and `aeval A f` is the matrix `f(A)`, where the constant term of `f`
is multiplied by `I`.
-/

open Polynomial Matrix

/-! ### The five functions of the first drill -/

/-- The determinant `ad - bc`. -/
def determinant {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- The product `ad` of the diagonal. -/
def diagonalProduct {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R := M 0 0 * M 1 1

/-- The trace `a + d`. -/
def traceSum {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R := M 0 0 + M 1 1

/-- The function `ad + bc`. -/
def plusInside {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 + M 0 1 * M 1 0

/-- The square of the determinant. -/
def determinantSquared {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  determinant M ^ 2

/-- The matrix with the rows `(0, 1)` and `(1, 0)`. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The matrix `t I - A` for `A = swap`, with polynomials as entries. -/
noncomputable def tMinus : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  (X : ℝ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) - swap.map C

/-- **For which functions is `f(A) = 0`?** `A² = I`. The five polynomials `φ(t I - A)` are `t² - 1`,
`t²`, `2t`, `t² + 1` and `(t² - 1)²`; at `A` they give `0`, `I`, `2A`, `2I` and `0`, and the middle
three are not `0`. All five functions are `0` at the zero matrix. -/
theorem which_functions :
    (tMinus = !![X, -1; -1, X] ∧ swap ^ 2 = 1) ∧
    (determinant tMinus = X ^ 2 - 1 ∧ diagonalProduct tMinus = X ^ 2 ∧ traceSum tMinus = 2 * X ∧
      plusInside tMinus = X ^ 2 + 1 ∧ determinantSquared tMinus = (X ^ 2 - 1) ^ 2) ∧
    aeval swap (determinant tMinus) = 0 ∧
    (aeval swap (diagonalProduct tMinus) = 1 ∧ aeval swap (diagonalProduct tMinus) ≠ 0) ∧
    (aeval swap (traceSum tMinus) = 2 * swap ∧ aeval swap (traceSum tMinus) ≠ 0) ∧
    (aeval swap (plusInside tMinus) = 2 ∧ aeval swap (plusInside tMinus) ≠ 0) ∧
    aeval swap (determinantSquared tMinus) = 0 ∧
    (determinant (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      diagonalProduct (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      traceSum (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      plusInside (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      determinantSquared (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0) := by
  have hM : tMinus = !![X, -1; -1, X] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [tMinus, swap]
  have hA : swap ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap, pow_two]
  have p1 : determinant tMinus = X ^ 2 - 1 := by simp [determinant, hM]; ring
  have p2 : diagonalProduct tMinus = X ^ 2 := by simp [diagonalProduct, hM]; ring
  have p3 : traceSum tMinus = 2 * X := by simp [traceSum, hM]; ring
  have p4 : plusInside tMinus = X ^ 2 + 1 := by simp [plusInside, hM]; ring
  have p5 : determinantSquared tMinus = (X ^ 2 - 1) ^ 2 := by rw [determinantSquared, p1]
  have v2 : aeval swap (diagonalProduct tMinus) = 1 := by simp [p2, hA]
  have v3 : aeval swap (traceSum tMinus) = 2 * swap := by
    rw [p3, map_mul, aeval_X, map_ofNat]
  have v4 : aeval swap (plusInside tMinus) = 2 := by simp [p4, hA, one_add_one_eq_two]
  refine ⟨⟨hM, hA⟩, ⟨p1, p2, p3, p4, p5⟩, by simp [p1, hA], ⟨v2, ?_⟩, ⟨v3, ?_⟩, ⟨v4, ?_⟩,
    by simp [p5, hA], ?_⟩
  · rw [v2]; exact one_ne_zero
  · rw [v3]; intro h
    have := congrFun (congrFun h 0) 1
    simp [swap, two_mul] at this
  · rw [v4]; intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.ofNat_apply] at this
  · simp [determinant, diagonalProduct, traceSum, plusInside, determinantSquared]

/-- **The next powers.** For every real `2` by `2` matrix with the trace `3` and the determinant `5`
the characteristic polynomial is `t² - 3t + 5`, and `3, -5` and `4, -15` are the only numbers with
`A² = a A + b I` and `A³ = c A + d I`. There is such a matrix. -/
theorem next_powers :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace = 3 → A.det = 5 →
      A.charpoly = X ^ 2 - 3 * X + 5 ∧
      (∀ a b : ℝ, A ^ 2 = a • A + b • 1 ↔ a = 3 ∧ b = -5) ∧
      (∀ c d : ℝ, A ^ 3 = c • A + d • 1 ↔ c = 4 ∧ d = -15)) ∧
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace = 3 ∧ A.det = 5 := by
  refine ⟨fun A ht hd => ?_, !![0, -5; 1, 3], by simp [Matrix.trace_fin_two],
    by simp [Matrix.det_fin_two]⟩
  have hc : A.charpoly = X ^ 2 - 3 * X + 5 := by
    rw [Matrix.charpoly_fin_two, ht, hd]; rfl
  have h2 : A ^ 2 = (3 : ℝ) • A + (-5 : ℝ) • 1 := by
    have h := A.aeval_self_charpoly
    rw [Matrix.charpoly_fin_two, ht, hd] at h
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    linear_combination (norm := module) h
  have h3 : A ^ 3 = (4 : ℝ) • A + (-15 : ℝ) • 1 := by
    have e : A ^ 3 = A ^ 2 * A := pow_succ A 2
    rw [e, h2, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, h2]
    module
  -- `A` is not a multiple of `I`
  have ns : ∀ a b : ℝ, a • A + b • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp at h00 h01 h11
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd
    have ha : a = 0 := by
      by_contra ha
      have h01 : A 0 1 = 0 := h01.resolve_left ha
      have e : A 0 0 = A 1 1 := mul_left_cancel₀ ha (by linarith)
      rw [h01, e] at hd
      rw [e] at ht
      nlinarith
    subst ha
    exact ⟨rfl, by simpa using h00⟩
  refine ⟨hc, fun a b => ⟨fun h => ?_, ?_⟩, fun c d => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨p, q⟩ := ns (a - 3) (b + 5) (by linear_combination (norm := module) h2 - h)
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; exact h2
  · obtain ⟨p, q⟩ := ns (c - 4) (d + 15) (by linear_combination (norm := module) h3 - h)
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; exact h3

/-- **What is always true?** Over every commutative ring with `1 ≠ 0` and for every `3` by `3` matrix
`A`: every power of `A` is a combination of `I, A, A²`, in particular `A³` and `A¹⁰`; and if
`det A = 0`, then `A³` is a combination of `A` and `A²`. The two other statements fail over every such
ring, for `A = I`: there `t - 1` gives `0` and `χ_A = (t - 1)³` does not divide it, and `I, A, A²`
are not independent. -/
theorem always_true {R : Type*} [CommRing R] [Nontrivial R] :
    (∀ A : Matrix (Fin 3) (Fin 3) R, ∃ a b c : R, A ^ 3 = a • 1 + b • A + c • A ^ 2) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) R, ∃ a b c : R, A ^ 10 = a • 1 + b • A + c • A ^ 2) ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) R) (m : ℕ), ∃ a b c : R, A ^ m = a • 1 + b • A + c • A ^ 2) ∧
    ((1 : Matrix (Fin 3) (Fin 3) R).charpoly = (X - 1) ^ 3 ∧
      aeval (1 : Matrix (Fin 3) (Fin 3) R) (X - 1 : R[X]) = 0 ∧
      ¬ (1 : Matrix (Fin 3) (Fin 3) R).charpoly ∣ X - 1) ∧
    (¬ ∀ (A : Matrix (Fin 3) (Fin 3) R) (f : R[X]), aeval A f = 0 → A.charpoly ∣ f) ∧
    ¬ LinearIndependent R ![(1 : Matrix (Fin 3) (Fin 3) R), 1, 1 ^ 2] ∧
    (¬ ∀ A : Matrix (Fin 3) (Fin 3) R, LinearIndependent R ![1, A, A ^ 2]) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) R, A.det = 0 →
      A.charpoly.coeff 0 = 0 ∧ ∃ b c : R, A ^ 3 = b • A + c • A ^ 2) := by
  have cube : ∀ A : Matrix (Fin 3) (Fin 3) R, A ^ 3 = (-A.charpoly.coeff 0) • 1 +
      (-A.charpoly.coeff 1) • A + (-A.charpoly.coeff 2) • A ^ 2 := by
    intro A
    have h := A.aeval_self_charpoly
    have hd : A.charpoly.natDegree = 3 := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hl : A.charpoly.coeff 3 = 1 := by
      have := A.charpoly_monic.coeff_natDegree
      rwa [hd] at this
    rw [aeval_eq_sum_range, hd] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl, pow_zero, pow_one, one_smul,
      zero_add] at h
    linear_combination (norm := module) h
  have all : ∀ (A : Matrix (Fin 3) (Fin 3) R) (m : ℕ),
      ∃ a b c : R, A ^ m = a • 1 + b • A + c • A ^ 2 := by
    intro A m
    induction m with
    | zero => exact ⟨1, 0, 0, by simp⟩
    | succ m ih =>
      obtain ⟨a, b, c, h⟩ := ih
      refine ⟨c * -A.charpoly.coeff 0, a + c * -A.charpoly.coeff 1,
        b + c * -A.charpoly.coeff 2, ?_⟩
      have e : A ^ 2 * A = A ^ 3 := (pow_succ A 2).symm
      rw [pow_succ, h, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul,
        ← pow_two, e, cube A]
      module
  have cI : (1 : Matrix (Fin 3) (Fin 3) R).charpoly = (X - 1) ^ 3 := by
    simp [Matrix.charpoly_one]
  have zI : aeval (1 : Matrix (Fin 3) (Fin 3) R) (X - 1 : R[X]) = 0 := by simp
  have nd : ¬ (1 : Matrix (Fin 3) (Fin 3) R).charpoly ∣ X - 1 := by
    have hm : (X - 1 : R[X]).Monic := by simpa using monic_X_sub_C (1 : R)
    have d1 : (X - 1 : R[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
    refine (Matrix.charpoly_monic _).not_dvd_of_natDegree_lt hm.ne_zero ?_
    rw [d1, Matrix.charpoly_natDegree_eq_dim]; simp
  have li : ¬ LinearIndependent R ![(1 : Matrix (Fin 3) (Fin 3) R), 1, 1 ^ 2] := by
    intro h
    have := h.injective (show ![(1 : Matrix (Fin 3) (Fin 3) R), 1, 1 ^ 2] 0 =
      ![(1 : Matrix (Fin 3) (Fin 3) R), 1, 1 ^ 2] 1 from rfl)
    exact absurd this (by decide)
  refine ⟨fun A => all A 3, fun A => all A 10, all, ⟨cI, zI, nd⟩, fun h => nd (h _ _ zI), li,
    fun h => li (h 1), fun A hA => ?_⟩
  have h0 : A.charpoly.coeff 0 = 0 := by
    have h := A.det_eq_sign_charpoly_coeff
    rw [hA] at h
    simpa using h.symm
  refine ⟨h0, -A.charpoly.coeff 1, -A.charpoly.coeff 2, ?_⟩
  rw [cube A, h0, neg_zero, zero_smul, zero_add]

/-! ### The minimal and the characteristic polynomial -/

section General

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If `f(A) = 0`, the characteristic polynomial divides `f ^ n`, where `n` is the size of `A`: for
`f(t) I = f(t) I - f(A)` is a multiple of `t I - A`. -/
theorem charpoly_dvd_pow (A : Matrix n n K) (f : K[X]) (hf : aeval A f = 0) :
    A.charpoly ∣ f ^ Fintype.card n := by
  let φ : Matrix n n K →ₐ[K] Matrix n n K[X] := (Algebra.ofId K K[X]).mapMatrix
  let x : Matrix n n K[X] := scalar n X
  have hx : Commute x (φ A) := scalar_commute _ (fun r => Commute.all _ r) _
  have key : ∀ p : K[X], ∃ Q, aeval x p - aeval (φ A) p = (x - φ A) * Q := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨P, hP⟩ := hp
      obtain ⟨Q, hQ⟩ := hq
      exact ⟨P + Q, by rw [mul_add, ← hP, ← hQ, map_add, map_add]; abel⟩
    | monomial m a =>
      refine ⟨a • ∑ i ∈ Finset.range m, x ^ i * φ A ^ (m - 1 - i), ?_⟩
      rw [mul_smul_comm, hx.mul_geom_sum₂, aeval_monomial, aeval_monomial, smul_sub,
        Algebra.smul_def, Algebra.smul_def]
  obtain ⟨Q, hQ⟩ := key f
  have e1 : aeval (φ A) f = 0 := by rw [aeval_algHom_apply, hf, map_zero]
  have e2 : aeval x f = scalar n f := by
    have : x = (scalarAlgHom n K : K[X] →ₐ[K] _) X := rfl
    rw [this, aeval_algHom_apply, aeval_X_left_apply]; rfl
  have e3 : x - φ A = charmatrix A := rfl
  rw [e1, e2, e3, sub_zero] at hQ
  refine ⟨Q.det, ?_⟩
  rw [Matrix.charpoly, ← det_mul, ← hQ]
  simp

/-- An irreducible factor of the characteristic polynomial divides every `f` with `f(A) = 0`. -/
theorem irreducible_dvd {A : Matrix n n K} {p f : K[X]} (hp : Irreducible p) (h : p ∣ A.charpoly)
    (hf : aeval A f = 0) : p ∣ f :=
  hp.prime.dvd_of_dvd_pow (h.trans (charpoly_dvd_pow A f hf))

/-- A monic divisor of a product of two irreducible monic polynomials is one of the four obvious
ones. -/
theorem monic_dvd_mul {a b q : K[X]} (ha : Irreducible a) (hb : Irreducible b) (ma : a.Monic)
    (mb : b.Monic) (mq : q.Monic) (h : q ∣ a * b) : q = 1 ∨ q = a ∨ q = b ∨ q = a * b := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  have hu' : Associated u 1 ∨ Associated u a :=
    (ha.dvd_iff.1 hu).imp associated_one_iff_isUnit.2 Associated.symm
  have hv' : Associated v 1 ∨ Associated v b :=
    (hb.dvd_iff.1 hv).imp associated_one_iff_isUnit.2 Associated.symm
  rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
  · exact .inl (eq_of_monic_of_associated mq monic_one (by simpa using hu'.mul_mul hv'))
  · exact .inr (.inr (.inl (eq_of_monic_of_associated mq mb (by simpa using hu'.mul_mul hv'))))
  · exact .inr (.inl (eq_of_monic_of_associated mq ma (by simpa using hu'.mul_mul hv')))
  · exact .inr (.inr (.inr (eq_of_monic_of_associated mq (ma.mul mb) (hu'.mul_mul hv'))))

/-- `p` is a monic polynomial of smallest degree among those that give `0` at `A`. -/
def IsSmallest (A : Matrix n n K) (p : K[X]) : Prop :=
  p.Monic ∧ aeval A p = 0 ∧ ∀ q : K[X], q.Monic → aeval A q = 0 → p.natDegree ≤ q.natDegree

/-- The definition of the drills agrees with that of Mathlib. -/
theorem isSmallest_iff (A : Matrix n n K) (p : K[X]) : IsSmallest A p ↔ p = minpoly K A := by
  have hA : IsIntegral K A := Matrix.isIntegral A
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine minpoly.unique K A h1 h2 fun q hq hq0 => ?_
    rw [degree_eq_natDegree h1.ne_zero, degree_eq_natDegree hq.ne_zero]
    exact_mod_cast h3 q hq hq0
  · rintro rfl
    exact ⟨minpoly.monic hA, minpoly.aeval K A, fun q hq hq0 =>
      natDegree_le_of_dvd (minpoly.dvd K A hq0) hq.ne_zero⟩

end General

private theorem irr1 : Irreducible (X - 1 : ℝ[X]) := by simpa using irreducible_X_sub_C (1 : ℝ)
private theorem irr2 : Irreducible (X - 2 : ℝ[X]) := irreducible_X_sub_C (2 : ℝ)
private theorem mon1 : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
private theorem mon2 : (X - 2 : ℝ[X]).Monic := monic_X_sub_C (2 : ℝ)

private theorem dvd1 {f : ℝ[X]} (h : f.eval 1 = 0) : (X - 1 : ℝ[X]) ∣ f := by
  simpa using dvd_iff_isRoot.2 (show f.IsRoot 1 from h)
private theorem dvd2 {f : ℝ[X]} (h : f.eval 2 = 0) : (X - 2 : ℝ[X]) ∣ f :=
  dvd_iff_isRoot.2 (show f.IsRoot 2 from h)
private theorem eval1 {f : ℝ[X]} (h : (X - 1 : ℝ[X]) ∣ f) : f.eval 1 = 0 := by
  obtain ⟨g, rfl⟩ := h; simp
private theorem eval2 {f : ℝ[X]} (h : (X - 2 : ℝ[X]) ∣ f) : f.eval 2 = 0 := by
  obtain ⟨g, rfl⟩ := h; simp

private theorem cop12 : IsCoprime (X - 1 : ℝ[X]) (X - 2) :=
  ⟨1, -1, by ring⟩

/-- **The tenth power.** `(t - 1)(t - 2)` divides `t¹⁰ - (1023 t - 1022)`. For every real matrix with
the characteristic polynomial `(t - 1)(t - 2)` the numbers `1023` and `-1022` are the only ones with
`A¹⁰ = a A + b I`. There is such a matrix. -/
theorem tenth_power :
    ((X - 1) * (X - 2) : ℝ[X]) ∣ X ^ 10 - (1023 * X - 1022) ∧
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      A.charpoly = (X - 1) * (X - 2) →
      ∀ a b : ℝ, A ^ 10 = a • A + b • 1 ↔ a = 1023 ∧ b = -1022) ∧
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.charpoly = (X - 1) * (X - 2) := by
  have hd : ((X - 1) * (X - 2) : ℝ[X]) ∣ X ^ 10 - (1023 * X - 1022) :=
    cop12.mul_dvd (dvd1 (by norm_num)) (dvd2 (by norm_num))
  refine ⟨hd, ?_, !![1, 0; 0, 2], ?_⟩
  · intro n _ _ A hA a b
    have val : ∀ a b : ℝ, aeval A (X ^ 10 - (C a * X + C b)) = A ^ 10 - (a • A + b • 1) := by
      intro a b
      simp [Algebra.algebraMap_eq_smul_one]
    constructor
    · intro h
      have h0 : aeval A (X ^ 10 - (C a * X + C b)) = 0 := by rw [val, h, sub_self]
      have r1 := eval1 (irreducible_dvd irr1 (hA ▸ dvd_mul_right _ _) h0)
      have r2 := eval2 (irreducible_dvd irr2 (hA ▸ dvd_mul_left _ _) h0)
      norm_num at r1 r2
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      rw [← hA] at hd
      have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hd A.aeval_self_charpoly
      have e : (X ^ 10 - (1023 * X - 1022) : ℝ[X]) = X ^ 10 - (C 1023 * X + C (-1022)) := by
        rw [C_neg, ← sub_eq_add_neg]; rfl
      rw [e, val] at h0
      exact sub_eq_zero.1 h0
  · simp [Matrix.charpoly, Matrix.det_fin_two, show (C (2 : ℝ) : ℝ[X]) = 2 from rfl]

private theorem hundred_dvd : ((X - 1) ^ 2 : ℝ[X]) ∣ X ^ 100 - (100 * X - 99) := by
  obtain ⟨k, hk⟩ := add_pow_expansion (1 : ℝ[X]) (X - 1) 100
  refine ⟨k, ?_⟩
  rw [add_sub_cancel] at hk
  rw [hk]; push_cast; ring

private theorem hundred {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.charpoly = (X - 1) ^ 2) : A ^ 100 = (100 : ℝ) • A + (-99 : ℝ) • 1 := by
  have hd := hundred_dvd
  rw [← hA] at hd
  have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hd A.aeval_self_charpoly
  have e : (X ^ 100 - (100 * X - 99) : ℝ[X]) = X ^ 100 - (C 100 * X + C (-99)) := by
    rw [C_neg, ← sub_eq_add_neg]; rfl
  rw [e] at h0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h0
  exact sub_eq_zero.1 h0

/-- **A double root.** `(t - 1)²` divides `t¹⁰⁰ - (100 t - 99)`. For every real matrix with the
characteristic polynomial `(t - 1)²` one has `A¹⁰⁰ = 100 A - 99 I`, and `100` and `-99` are the only
numbers that do this for all such matrices. For `A = I` alone there are others,
such as `0` and `1`. -/
theorem double_root :
    ((X - 1) ^ 2 : ℝ[X]) ∣ X ^ 100 - (100 * X - 99) ∧
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.charpoly = (X - 1) ^ 2 →
      A ^ 100 = (100 : ℝ) • A + (-99 : ℝ) • 1) ∧
    (∀ a b : ℝ, (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.charpoly = (X - 1) ^ 2 →
      A ^ 100 = a • A + b • 1) ↔ a = 100 ∧ b = -99) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - 1) ^ 2 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 100 = (0 : ℝ) • 1 + (1 : ℝ) • 1 := by
  refine ⟨hundred_dvd, hundred, fun a b => ⟨fun h => ?_, ?_⟩, by simp [Matrix.charpoly_one],
    by simp⟩
  · have hA : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - 1) ^ 2 := by
      simp [Matrix.charpoly, Matrix.det_fin_two, pow_two]
    have e := (h _ hA).symm.trans (hundred _ hA)
    have e1 := congrFun (congrFun e 0) 1
    have e0 := congrFun (congrFun e 0) 0
    simp at e1 e0
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ A hA
    exact hundred A hA

/-- Two blocks of size two on the diagonal, the first with `1` on its diagonal and the second with
`2`, and with `x` and `y` in the upper right corners. -/
def blocks (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, x, 0, 0; 0, 1, 0, 0; 0, 0, 2, y; 0, 0, 0, 2]

private theorem blocks_charpoly (x y : ℝ) :
    (blocks x y).charpoly = (X - 1) ^ 2 * (X - 2) ^ 2 := by
  have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
  rw [Matrix.charpoly_of_isUpperTriangular]
  · simp [blocks, Fin.prod_univ_four, h2]; ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd h (by decide))

/-- The four polynomials `(t - 1)^i (t - 2)^j` with `i, j ∈ {1, 2}`. -/
private theorem four_cases {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.charpoly = (X - 1) ^ 2 * (X - 2) ^ 2) {p : ℝ[X]} (hp : IsSmallest A p) :
    p = (X - 1) * (X - 2) ∨ p = (X - 1) ^ 2 * (X - 2) ∨ p = (X - 1) * (X - 2) ^ 2 ∨
      p = (X - 1) ^ 2 * (X - 2) ^ 2 := by
  have d1 : (X - 1 : ℝ[X]) ∣ p := irreducible_dvd irr1 (hA ▸ ⟨(X - 1) * (X - 2) ^ 2, by ring⟩) hp.2.1
  have d2 : (X - 2 : ℝ[X]) ∣ p := irreducible_dvd irr2 (hA ▸ ⟨(X - 1) ^ 2 * (X - 2), by ring⟩) hp.2.1
  obtain ⟨q, hq⟩ := cop12.mul_dvd d1 d2
  have m12 : ((X - 1) * (X - 2) : ℝ[X]).Monic := mon1.mul mon2
  have mq : q.Monic := m12.of_mul_monic_left (hq ▸ hp.1)
  have hdvd : p ∣ (X - 1) ^ 2 * (X - 2) ^ 2 := by
    rw [← hA, (isSmallest_iff A p).1 hp]; exact Matrix.minpoly_dvd_charpoly A
  have hq' : q ∣ (X - 1) * (X - 2) := by
    refine (mul_dvd_mul_iff_left m12.ne_zero).1 ?_
    rw [← hq]
    convert hdvd using 1; ring
  rcases monic_dvd_mul irr1 irr2 mon1 mon2 mq hq' with h | h | h | h <;> rw [h] at hq
  · exact .inl (by rw [hq]; ring)
  · exact .inr (.inl (by rw [hq]; ring))
  · exact .inr (.inr (.inl (by rw [hq]; ring)))
  · exact .inr (.inr (.inr (by rw [hq]; ring)))

private theorem blocks_sub (x y : ℝ) :
    blocks x y - 1 = !![0, x, 0, 0; 0, 0, 0, 0; 0, 0, 1, y; 0, 0, 0, 1] ∧
    blocks x y - 2 = !![-1, x, 0, 0; 0, -1, 0, 0; 0, 0, 0, y; 0, 0, 0, 0] := by
  have h2 : (2 : Matrix (Fin 4) (Fin 4) ℝ) = (2 : ℝ) • 1 := by
    rw [← one_add_one_eq_two, ← one_add_one_eq_two, add_smul, one_smul]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [blocks]
  · rw [h2]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [blocks]

private theorem blocks_values (x y : ℝ) :
    (aeval (blocks x y) ((X - 1) * (X - 2) : ℝ[X]) = 0 ↔ x = 0 ∧ y = 0) ∧
    (aeval (blocks x y) ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ↔ y = 0) ∧
    (aeval (blocks x y) ((X - 1) * (X - 2) ^ 2 : ℝ[X]) = 0 ↔ x = 0) := by
  obtain ⟨h1, h2⟩ := blocks_sub x y
  have e1 : aeval (blocks x y) (X - 1 : ℝ[X]) = blocks x y - 1 := by simp
  have e2 : aeval (blocks x y) (X - 2 : ℝ[X]) = blocks x y - 2 := by
    rw [map_sub, aeval_X, map_ofNat]
  simp only [map_mul, map_pow, e1, e2, h1, h2, ← Matrix.ext_iff, Fin.forall_fin_succ]
  refine ⟨?_, ?_, ?_⟩ <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Which polynomials can be the smallest?** For the real `4` by `4` matrices with the
characteristic polynomial `(t - 1)²(t - 2)²` the monic polynomials of smallest degree with `p(A) = 0`
are exactly the four `(t - 1)^i (t - 2)^j` with `i, j ∈ {1, 2}`. So of the five options the first, the
second and the fourth can occur, and `(t - 1)²` and `(t - 1)³(t - 2)` cannot. All four occur for the
matrices `blocks x y` with `x, y ∈ {0, 1}`. -/
theorem which_can_be_smallest :
    let Occurs : ℝ[X] → Prop := fun p => ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A.charpoly = (X - 1) ^ 2 * (X - 2) ^ 2 ∧ IsSmallest A p
    (Occurs ((X - 1) * (X - 2)) ∧ Occurs ((X - 1) ^ 2 * (X - 2)) ∧ ¬ Occurs ((X - 1) ^ 2) ∧
      Occurs ((X - 1) ^ 2 * (X - 2) ^ 2) ∧ ¬ Occurs ((X - 1) ^ 3 * (X - 2))) ∧
    (∀ p, Occurs p ↔ p = (X - 1) * (X - 2) ∨ p = (X - 1) ^ 2 * (X - 2) ∨
      p = (X - 1) * (X - 2) ^ 2 ∨ p = (X - 1) ^ 2 * (X - 2) ^ 2) ∧
    (∀ x y, (blocks x y).charpoly = (X - 1) ^ 2 * (X - 2) ^ 2) ∧
    IsSmallest (blocks 0 0) ((X - 1) * (X - 2)) ∧ IsSmallest (blocks 1 0) ((X - 1) ^ 2 * (X - 2)) ∧
    IsSmallest (blocks 0 1) ((X - 1) * (X - 2) ^ 2) ∧
    IsSmallest (blocks 1 1) ((X - 1) ^ 2 * (X - 2) ^ 2) := by
  intro Occurs
  have sm : ∀ x y, IsSmallest (blocks x y) (minpoly ℝ (blocks x y)) :=
    fun x y => (isSmallest_iff _ _).2 rfl
  have d1 : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  have d2 : (X - 2 : ℝ[X]).natDegree = 1 := natDegree_X_sub_C (2 : ℝ)
  have deg : ∀ i j : ℕ, ((X - 1) ^ i * (X - 2) ^ j : ℝ[X]).natDegree = i + j := by
    intro i j
    rw [(mon1.pow i).natDegree_mul (mon2.pow j), mon1.natDegree_pow, mon2.natDegree_pow, d1, d2]
    simp
  have g11 : ((X - 1) * (X - 2) : ℝ[X]).natDegree = 2 := by simpa using deg 1 1
  have g21 : ((X - 1) ^ 2 * (X - 2) : ℝ[X]).natDegree = 3 := by simpa using deg 2 1
  have g12 : ((X - 1) * (X - 2) ^ 2 : ℝ[X]).natDegree = 3 := by simpa using deg 1 2
  have g22 := deg 2 2
  have w00 : IsSmallest (blocks 0 0) ((X - 1) * (X - 2)) := by
    have s := sm 0 0
    have b := s.2.2 _ (mon1.mul mon2) ((blocks_values 0 0).1.2 ⟨rfl, rfl⟩)
    rcases four_cases (blocks_charpoly 0 0) s with h | h | h | h <;> rw [h] at s b
    · exact s
    all_goals omega
  have w10 : IsSmallest (blocks 1 0) ((X - 1) ^ 2 * (X - 2)) := by
    have s := sm 1 0
    have b := s.2.2 _ ((mon1.pow 2).mul mon2) ((blocks_values 1 0).2.1.2 rfl)
    rcases four_cases (blocks_charpoly 1 0) s with h | h | h | h <;> rw [h] at s b
    · exact absurd ((blocks_values 1 0).1.1 s.2.1).1 one_ne_zero
    · exact s
    · exact absurd ((blocks_values 1 0).2.2.1 s.2.1) one_ne_zero
    · omega
  have w01 : IsSmallest (blocks 0 1) ((X - 1) * (X - 2) ^ 2) := by
    have s := sm 0 1
    have b := s.2.2 _ (mon1.mul (mon2.pow 2)) ((blocks_values 0 1).2.2.2 rfl)
    rcases four_cases (blocks_charpoly 0 1) s with h | h | h | h <;> rw [h] at s b
    · exact absurd ((blocks_values 0 1).1.1 s.2.1).2 one_ne_zero
    · exact absurd ((blocks_values 0 1).2.1.1 s.2.1) one_ne_zero
    · exact s
    · omega
  have w11 : IsSmallest (blocks 1 1) ((X - 1) ^ 2 * (X - 2) ^ 2) := by
    have s := sm 1 1
    rcases four_cases (blocks_charpoly 1 1) s with h | h | h | h <;> rw [h] at s
    · exact absurd ((blocks_values 1 1).1.1 s.2.1).2 one_ne_zero
    · exact absurd ((blocks_values 1 1).2.1.1 s.2.1) one_ne_zero
    · exact absurd ((blocks_values 1 1).2.2.1 s.2.1) one_ne_zero
    · exact s
  have o00 : Occurs ((X - 1) * (X - 2)) := ⟨_, blocks_charpoly 0 0, w00⟩
  have o10 : Occurs ((X - 1) ^ 2 * (X - 2)) := ⟨_, blocks_charpoly 1 0, w10⟩
  have o01 : Occurs ((X - 1) * (X - 2) ^ 2) := ⟨_, blocks_charpoly 0 1, w01⟩
  have o11 : Occurs ((X - 1) ^ 2 * (X - 2) ^ 2) := ⟨_, blocks_charpoly 1 1, w11⟩
  refine ⟨⟨o00, o10, ?_, o11, ?_⟩, fun p => ⟨fun ⟨A, hA, hp⟩ => four_cases hA hp, ?_⟩,
    blocks_charpoly, w00, w10, w01, w11⟩
  · rintro ⟨A, hA, hp⟩
    rcases four_cases hA hp with h | h | h | h <;>
      have := congrArg (eval 2) h <;> norm_num at this
  · rintro ⟨A, hA, hp⟩
    rcases four_cases hA hp with h | h | h | h <;>
      have := congrArg (eval 3) h <;> norm_num at this
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- `m` is the smallest degree of a real polynomial `f ≠ 0` with `f(A) = 0`. -/
def IsSmallestDegree {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (m : ℕ) : Prop :=
  IsLeast {d | ∃ f : ℝ[X], f ≠ 0 ∧ aeval A f = 0 ∧ f.natDegree = d} m

private theorem isSmallestDegree_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (m : ℕ) : IsSmallestDegree A m ↔ m = (minpoly ℝ A).natDegree := by
  have h : IsSmallestDegree A (minpoly ℝ A).natDegree := by
    refine ⟨⟨_, minpoly.ne_zero (Matrix.isIntegral A), minpoly.aeval ℝ A, rfl⟩, ?_⟩
    rintro d ⟨f, hf, h0, rfl⟩
    exact natDegree_le_of_dvd (minpoly.dvd ℝ A h0) hf
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- Two quarter turns and a `1` on the diagonal, with `x` times the identity of size two in the upper
right corner of the part of size four. -/
def turns (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, -1, x, 0, 0; 1, 0, 0, x, 0; 0, 0, 0, -1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]

private theorem turns_charpoly (x : ℝ) :
    (turns x).charpoly = (X ^ 2 + 1) ^ 2 * (X - 1) := by
  have h : charmatrix (turns x) = !![X, 1, -C x, 0, 0; -1, X, 0, -C x, 0; 0, 0, X, 1, 0;
      0, 0, -1, X, 0; 0, 0, 0, 0, X - 1] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [turns]
  rw [Matrix.charpoly, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem turns_value (x : ℝ) :
    aeval (turns x) ((X ^ 2 + 1) * (X - 1) : ℝ[X]) = 0 ↔ x = 0 := by
  have e : aeval (turns x) ((X ^ 2 + 1) * (X - 1) : ℝ[X]) =
      (turns x * turns x + 1) * (turns x - 1) := by simp [pow_two]
  have h1 : turns x * turns x + 1 = !![0, 0, 0, -2 * x, 0; 0, 0, 2 * x, 0, 0; 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0; 0, 0, 0, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turns] <;> ring
  have h2 : turns x - 1 = !![-1, -1, x, 0, 0; 1, -1, 0, x, 0; 0, 0, -1, -1, 0; 0, 0, 1, -1, 0;
      0, 0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turns]
  rw [e, h1, h2]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_succ] using this
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The possible degrees.** `t² + 1` is irreducible over the real numbers. For every real `5` by `5`
matrix with the characteristic polynomial `(t² + 1)²(t - 1)` the smallest degree `m` of an `f ≠ 0`
with `f(A) = 0` is `3` or `5`, and the smallest polynomial is `(t² + 1)(t - 1)` or the characteristic
polynomial. Both occur. So the smallest possible value is `3`, and the largest is `5`. -/
theorem possible_degrees :
    let Possible : Set ℕ := {m | ∃ A : Matrix (Fin 5) (Fin 5) ℝ,
      A.charpoly = (X ^ 2 + 1) ^ 2 * (X - 1) ∧ IsSmallestDegree A m}
    Irreducible (X ^ 2 + 1 : ℝ[X]) ∧
    (∀ A : Matrix (Fin 5) (Fin 5) ℝ, A.charpoly = (X ^ 2 + 1) ^ 2 * (X - 1) →
      ∀ p, IsSmallest A p → p = (X ^ 2 + 1) * (X - 1) ∨ p = (X ^ 2 + 1) ^ 2 * (X - 1)) ∧
    ((turns 0).charpoly = (X ^ 2 + 1) ^ 2 * (X - 1) ∧ IsSmallestDegree (turns 0) 3) ∧
    ((turns 1).charpoly = (X ^ 2 + 1) ^ 2 * (X - 1) ∧ IsSmallestDegree (turns 1) 5) ∧
    Possible = {3, 5} ∧ IsLeast Possible 3 ∧ IsGreatest Possible 5 := by
  intro Possible
  have dq : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have mq : (X ^ 2 + 1 : ℝ[X]).Monic := by monicity!
  have iq : Irreducible (X ^ 2 + 1 : ℝ[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [dq]; decide) fun x hx => ?_
    simp [IsRoot] at hx
    nlinarith [sq_nonneg x]
  have d1 : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  have g3 : ((X ^ 2 + 1) * (X - 1) : ℝ[X]).natDegree = 3 := by rw [mq.natDegree_mul mon1, dq, d1]
  have g5 : ((X ^ 2 + 1) ^ 2 * (X - 1) : ℝ[X]).natDegree = 5 := by
    rw [(mq.pow 2).natDegree_mul mon1, mq.natDegree_pow, dq, d1]
  have cop : IsCoprime (X ^ 2 + 1 : ℝ[X]) (X - 1) := by
    refine (iq.coprime_iff_not_dvd).2 fun h => ?_
    have := natDegree_le_of_dvd h mon1.ne_zero
    omega
  have two : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, A.charpoly = (X ^ 2 + 1) ^ 2 * (X - 1) →
      ∀ p, IsSmallest A p → p = (X ^ 2 + 1) * (X - 1) ∨ p = (X ^ 2 + 1) ^ 2 * (X - 1) := by
    intro A hA p hp
    have h1 : (X ^ 2 + 1 : ℝ[X]) ∣ p :=
      irreducible_dvd iq (hA ▸ ⟨(X ^ 2 + 1) * (X - 1), by ring⟩) hp.2.1
    have h2 : (X - 1 : ℝ[X]) ∣ p := irreducible_dvd irr1 (hA ▸ dvd_mul_left _ _) hp.2.1
    obtain ⟨q, hq⟩ := cop.mul_dvd h1 h2
    have m : ((X ^ 2 + 1) * (X - 1) : ℝ[X]).Monic := mq.mul mon1
    have mq' : q.Monic := m.of_mul_monic_left (hq ▸ hp.1)
    have hdvd : p ∣ (X ^ 2 + 1) ^ 2 * (X - 1) := by
      rw [← hA, (isSmallest_iff A p).1 hp]; exact Matrix.minpoly_dvd_charpoly A
    have hq' : q ∣ X ^ 2 + 1 := by
      refine (mul_dvd_mul_iff_left m.ne_zero).1 ?_
      rw [← hq]
      convert hdvd using 1; ring
    rcases iq.dvd_iff.1 hq' with h | h
    · rw [mq'.isUnit_iff.1 h] at hq
      exact .inl (by rw [hq]; ring)
    · rw [← eq_of_monic_of_associated mq mq' h] at hq
      exact .inr (by rw [hq]; ring)
  have s : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, IsSmallest A (minpoly ℝ A) :=
    fun A => (isSmallest_iff _ _).2 rfl
  have w0 : IsSmallestDegree (turns 0) 3 := by
    rw [isSmallestDegree_iff]
    have b := (s (turns 0)).2.2 _ (mq.mul mon1) ((turns_value 0).2 rfl)
    rcases two _ (turns_charpoly 0) _ (s _) with h | h <;> rw [h] at b ⊢ <;> omega
  have w1 : IsSmallestDegree (turns 1) 5 := by
    rw [isSmallestDegree_iff]
    have b := (s (turns 1)).2.1
    rcases two _ (turns_charpoly 1) _ (s _) with h | h <;> rw [h] at b ⊢
    · exact absurd ((turns_value 1).1 b) one_ne_zero
    · omega
  have hP : Possible = {3, 5} := by
    ext m
    constructor
    · rintro ⟨A, hA, hm⟩
      rw [isSmallestDegree_iff] at hm
      rcases two A hA _ (s A) with h | h <;> rw [h] at hm
      · exact .inl (hm.trans g3)
      · exact .inr (hm.trans g5)
    · rintro (rfl | rfl)
      exacts [⟨_, turns_charpoly 0, w0⟩, ⟨_, turns_charpoly 1, w1⟩]
  refine ⟨iq, two, ⟨turns_charpoly 0, w0⟩, ⟨turns_charpoly 1, w1⟩, hP, ?_, ?_⟩ <;> rw [hP]
  · exact ⟨by simp, by rintro m (rfl | rfl) <;> norm_num⟩
  · exact ⟨by simp, by rintro m (rfl | rfl) <;> norm_num⟩

end Arche.Drills.Items.FourZeros
