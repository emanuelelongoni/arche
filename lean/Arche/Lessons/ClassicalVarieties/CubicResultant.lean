import Arche.Lessons.ClassicalVarieties.ResidualConic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots

/-!
# The resultant in the proof that a smooth cubic surface contains a line

Steps 4 and 5 of geo.classical-varieties.cubic-line.proof. The resultant of a form of degree 2
and a form of degree 3 in two variables is the determinant of size five. For the forms `B_α` and
`C_α` it is a polynomial in `α` that is not constant.
-/

namespace Arche.Lessons.ClassicalVarieties.CubicResultant

open Polynomial Frames ResidualConic

/-- The matrix whose rows are the coefficients of `y²B, ytB, t²B, yC, tC`. -/
def sylvester {R : Type*} [CommRing R] (b₀ b₁ b₂ c₀ c₁ c₂ c₃ : R) : Matrix (Fin 5) (Fin 5) R :=
  !![b₀, b₁, b₂, 0, 0; 0, b₀, b₁, b₂, 0; 0, 0, b₀, b₁, b₂; c₀, c₁, c₂, c₃, 0; 0, c₀, c₁, c₂, c₃]

/-- The resultant, expanded. -/
def res {R : Type*} [CommRing R] (b0 b1 b2 c0 c1 c2 c3 : R) : R :=
  b0 ^ 3 * c3 ^ 2 - b0 ^ 2 * b1 * c2 * c3 + b0 ^ 2 * b2 * c2 ^ 2 - 2 * b0 ^ 2 * b2 * c1 * c3
    + b0 * b1 ^ 2 * c1 * c3 - b0 * b1 * b2 * c1 * c2 + 3 * b0 * b1 * b2 * c0 * c3
    + b0 * b2 ^ 2 * c1 ^ 2 - 2 * b0 * b2 ^ 2 * c0 * c2 - b1 ^ 3 * c0 * c3
    + b1 ^ 2 * b2 * c0 * c2 - b1 * b2 ^ 2 * c0 * c1 + b2 ^ 3 * c0 ^ 2

theorem det_sylvester {R : Type*} [CommRing R] (b0 b1 b2 c0 c1 c2 c3 : R) :
    (sylvester b0 b1 b2 c0 c1 c2 c3).det = res b0 b1 b2 c0 c1 c2 c3 := by
  simp [sylvester, res, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The effect of `y ↦ l y` and of factors `s` and `r` of the two forms. -/
theorem res_scale {R : Type*} [CommRing R] (s r l b0 b1 b2 c0 c1 c2 c3 : R) :
    res (s * l ^ 2 * b0) (s * l * b1) (s * b2) (r * l ^ 3 * c0) (r * l ^ 2 * c1) (r * l * c2)
      (r * c3) = s ^ 3 * r ^ 2 * l ^ 6 * res b0 b1 b2 c0 c1 c2 c3 := by
  unfold res; ring

variable {K : Type*} [Field K]

/-- A linear form that is not 0 can be cancelled, in coefficients. -/
theorem cancel {p q g0 g1 g2 g3 : K} (h : p ≠ 0 ∨ q ≠ 0) (e0 : p * g0 = 0)
    (e1 : p * g1 + q * g0 = 0) (e2 : p * g2 + q * g1 = 0) (e3 : p * g3 + q * g2 = 0)
    (e4 : q * g3 = 0) : g0 = 0 ∧ g1 = 0 ∧ g2 = 0 ∧ g3 = 0 := by
  by_cases hp : p = 0
  · have hq := h.resolve_left (not_not.mpr hp)
    simp only [hp, zero_mul, zero_add, mul_eq_zero, hq, false_or] at e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  · simp only [mul_eq_zero, hp, false_or] at e0
    simp only [e0, mul_zero, add_zero, mul_eq_zero, hp, false_or] at e1
    simp only [e1, mul_zero, add_zero, mul_eq_zero, hp, false_or] at e2
    simp only [e2, mul_zero, add_zero, mul_eq_zero, hp, false_or] at e3
    exact ⟨e0, e1, e2, e3⟩

/-- Step 4: if the resultant is 0, the two forms have a common zero. A row relation is an
equation `U B + V C = 0`. A linear factor of `B` divides `C`, or it divides `V` and can be
cancelled. -/
theorem common_zero [IsAlgClosed K] {b0 b1 b2 c0 c1 c2 c3 : K}
    (h : res b0 b1 b2 c0 c1 c2 c3 = 0) : ∃ y t : K, (y ≠ 0 ∨ t ≠ 0) ∧
      b0 * y ^ 2 + b1 * y * t + b2 * t ^ 2 = 0 ∧
      c0 * y ^ 3 + c1 * y ^ 2 * t + c2 * y * t ^ 2 + c3 * t ^ 3 = 0 := by
  rw [← det_sylvester] at h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  have e3 := congrFun hv 3
  have e4 := congrFun hv 4
  simp [sylvester, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4
  by_contra hc
  push Not at hc
  obtain ⟨p, q, r, s, f⟩ := binary b0 b1 b2
  have f0 : b0 = p * r := by linear_combination f 1 0
  have f2 : b2 = q * s := by linear_combination f 0 1
  have f1 : b1 = p * s + q * r := by linear_combination f 1 1 - f0 - f2
  subst f0 f1 f2
  have full : ¬ ∀ y t : K, (p * y + q * t) * (r * y + s * t) = 0 := by
    intro z
    obtain ⟨y, t, n, e⟩ := cubic_zero c0 c1 c2 c3
    exact hc y t n (by rw [f, z]) e
  have n1 : p ≠ 0 ∨ q ≠ 0 := by
    by_contra n
    push Not at n
    exact full fun y t => by rw [n.1, n.2]; ring
  have n2 : r ≠ 0 ∨ s ≠ 0 := by
    by_contra n
    push Not at n
    exact full fun y t => by rw [n.1, n.2]; ring
  -- `C` is not 0 at the zeros `(q, -p)` and `(s, -r)` of the two factors
  have g1 := hc q (-p) (by rw [neg_ne_zero]; tauto) (by rw [f]; ring)
  have g2 := hc s (-r) (by rw [neg_ne_zero]; tauto) (by rw [f]; ring)
  -- so the first factor divides `V`
  have hV : v 3 * q - v 4 * p = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right g1
    linear_combination q ^ 4 * e0 - q ^ 3 * p * e1 + q ^ 2 * p ^ 2 * e2 - q * p ^ 3 * e3
      + p ^ 4 * e4
  obtain ⟨k, k3, k4⟩ : ∃ k, v 3 = k * p ∧ v 4 = k * q := by
    by_cases hp : p = 0
    · have hq := n1.resolve_left (not_not.mpr hp)
      refine ⟨v 4 / q, ?_, by field_simp⟩
      rw [hp] at hV ⊢
      simpa [hq] using hV
    · exact ⟨v 3 / p, by field_simp, by field_simp; linear_combination -hV⟩
  -- cancel the first factor
  rw [k3] at e0
  rw [k3, k4] at e1 e2 e3
  rw [k4] at e4
  obtain ⟨m0, m1, m2, m3⟩ := cancel (g0 := v 0 * r + k * c0) (g1 := v 0 * s + v 1 * r + k * c1)
    (g2 := v 1 * s + v 2 * r + k * c2) (g3 := v 2 * s + k * c3) n1
    (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
    (by linear_combination e3) (by linear_combination e4)
  -- at the zero of the second factor `k C = 0`, so `k = 0` and `V = 0`
  have k0 : k = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right g2
    linear_combination s ^ 3 * m0 - s ^ 2 * r * m1 + s * r ^ 2 * m2 - r ^ 3 * m3
  rw [k0] at m0 m1 m2 m3 k3 k4
  obtain ⟨w0, w1, w2, -⟩ := cancel (g0 := v 0) (g1 := v 1) (g2 := v 2) (g3 := 0) n2
    (by linear_combination m0) (by linear_combination m1) (by linear_combination m2)
    (by linear_combination m3) (by ring)
  apply v0
  ext i
  fin_cases i
  exacts [w0, w1, w2, by simpa using k3, by simpa using k4]

/-- The coefficients of `g`, in the order `x², xy, xz, y², yz, xt, yt, zt, t²`. The coefficient
of `z²` is 1. -/
structure Quad (R : Type*) where
  (xx xy xz yy yz xt yt zt tt : R)

section forms

variable {R : Type*} [CommRing R] (g : Quad R) (a : R)

/-- The value of `g` at `(1, α, α³, 0)`. -/
def val : R := a ^ 6 + g.xx + g.xy * a + g.xz * a ^ 3 + g.yy * a ^ 2 + g.yz * a ^ 4

/-- The coefficients of `B_α`. -/
def b₀ : R := -3 * a

def b₁ : R := 3 * a ^ 2 * (2 * a ^ 3 + g.xz + g.yz * a) + g.xy + 2 * g.yy * a + g.yz * a ^ 3

def b₂ : R := -val g a * (2 * a ^ 3 + g.xz + g.yz * a) + g.xt + g.yt * a + g.zt * a ^ 3

/-- The coefficients of `C_α`; the coefficient of `y³` is `-1`. -/
def c₁ : R := 9 * a ^ 4 + g.yy + 3 * g.yz * a ^ 2

def c₂ : R := -6 * a ^ 2 * val g a - g.yz * val g a + g.yt + 3 * g.zt * a ^ 2

def c₃ : R := val g a ^ 2 - g.zt * val g a + g.tt

/-- The resultant `R(α)` of `B_α` and `C_α`. -/
def resultant : R := res (b₀ a) (b₁ g a) (b₂ g a) (-1) (c₁ g a) (c₂ g a) (c₃ g a)

/-- The coefficients of `g_ε`. -/
def scaled (e : R) : Quad R where
  xx := g.xx * e ^ 6
  xy := g.xy * e ^ 5
  xz := g.xz * e ^ 3
  yy := g.yy * e ^ 4
  yz := g.yz * e ^ 2
  xt := g.xt * e ^ 9
  yt := g.yt * e ^ 8
  zt := g.zt * e ^ 6
  tt := g.tt * e ^ 12

def Quad.map {S : Type*} (f : R → S) : Quad S where
  xx := f g.xx
  xy := f g.xy
  xz := f g.xz
  yy := f g.yy
  yz := f g.yz
  xt := f g.xt
  yt := f g.yt
  zt := f g.zt
  tt := f g.tt

end forms

/-- Step 5: `R(α) = α²⁷ R̃(1/α)`. -/
theorem compare (g : Quad K) {a : K} (a0 : a ≠ 0) :
    resultant g a = a ^ 27 * resultant (scaled g a⁻¹) 1 := by
  have v : val g a = a ^ 6 * val (scaled g a⁻¹) 1 := by
    simp only [val, scaled]; field_simp
  have e0 : (a ^ 4) ^ 2 * b₀ a = a ^ 9 * b₀ (1 : K) := by simp only [b₀]; ring
  have e1 : a ^ 4 * b₁ g a = a ^ 9 * b₁ (scaled g a⁻¹) 1 := by
    simp only [b₁, scaled]; field_simp
  have e2 : b₂ g a = a ^ 9 * b₂ (scaled g a⁻¹) 1 := by
    simp only [b₂, v]
    generalize val (scaled g a⁻¹) 1 = w
    simp only [scaled]; field_simp
  have e3 : (a ^ 4) ^ 2 * c₁ g a = a ^ 12 * c₁ (scaled g a⁻¹) 1 := by
    simp only [c₁, scaled]; field_simp
  have e4 : a ^ 4 * c₂ g a = a ^ 12 * c₂ (scaled g a⁻¹) 1 := by
    simp only [c₂, v]
    generalize val (scaled g a⁻¹) 1 = w
    simp only [scaled]; field_simp
  have e5 : c₃ g a = a ^ 12 * c₃ (scaled g a⁻¹) 1 := by
    simp only [c₃, v]
    generalize val (scaled g a⁻¹) 1 = w
    simp only [scaled]; field_simp
  -- `y ↦ α⁴ y` on the left, the factors `α⁹` and `α¹²` on the right
  have l := res_scale 1 1 (a ^ 4) (b₀ a) (b₁ g a) (b₂ g a) (-1) (c₁ g a) (c₂ g a) (c₃ g a)
  have r := res_scale (a ^ 9) (a ^ 12) 1 (b₀ (1 : K)) (b₁ (scaled g a⁻¹) 1)
    (b₂ (scaled g a⁻¹) 1) (-1) (c₁ (scaled g a⁻¹) 1) (c₂ (scaled g a⁻¹) 1) (c₃ (scaled g a⁻¹) 1)
  simp only [one_mul, one_pow, mul_one] at l r
  rw [e0, e1, e2, e3, e4, e5, show (a ^ 4) ^ 3 * (-1 : K) = a ^ 12 * -1 by ring, r] at l
  have n : a ^ 24 ≠ 0 := pow_ne_zero _ a0
  apply mul_left_cancel₀ n
  rw [← e2, ← e5] at l
  unfold resultant
  linear_combination -l

theorem eval_resultant (g : Quad K[X]) (a : K[X]) (s : K) :
    (resultant g a).eval s = resultant (g.map (eval s)) (a.eval s) := by
  simp only [resultant, res, b₀, b₁, b₂, c₁, c₂, c₃, val, Quad.map, eval_add, eval_sub, eval_mul,
    eval_pow, eval_neg, eval_ofNat, eval_one]

/-- Step 5: `R(α)` has the degree 27 and the leading coefficient 1. -/
theorem degree_resultant [CharZero K] (g : Quad K) :
    (resultant (g.map C) (X : K[X])).natDegree = 27 ∧
      (resultant (g.map C) (X : K[X])).leadingCoeff = 1 := by
  let R : K[X] := resultant (g.map C) X
  let S : K[X] := resultant (scaled (g.map C) X) 1
  have hR : ∀ a, R.eval a = resultant g a := by
    intro a
    rw [eval_resultant]
    simp [Quad.map]
  have hS : ∀ e, S.eval e = resultant (scaled g e) 1 := by
    intro e
    rw [eval_resultant]
    simp [Quad.map, scaled]
  have hS0 : S.eval 0 = 1 := by
    rw [hS]
    simp only [resultant, res, b₀, b₁, b₂, c₁, c₂, c₃, val, scaled]
    norm_num
  have c0 : S.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hS0]
  have t0 : S.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr (by rw [c0]; exact one_ne_zero))
  have rl : S.reverse.leadingCoeff = 1 := by
    rw [reverse_leadingCoeff, trailingCoeff, t0, c0]
  have rd : S.reverse.natDegree = S.natDegree := by rw [reverse_natDegree, t0, Nat.sub_zero]
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  -- `α ^ n R(α) = α ^ 27 (α ^ n S(1/α))`, where `n` is the degree of `S`
  have e : X ^ S.natDegree * R = X ^ 27 * S.reverse := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {0}ᶜ) ?_ (Set.Finite.infinite_compl (Set.finite_singleton 0))
    intro a ha
    have a0 : a ≠ 0 := ha
    have h1 := compare g a0
    rw [← hR, ← hS] at h1
    let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero a0)
    have h2 := eval₂_reverse_mul_pow (RingHom.id K) a⁻¹ S
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h2
    simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_X]
    have h3 : a ^ S.natDegree * a⁻¹ ^ S.natDegree = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ a0, one_pow]
    rw [h1, ← h2]
    linear_combination a ^ 27 * S.reverse.eval a * h3
  have R1 : R.leadingCoeff = 1 := by
    have := congrArg leadingCoeff e
    simpa [leadingCoeff_mul, rl] using this
  have R0 : R ≠ 0 := by
    intro h
    rw [h] at R1; simp at R1
  have S0 : S.reverse ≠ 0 := by
    intro h
    rw [h] at rl; simp at rl
  have := congrArg natDegree e
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) R0, natDegree_mul (pow_ne_zero _ X_ne_zero) S0,
    natDegree_X_pow, natDegree_X_pow, rd] at this
  exact ⟨by change R.natDegree = 27; omega, R1⟩

/-- Step 4: `R(α)` has a zero. -/
theorem exists_zero [CharZero K] [IsAlgClosed K] (g : Quad K) : ∃ a, resultant g a = 0 := by
  have hd : (resultant (g.map C) (X : K[X])).degree ≠ 0 := by
    intro h
    have := natDegree_eq_of_degree_eq_some (n := 0) (by exact_mod_cast h)
    rw [(degree_resultant g).1] at this
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨a, ?_⟩
  rw [IsRoot, eval_resultant] at ha
  simpa [Quad.map] using ha

end Arche.Lessons.ClassicalVarieties.CubicResultant
