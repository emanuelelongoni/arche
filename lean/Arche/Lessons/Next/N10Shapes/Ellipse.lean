import Arche.Lessons.Next.N10Shapes.Parts
import Arche.Lessons.Conics.Focal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The ellipse in a triangle and the zeros of a derivative

Certificates for `geo.shapes.ellipse.proof` and `geo.shapes.eg-cubic`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Ellipse
open Complex ComplexConjugate Parts

/-- The map `φ(z) = g + Qz + Pz̄`. -/
def φ (a b c z : ℂ) : ℂ := g a b c + Q a b c * z + P a b c * conj z

/-- The image of the circle `|z| = 1/2`. -/
def E (a b c : ℂ) : Set ℂ := φ a b c '' Metric.sphere 0 (1/2)

/-- The half axes. -/
def A (a b c : ℂ) : ℝ := (‖Q a b c‖ + ‖P a b c‖) / 2
def B (a b c : ℂ) : ℝ := (‖Q a b c‖ - ‖P a b c‖) / 2

/-- The direction of the long axis, half the sum of the angles of `Q` and `P`. -/
def κ (a b c : ℂ) : ℝ := (arg (Q a b c) + arg (P a b c)) / 2

/-- The vector from the centre to a focus. -/
def w (a b c : ℂ) : ℂ := √(A a b c ^ 2 - B a b c ^ 2) * exp (κ a b c * I)

variable {a b c : ℂ}

/-- `|Q| > |P|`, because the order is counterclockwise. -/
lemma lt_of_F (H : 0 < F a b c) : ‖P a b c‖ < ‖Q a b c‖ := by
  rw [F_eq] at H
  have := pos_of_mul_pos_right H (by positivity : (0:ℝ) ≤ 3 * √3 / 4)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-! ### Step 1 -/

lemma φ_one : φ a b c 1 = a := by
  rw [φ, map_one, mul_one, mul_one, ← eq_a]
lemma φ_ω : φ a b c ω = b := by
  rw [φ, conj_ω]; linear_combination -eq_b a b c
lemma φ_ω2 : φ a b c (ω ^ 2) = c := by
  rw [φ, map_pow, conj_ω]; linear_combination -eq_c a b c + P a b c * ω * cube_ω

/-- The linear part `z ↦ Qz + Pz̄`. -/
def lin (q p : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := q * z + p * conj z
  map_add' x y := by rw [map_add]; ring
  map_smul' r x := by simp; ring

lemma lin_injective {q p : ℂ} (h : ‖p‖ < ‖q‖) : Function.Injective (lin q p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have e : q * z = -(p * conj z) := eq_neg_of_add_eq_zero_left hz
  have n := congrArg norm e
  rw [norm_mul, norm_neg, norm_mul, RCLike.norm_conj] at n
  by_contra z0
  have := norm_pos_iff.2 z0
  nlinarith

/-- `φ` as an affine bijection of the plane. -/
def φe (a b c : ℂ) (h : ‖P a b c‖ < ‖Q a b c‖) : ℂ ≃ᵃ[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo _ (lin_injective h)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ (g a b c))

lemma φe_apply (h : ‖P a b c‖ < ‖Q a b c‖) (z : ℂ) : φe a b c h z = φ a b c z := by
  change g a b c + (Q a b c * z + P a b c * conj z) = _
  unfold φ; ring

/-! ### Step 2 -/

/-- The points inside the equilateral triangle, by the three side lines. -/
lemma inside {z : ℂ} (h0 : -1/2 < z.re) (h1 : -1/2 < (ω ^ 2 * z).re) (h2 : -1/2 < (ω * z).re) :
    z ∈ interior (convexHull ℝ {1, ω, ω ^ 2}) := by
  let U : Set ℂ := {z | -1/2 < z.re ∧ -1/2 < (ω ^ 2 * z).re ∧ -1/2 < (ω * z).re}
  have o (u : ℂ) : IsOpen {z : ℂ | -1/2 < (u * z).re} := isOpen_lt (by fun_prop) (by fun_prop)
  have o0 : IsOpen {z : ℂ | -1/2 < z.re} := isOpen_lt (by fun_prop) (by fun_prop)
  have oU : IsOpen U := o0.inter ((o (ω ^ 2)).inter (o ω))
  refine interior_maximal ?_ oU ⟨h0, h1, h2⟩
  rintro z ⟨h0, h1, h2⟩
  have s := re_sum z
  have m : ∀ x ∈ ({1, ω, ω ^ 2} : Set ℂ), x ∈ convexHull ℝ {1, ω, ω ^ 2} :=
    fun x hx => subset_convexHull ℝ _ hx
  have := (convex_convexHull ℝ ({1, ω, ω ^ 2} : Set ℂ)).sum_mem (t := Finset.univ)
    (w := ![(1 + 2 * z.re) / 3, (1 + 2 * (ω ^ 2 * z).re) / 3, (1 + 2 * (ω * z).re) / 3])
    (z := ![1, ω, ω ^ 2])
    (by intro i _; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val] <;> linarith)
    (by simp only [Fin.sum_univ_three, Matrix.cons_val]; linarith)
    (by intro i _; fin_cases i <;> exact m _ (by simp))
  convert this using 1
  have re2 (x : ℂ) : (2 * x.re : ℂ) = x + conj x := by
    rw [add_conj]; push_cast; ring
  simp only [Fin.sum_univ_three, Matrix.cons_val, real_smul]
  push_cast
  rw [re2, re2, re2, map_mul, map_mul, map_pow, conj_ω]
  linear_combination (-1/3 : ℂ) * (1 + conj z) * sum_ω
    - (2 * z / 3 + (ω ^ 2 + ω) * conj z / 3) * cube_ω

/-- On the circle `Re z ≥ -1/2`, with equality only at the point where the line touches. -/
lemma tangent {z : ℂ} (h : ‖z‖ = 1/2) : -1/2 < z.re ∨ z = -1/2 := by
  have n : z.re ^ 2 + z.im ^ 2 = 1/4 := by
    have : ‖z‖ ^ 2 = 1/4 := by rw [h]; norm_num
    rw [Complex.sq_norm, normSq_apply] at this; linarith
  have k : -1/2 ≤ z.re := by nlinarith [sq_nonneg z.im]
  rcases k.lt_or_eq with k | k
  · exact Or.inl k
  · right
    have : z.im = 0 := by rw [← k] at n; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact Complex.ext (by rw [← k]; norm_num) (by rw [this]; norm_num)

/-- The points of the circle: three midpoints, all others inside. -/
lemma circle {z : ℂ} (h : ‖z‖ = 1/2) : z = (ω + ω ^ 2) / 2 ∨ z = (ω ^ 2 + 1) / 2 ∨
    z = (1 + ω) / 2 ∨ z ∈ interior (convexHull ℝ {1, ω, ω ^ 2}) := by
  rcases tangent h with h0 | h0
  · rcases tangent (z := ω ^ 2 * z) (by rw [norm_mul, norm_pow, norm_ω, h]; norm_num)
      with h1 | h1
    · rcases tangent (z := ω * z) (by rw [norm_mul, norm_ω, h]; norm_num) with h2 | h2
      · exact Or.inr (Or.inr (Or.inr (inside h0 h1 h2)))
      · right; right; left
        linear_combination ω ^ 2 * h2 - z * cube_ω - sum_ω / 2
    · right; left
      linear_combination ω * h1 - z * cube_ω - sum_ω / 2
  · left; rw [h0]; linear_combination -sum_ω / 2

lemma mid_mem : (ω + ω ^ 2) / 2 ∈ Metric.sphere (0:ℂ) (1/2) ∧
    (ω ^ 2 + 1) / 2 ∈ Metric.sphere (0:ℂ) (1/2) ∧ (1 + ω) / 2 ∈ Metric.sphere (0:ℂ) (1/2) := by
  simp only [mem_sphere_zero_iff_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (ω + ω ^ 2) / 2 = -1/2 by linear_combination sum_ω / 2]; norm_num
  · rw [show (ω ^ 2 + 1) / 2 = -1/2 * ω by linear_combination sum_ω / 2, norm_mul, norm_ω]
    norm_num
  · rw [show (1 + ω) / 2 = -1/2 * ω ^ 2 by linear_combination sum_ω / 2, norm_mul, norm_pow,
      norm_ω]; norm_num

/-- `φ` carries midpoints to midpoints. -/
lemma φ_mid (x y : ℂ) : φ a b c ((x + y) / 2) = (φ a b c x + φ a b c y) / 2 := by
  simp only [φ, map_div₀, map_add, map_ofNat]; ring

/-- `φ` carries the inside of the triangle to the inside. -/
lemma φ_inside (h : ‖P a b c‖ < ‖Q a b c‖) {z : ℂ}
    (hz : z ∈ interior (convexHull ℝ {1, ω, ω ^ 2})) :
    φ a b c z ∈ interior (convexHull ℝ {a, b, c}) := by
  have e : (convexHull ℝ {a, b, c}) = φe a b c h '' convexHull ℝ {1, ω, ω ^ 2} := by
    have := AffineMap.image_convexHull (φe a b c h).toAffineMap ({1, ω, ω ^ 2} : Set ℂ)
    rw [AffineEquiv.coe_toAffineMap] at this
    rw [this, Set.image_insert_eq, Set.image_pair, φe_apply, φe_apply, φe_apply, φ_one, φ_ω, φ_ω2]
  let H : ℂ ≃ₜ ℂ := ⟨(φe a b c h).toEquiv, (φe a b c h).continuous_of_finiteDimensional,
    (φe a b c h).symm.continuous_of_finiteDimensional⟩
  have k : interior (H '' convexHull ℝ {1, ω, ω ^ 2}) =
    H '' interior (convexHull ℝ {1, ω, ω ^ 2}) := (H.image_interior _).symm
  rw [e]
  change _ ∈ interior (H '' _)
  rw [k]
  exact ⟨z, hz, φe_apply h z⟩

/-! ### Step 3 -/

/-- The formula for the points of `E`. -/
lemma φ_circle (t : ℝ) : φ a b c (1 / 2 * exp (t * I)) - g a b c = exp (κ a b c * I) *
    (A a b c * Real.cos (t + (arg (Q a b c) - arg (P a b c)) / 2) +
      I * (B a b c * Real.sin (t + (arg (Q a b c) - arg (P a b c)) / 2))) := by
  set s := t + (arg (Q a b c) - arg (P a b c)) / 2 with hs
  have hq : Q a b c * exp (t * I) = ‖Q a b c‖ * (exp (κ a b c * I) * exp (s * I)) := by
    nth_rewrite 1 [← norm_mul_exp_arg_mul_I (Q a b c)]
    rw [mul_assoc, ← exp_add, ← exp_add]; congr 2
    rw [hs, κ]; push_cast; ring
  have hp : P a b c * exp (-(t * I)) = ‖P a b c‖ * (exp (κ a b c * I) * exp (-(s * I))) := by
    nth_rewrite 1 [← norm_mul_exp_arg_mul_I (P a b c)]
    rw [mul_assoc, ← exp_add, ← exp_add]; congr 2
    rw [hs, κ]; push_cast; ring
  have ce : conj (exp (t * I)) = exp (-(t * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I]; congr 1; ring
  have e1 : exp (s * I) = Real.cos s + Real.sin s * I := by rw [exp_mul_I, ofReal_cos, ofReal_sin]
  have e2 : exp (-(s * I)) = Real.cos s - Real.sin s * I := by
    rw [← neg_mul, exp_mul_I, cos_neg, sin_neg, ofReal_cos, ofReal_sin]; ring
  rw [φ, map_mul, ce, show conj (1/2 : ℂ) = 1/2 by rw [map_div₀, map_one, map_ofNat]]
  calc _ = (Q a b c * exp (t * I) + P a b c * exp (-(t * I))) / 2 := by ring
    _ = _ := by rw [hq, hp, e1, e2, A, B]; push_cast; ring

lemma B_pos (h : ‖P a b c‖ < ‖Q a b c‖) : 0 < B a b c := by unfold B; linarith
lemma B_le : B a b c ≤ A a b c := by unfold A B; linarith [norm_nonneg (P a b c)]

/-- `E` is the ellipse with the half axes `A` and `B`, turned by `κ` and moved to `g`. -/
lemma E_eq (h : ‖P a b c‖ < ‖Q a b c‖) : E a b c =
    {z | ∃ x y : ℝ, x ^ 2 / A a b c ^ 2 + y ^ 2 / B a b c ^ 2 = 1 ∧
      z = g a b c + exp (κ a b c * I) * (x + y * I)} := by
  have hB := B_pos h
  have hA := hB.trans_le B_le
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have nu : ‖u‖ = 1/2 := mem_sphere_zero_iff_norm.1 hu
    have eu : u = 1 / 2 * exp (arg u * I) := by
      nth_rewrite 1 [← norm_mul_exp_arg_mul_I u]; rw [nu]; norm_num
    have := φ_circle (a := a) (b := b) (c := c) (arg u)
    rw [← eu] at this
    refine ⟨A a b c * Real.cos (arg u + (arg (Q a b c) - arg (P a b c)) / 2),
      B a b c * Real.sin (arg u + (arg (Q a b c) - arg (P a b c)) / 2), ?_, ?_⟩
    rotate_left 1
    · rw [sub_eq_iff_eq_add'] at this
      rw [this, mul_comm I, ofReal_mul, ofReal_mul]
    · rw [mul_pow, mul_pow, mul_div_cancel_left₀ _ (by positivity),
        mul_div_cancel_left₀ _ (by positivity), Real.cos_sq_add_sin_sq]
  · rintro ⟨x, y, e, rfl⟩
    set v : ℂ := ⟨x / A a b c, y / B a b c⟩ with hv
    have nv : ‖v‖ = 1 := by
      have : ‖v‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, normSq_apply, ← e, hv]; ring
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have ev := norm_mul_exp_arg_mul_I v
    rw [nv, ofReal_one, one_mul, exp_mul_I] at ev
    have hc : Real.cos (arg v) = x / A a b c := by
      have := congrArg re ev; simpa [← ofReal_cos, ← ofReal_sin, hv] using this
    have hs : Real.sin (arg v) = y / B a b c := by
      have := congrArg im ev; simpa [← ofReal_cos, ← ofReal_sin, hv] using this
    -- with `t` also `s` runs through all angles
    set t := arg v - (arg (Q a b c) - arg (P a b c)) / 2 with ht
    refine ⟨1 / 2 * exp (t * I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, norm_exp_ofReal_mul_I]; norm_num
    · have := φ_circle (a := a) (b := b) (c := c) t
      rw [show t + (arg (Q a b c) - arg (P a b c)) / 2 = arg v by rw [ht]; ring, hc, hs,
        sub_eq_iff_eq_add'] at this
      rw [this, ← ofReal_mul, ← ofReal_mul, mul_div_cancel₀ _ hA.ne', mul_div_cancel₀ _ hB.ne',
        mul_comm I]

/-- `A² - B² = |P||Q|`. -/
lemma sq_sub : A a b c ^ 2 - B a b c ^ 2 = ‖P a b c‖ * ‖Q a b c‖ := by unfold A B; ring

/-- The square of the vector to a focus is `PQ`. -/
lemma w_sq : w a b c ^ 2 = P a b c * Q a b c := by
  have p : (0:ℝ) ≤ ‖P a b c‖ * ‖Q a b c‖ := by positivity
  rw [w, mul_pow, ← ofReal_pow, sq_sub, Real.sq_sqrt p, ← exp_natCast_mul]
  conv_rhs => rw [← norm_mul_exp_arg_mul_I (P a b c), ← norm_mul_exp_arg_mul_I (Q a b c)]
  rw [mul_mul_mul_comm, ← exp_add, ofReal_mul]; congr 2
  rw [κ]; push_cast; ring

/-- By `geo.conics.focal` the points `g ± w` are the foci. -/
lemma focal (h : ‖P a b c‖ < ‖Q a b c‖) (z : ℂ) : z ∈ E a b c ↔
    ‖z - (g a b c + w a b c)‖ + ‖z - (g a b c - w a b c)‖ = 2 * A a b c := by
  have n (k : ℝ) (x y : ℝ) : ‖exp (κ a b c * I) * (x + y * I - k)‖ =
      dist (!₂[x, y] : Conics.Focal.Plane) !₂[k, 0] := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, ← sq_eq_sq₀ (norm_nonneg _) dist_nonneg,
      Conics.Focal.dist_sq, Complex.sq_norm, normSq_apply]
    simp; ring
  have key (x y : ℝ) : ‖g a b c + exp (κ a b c * I) * (x + y * I) - (g a b c + w a b c)‖ +
      ‖g a b c + exp (κ a b c * I) * (x + y * I) - (g a b c - w a b c)‖ = 2 * A a b c ↔
      x ^ 2 / A a b c ^ 2 + y ^ 2 / B a b c ^ 2 = 1 := by
    have fo := Set.ext_iff.1 (Conics.Focal.focal.1 _ _ (B_pos h) B_le) !₂[x, y]
    simp only [Conics.Focal.ellipse, Set.mem_ofPred_eq] at fo
    rw [← n, ← n] at fo
    refine Iff.trans ?_ fo.symm
    rw [show g a b c + exp (κ a b c * I) * (x + y * I) - (g a b c + w a b c) =
      exp (κ a b c * I) * (x + y * I - √(A a b c ^ 2 - B a b c ^ 2)) by unfold w; ring,
      show g a b c + exp (κ a b c * I) * (x + y * I) - (g a b c - w a b c) =
      exp (κ a b c * I) * (x + y * I - (-√(A a b c ^ 2 - B a b c ^ 2) : ℝ)) by
        unfold w; push_cast; ring]
  rw [E_eq h]
  constructor
  · rintro ⟨x, y, e, rfl⟩; exact (key x y).2 e
  · intro k
    have ne := exp_ne_zero (κ a b c * I)
    set v := (z - g a b c) / exp (κ a b c * I) with hv
    have ez : z = g a b c + exp (κ a b c * I) * (v.re + v.im * I) := by
      rw [re_add_im, hv]; field_simp; ring
    rw [ez] at k ⊢
    exact ⟨v.re, v.im, (key _ _).1 k, rfl⟩

lemma focus_iff (z : ℂ) : (z - g a b c) ^ 2 = P a b c * Q a b c ↔
    z = g a b c + w a b c ∨ z = g a b c - w a b c := by
  rw [← w_sq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (k | k)
    · left; linear_combination k
    · right; linear_combination k
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

/-- The foci are equal exactly for equilateral triangles. -/
lemma foci_eq (H : 0 < F a b c) :
    g a b c + w a b c = g a b c - w a b c ↔ Equilateral a b c := by
  have hQ : Q a b c ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (lt_of_F H))
  have e1 : g a b c + w a b c = g a b c - w a b c ↔ P a b c = 0 := by
    constructor
    · intro k
      have : w a b c = 0 := by linear_combination k / 2
      have q := w_sq (a := a) (b := b) (c := c)
      rw [this, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at q
      exact q.resolve_right hQ
    · intro k
      have q := w_sq (a := a) (b := b) (c := c)
      rw [k, zero_mul, sq_eq_zero_iff] at q
      rw [q]; ring
  rw [e1, P_zero]
  constructor
  · rintro (k | ⟨rfl, rfl⟩)
    · exact k.1
    · exact absurd H (by rw [F_cross]; simp)
  · exact fun k => Or.inl ⟨k, H⟩

/-! ### Step 4 -/

/-- The zeros of `f(g + z)` give its coefficients. -/
lemma cubic (z : ℂ) : (g a b c + z - a) * (g a b c + z - b) * (g a b c + z - c) =
    z ^ 3 - 3 * P a b c * Q a b c * z - (P a b c ^ 3 + Q a b c ^ 3) := by
  set q := Q a b c
  set p := P a b c
  set r₀ := q + p with h0
  set r₁ := ω * q + ω ^ 2 * p with h1
  set r₂ := ω ^ 2 * q + ω * p with h2
  have ea : g a b c + z - a = z - r₀ := by linear_combination -eq_a a b c
  have eb : g a b c + z - b = z - r₁ := by linear_combination -eq_b a b c
  have ec : g a b c + z - c = z - r₂ := by linear_combination -eq_c a b c
  have s : r₀ + r₁ + r₂ = 0 := by rw [h0, h1, h2]; linear_combination (q + p) * sum_ω
  have r12 : r₁ * r₂ = q ^ 2 + p ^ 2 - p * q := by
    rw [h1, h2]
    linear_combination (q ^ 2 + p ^ 2 + ω * p * q) * cube_ω + p * q * sum_ω
  have prod : r₀ * r₁ * r₂ = q ^ 3 + p ^ 3 := by rw [mul_assoc, r12, h0]; ring
  have pairs : r₀ * r₁ + r₁ * r₂ + r₂ * r₀ = -3 * p * q := by
    calc _ = r₁ * r₂ - r₀ ^ 2 := by linear_combination r₀ * s
      _ = _ := by rw [r12, h0]; ring
  rw [ea, eb, ec]
  linear_combination -z ^ 2 * s + z * pairs - prod

lemma cubic_deriv (z : ℂ) : deriv (fun z => (z - a) * (z - b) * (z - c)) (g a b c + z) =
    3 * (z ^ 2 - P a b c * Q a b c) := by
  have e : (fun z => (z - a) * (z - b) * (z - c)) = fun z => (z - g a b c) ^ 3 -
      3 * P a b c * Q a b c * (z - g a b c) - (P a b c ^ 3 + Q a b c ^ 3) := by
    funext z
    have := cubic (a := a) (b := b) (c := c) (z - g a b c)
    rwa [add_sub_cancel] at this
  have d := ((((hasDerivAt_id' (g a b c + z)).sub_const (g a b c)).pow 3).sub
    (((hasDerivAt_id' (g a b c + z)).sub_const (g a b c)).const_mul
      (3 * P a b c * Q a b c))).sub_const (P a b c ^ 3 + Q a b c ^ 3)
  rw [e]
  refine d.deriv.trans ?_
  simp; ring

/-- `geo.shapes.ellipse.proof`. The inside of a triangle is the interior of the convex hull. -/
theorem ellipse (a b c : ℂ) (H : 0 < F a b c) :
    -- (a)
    (∃ e : ℂ ≃ᵃ[ℝ] ℂ, ⇑e = φ a b c) ∧ φ a b c 1 = a ∧ φ a b c ω = b ∧ φ a b c (ω ^ 2) = c ∧
    ((b + c) / 2 ∈ E a b c ∧ (c + a) / 2 ∈ E a b c ∧ (a + b) / 2 ∈ E a b c) ∧
    (∀ z ∈ E a b c, z ≠ (b + c) / 2 → z ≠ (c + a) / 2 → z ≠ (a + b) / 2 →
      z ∈ interior (convexHull ℝ {a, b, c})) ∧
    -- (b) the ellipse, turned by `κ` and moved to `g`; its foci `g ± w`
    (0 < B a b c ∧ B a b c ≤ A a b c ∧ E a b c =
      {z | ∃ x y : ℝ, x ^ 2 / A a b c ^ 2 + y ^ 2 / B a b c ^ 2 = 1 ∧
        z = g a b c + exp (κ a b c * I) * (x + y * I)}) ∧
    (∀ z, z ∈ E a b c ↔
      ‖z - (g a b c + w a b c)‖ + ‖z - (g a b c - w a b c)‖ = 2 * A a b c) ∧
    (∀ z, (z - g a b c) ^ 2 = P a b c * Q a b c ↔
      z = g a b c + w a b c ∨ z = g a b c - w a b c) ∧
    (g a b c + w a b c = g a b c - w a b c ↔ Equilateral a b c) ∧
    -- (c)
    (∀ z, (g a b c + z - a) * (g a b c + z - b) * (g a b c + z - c) =
      z ^ 3 - 3 * P a b c * Q a b c * z - (P a b c ^ 3 + Q a b c ^ 3)) ∧
    (∀ z, deriv (fun z => (z - a) * (z - b) * (z - c)) (g a b c + z) =
      3 * (z ^ 2 - P a b c * Q a b c)) ∧
    (∀ z, deriv (fun z => (z - a) * (z - b) * (z - c)) z = 0 ↔
      z = g a b c + w a b c ∨ z = g a b c - w a b c) := by
  have h := lt_of_F H
  obtain ⟨m1, m2, m3⟩ := mid_mem
  have i1 : φ a b c ((ω + ω ^ 2) / 2) = (b + c) / 2 := by rw [φ_mid, φ_ω, φ_ω2]
  have i2 : φ a b c ((ω ^ 2 + 1) / 2) = (c + a) / 2 := by rw [φ_mid, φ_one, φ_ω2]
  have i3 : φ a b c ((1 + ω) / 2) = (a + b) / 2 := by rw [φ_mid, φ_one, φ_ω]
  refine ⟨⟨φe a b c h, funext (φe_apply h)⟩, φ_one, φ_ω, φ_ω2,
    ⟨⟨_, m1, i1⟩, ⟨_, m2, i2⟩, ⟨_, m3, i3⟩⟩, ?_, ⟨B_pos h, B_le, E_eq h⟩, focal h, focus_iff,
    foci_eq H, cubic, cubic_deriv, fun z => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ n1 n2 n3
    rcases circle (mem_sphere_zero_iff_norm.1 hu) with rfl | rfl | rfl | k
    · exact absurd i1 n1
    · exact absurd i2 n2
    · exact absurd i3 n3
    · exact φ_inside h k
  · have := cubic_deriv (a := a) (b := b) (c := c) (z - g a b c)
    rw [add_sub_cancel] at this
    rw [this, mul_eq_zero, or_iff_right (by norm_num), sub_eq_zero, focus_iff]

/-- The remark on cubic equations: for `PQ = m` and `P³ + Q³ = n` the three sums are the solutions
of `z³ - 3mz - n = 0`, and `P³`, `Q³` are the zeros of `t² - nt + m³`. -/
theorem solve (p q m n : ℂ) (h1 : p * q = m) (h2 : p ^ 3 + q ^ 3 = n) :
    (∀ z, z ^ 3 - 3 * m * z - n = 0 ↔
      z = q + p ∨ z = ω * q + ω ^ 2 * p ∨ z = ω ^ 2 * q + ω * p) ∧
    ∀ t, t ^ 2 - n * t + m ^ 3 = 0 ↔ t = p ^ 3 ∨ t = q ^ 3 := by
  constructor
  · intro z
    obtain ⟨hg, hP, hQ⟩ := back 0 p q
    simp only [zero_add] at hg hP hQ
    have := cubic (a := q + p) (b := ω * q + ω ^ 2 * p) (c := ω ^ 2 * q + ω * p) z
    rw [hg, hP, hQ, zero_add] at this
    rw [show z ^ 3 - 3 * m * z - n = z ^ 3 - 3 * p * q * z - (p ^ 3 + q ^ 3) by
      rw [← h1, ← h2]; ring, ← this, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero, or_assoc]
  · intro t
    rw [show t ^ 2 - n * t + m ^ 3 = (t - p ^ 3) * (t - q ^ 3) by rw [← h1, ← h2]; ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### The example `z³ - 6z - 9 = 0` -/

/-- The three solutions. -/
def a₀ : ℂ := 3
def b₀ : ℂ := -3/2 + √3/2 * I
def c₀ : ℂ := -3/2 - √3/2 * I

lemma sums : a₀ = 2 + 1 ∧ b₀ = ω * 2 + ω ^ 2 * 1 ∧ c₀ = ω ^ 2 * 2 + ω * 1 := by
  refine ⟨by unfold a₀; norm_num, ?_, ?_⟩
  · unfold b₀; linear_combination -ω_add - sum_ω
  · unfold c₀; linear_combination ω_add - 2 * sum_ω

lemma parts₀ : g a₀ b₀ c₀ = 0 ∧ P a₀ b₀ c₀ = 1 ∧ Q a₀ b₀ c₀ = 2 := by
  obtain ⟨h1, h2, h3⟩ := sums
  have := back 0 1 2
  simp only [zero_add] at this
  rwa [← h1, ← h2, ← h3] at this

lemma F₀ : F a₀ b₀ c₀ = 9 * √3 / 4 := by
  obtain ⟨-, hP, hQ⟩ := parts₀
  rw [F_eq, hP, hQ]; norm_num; ring

lemma axes₀ : A a₀ b₀ c₀ = 3/2 ∧ B a₀ b₀ c₀ = 1/2 ∧ κ a₀ b₀ c₀ = 0 ∧ w a₀ b₀ c₀ = √2 := by
  obtain ⟨-, hP, hQ⟩ := parts₀
  have hA : A a₀ b₀ c₀ = 3/2 := by rw [A, hP, hQ]; norm_num
  have hB : B a₀ b₀ c₀ = 1/2 := by rw [B, hP, hQ]; norm_num
  have hκ : κ a₀ b₀ c₀ = 0 := by
    rw [κ, hP, hQ, arg_one, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hA, hB, hκ, by rw [w, hA, hB, hκ]; norm_num⟩

/-- `geo.shapes.eg-cubic`. -/
theorem egCubic :
    -- the solutions
    (∀ z : ℂ, z ^ 3 - 6 * z - 9 = 0 ↔ z = 3 ∨ z = -3/2 + √3/2 * I ∨ z = -3/2 - √3/2 * I) ∧
    -- the triangle is isosceles, and the sum of two equilateral triangles
    (‖a₀ - b₀‖ = ‖a₀ - c₀‖ ∧ ‖b₀ - c₀‖ = √3 ∧
      a₀ = 2 + 1 ∧ b₀ = ω * 2 + ω ^ 2 * 1 ∧ c₀ = ω ^ 2 * 2 + ω * 1 ∧
      (Equilateral 2 (ω * 2) (ω ^ 2 * 2) ∧ 0 < F 2 (ω * 2) (ω ^ 2 * 2) ∧
        ‖(2:ℂ)‖ = 2 ∧ ‖ω * 2‖ = 2 ∧ ‖ω ^ 2 * 2‖ = 2) ∧
      (Equilateral 1 (ω ^ 2 * 1) (ω * 1) ∧ F 1 (ω ^ 2 * 1) (ω * 1) < 0 ∧
        ‖(1:ℂ)‖ = 1 ∧ ‖ω ^ 2 * 1‖ = 1 ∧ ‖ω * 1‖ = 1)) ∧
    -- the ellipse, its foci, and the point where it touches the vertical side
    (∀ z, z ∈ E a₀ b₀ c₀ ↔ z.re ^ 2 / (9/4) + z.im ^ 2 / (1/4) = 1) ∧
    (∀ z, z ∈ E a₀ b₀ c₀ ↔ ‖z - √2‖ + ‖z + √2‖ = 3) ∧
    ((b₀ + c₀) / 2 = -3/2 ∧ (-3/2 : ℂ) ∈ E a₀ b₀ c₀ ∧ b₀.re = -3/2 ∧ c₀.re = -3/2 ∧
      ∀ z ∈ E a₀ b₀ c₀, z ≠ -3/2 → -3/2 < z.re) ∧
    (∀ z : ℂ, deriv (fun z : ℂ => z ^ 3 - 6 * z - 9) z = 3 * z ^ 2 - 6) ∧
    (∀ z : ℂ, 3 * z ^ 2 - 6 = 0 ↔ z = √2 ∨ z = -√2) ∧
    -- the area, and the altitude on the vertical side
    (MeasureTheory.volume (convexHull ℝ {a₀, b₀, c₀})).toReal = 9 * √3 / 4 ∧
    Metric.infDist a₀ (line[ℝ, b₀, c₀] : Set ℂ) = 9/2 ∧ √3 * (9/2) / 2 = 9 * √3 / 4 := by
  obtain ⟨hg, hP, hQ⟩ := parts₀
  obtain ⟨hA, hB, hκ, hw⟩ := axes₀
  obtain ⟨sa, sb, sc⟩ := sums
  have hF : 0 < F a₀ b₀ c₀ := by rw [F₀]; positivity
  obtain ⟨-, -, -, -, ⟨m, -, -⟩, -, ⟨-, -, eE⟩, fo, -⟩ := ellipse a₀ b₀ c₀ hF
  have mid : (b₀ + c₀) / 2 = -3/2 := by unfold b₀ c₀; ring
  have rb : b₀.re = -3/2 := by simp [b₀]
  have rc : c₀.re = -3/2 := by simp [c₀]
  have mem (z : ℂ) : z ∈ E a₀ b₀ c₀ ↔ z.re ^ 2 / (9/4) + z.im ^ 2 / (1/4) = 1 := by
    rw [eE, hA, hB, hκ, hg]
    constructor
    · rintro ⟨x, y, e, rfl⟩
      norm_num at e ⊢; exact e
    · intro e
      exact ⟨z.re, z.im, by norm_num at e ⊢; exact e, by simp⟩
  have t1 := turn_ccw (q := 2) (by norm_num)
  have t2 := turn_cw (p := 1) one_ne_zero
  refine ⟨?_, ⟨?_, ?_, sa, sb, sc, ⟨t1.1, t1.2.1, by simp, by simp [norm_ω], by simp [norm_ω]⟩,
    ⟨t2.1, t2.2.1, by simp, by simp [norm_ω], by simp [norm_ω]⟩⟩, mem, ?_,
    ⟨mid, mid ▸ m, rb, rc, ?_⟩, ?_, ?_, ?_, ?_, by ring⟩
  · intro z
    have := (solve 1 2 2 9 (by norm_num) (by norm_num)).1 z
    rw [← sa, ← sb, ← sc] at this
    change _ ↔ z = a₀ ∨ z = b₀ ∨ z = c₀
    rw [← this]
    norm_num
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [normSq_apply, a₀, b₀, c₀]
  · rw [show b₀ - c₀ = √3 * I by unfold b₀ c₀; ring, norm_mul, norm_I, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
  · intro z
    rw [fo, hA, hg, hw, zero_add, zero_sub, sub_neg_eq_add]; norm_num
  · intro z hz ne
    have e := (mem z).1 hz
    have k : -3/2 ≤ z.re := by nlinarith [sq_nonneg z.im]
    refine lt_of_le_of_ne k fun k => ne ?_
    have : z.im = 0 := by
      rw [← k] at e; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact Complex.ext (by rw [← k]; norm_num) (by rw [this]; norm_num)
  · intro z
    refine ((((hasDerivAt_id' z).pow 3).sub ((hasDerivAt_id' z).const_mul 6)).sub_const
      9).deriv.trans ?_
    simp
  · intro z
    have two : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← sq_eq_sq_iff_eq_or_eq_neg, two]
    constructor
    · intro k; linear_combination k / 3
    · intro k; linear_combination 3 * k
  · rw [← abs_F, abs_of_pos hF, F₀]
  · have on (q : ℂ) (hq : q ∈ line[ℝ, b₀, c₀]) : q.re = -3/2 := by
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hq
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, add_re, re_ofReal_mul,
        sub_re, rb, rc]; ring
    have mm : (-3/2 : ℂ) ∈ line[ℝ, b₀, c₀] := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1/2, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, ← mid]; push_cast; ring
    apply le_antisymm
    · refine (Metric.infDist_le_dist_of_mem mm).trans (le_of_eq ?_)
      rw [dist_eq_norm, a₀, show (3 - -3/2 : ℂ) = ((9/2 : ℝ) : ℂ) by push_cast; ring, norm_real]
      norm_num
    · refine (Metric.le_infDist ⟨_, mm⟩).2 fun q hq => ?_
      have := (le_abs_self _).trans (abs_re_le_norm (a₀ - q))
      rw [sub_re, on q hq] at this
      rw [dist_eq_norm]
      have r3 : a₀.re = 3 := by simp [a₀]
      linarith

end Arche.Lessons.Next.N10Shapes.Ellipse
