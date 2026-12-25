import Arche.Lessons.First.W8Whole.Conjugates
import Arche.Lessons.First.W8Whole.NormIntegral
import Arche.Lessons.NumberFieldUnits.CubeRootTwo

/-! Norms in `ℚ(∛2)`, and two numbers with an integer norm that are not algebraic integers. -/

namespace Arche.Lessons.First.W8Whole.NormExamples

open Polynomial IntermediateField Module
open Arche.Lessons.First.W7Extensions.Multiplication (mat multiplication)
open NormIntegral (norm_integral)

/-! ### The field of the cube root of two

The field `K = ℚ(θ)` inside `ℝ`, the element `t = θ` of `K`, its basis `B = (1, θ, θ²)` and the
notation `el a b c = a + bθ + cθ²` are those of `NumberFieldUnits.CubeRootTwo`. -/

section Cubic
open NumberFieldUnits.CubeRootTwo

theorem basis_values : B 0 = 1 ∧ B 1 = t ∧ B 2 = t ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [B_apply]

/-- The products of `α` with `θ` and `θ²`. -/
theorem products (a b c : ℚ) :
    el a b c * t = el (2 * c) a b ∧ el a b c * t ^ 2 = el (2 * b) (2 * c) a := by
  constructor <;> unfold el <;> push_cast
  · linear_combination (c : K) * t_cube
  · linear_combination ((b : K) + c * t) * t_cube

/-- The columns of the matrix are the coordinates of `α`, `αθ` and `αθ²`. -/
theorem matrix (a b c : ℚ) :
    mat B (el a b c) = !![a, 2 * c, 2 * b; b, a, 2 * c; c, b, a] := by
  obtain ⟨h0, h1, h2⟩ := basis_values
  apply Matrix.ext
  intro i j
  rw [mat, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  fin_cases j
  · change B.repr (el a b c * B 0) i = _
    rw [h0, mul_one, B_repr]; fin_cases i <;> rfl
  · change B.repr (el a b c * B 1) i = _
    rw [h1, (products a b c).1, B_repr]; fin_cases i <;> rfl
  · change B.repr (el a b c * B 2) i = _
    rw [h2, (products a b c).2, B_repr]; fin_cases i <;> rfl

theorem trace_norm (a b c : ℚ) : (mat B (el a b c)).trace = 3 * a ∧
    (mat B (el a b c)).det = a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c := by
  rw [matrix]
  constructor
  · simp [Matrix.trace_fin_three]; ring
  · simp [Matrix.det_fin_three]; ring

theorem t_integral : IsIntegral ℤ t := by
  refine IsIntegral.of_pow (n := 3) (by norm_num) ?_
  rw [t_cube]
  exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := K) (x := 2)

/-- `1 + θ + θ²` has the norm `1` and is a unit. -/
theorem unit : (mat B (1 + t + t ^ 2)).det = 1 ∧
    (∃ β : K, IsIntegral ℤ β ∧ (1 + t + t ^ 2) * β = 1) ∧ (t - 1) * (1 + t + t ^ 2) = 1 := by
  have e : 1 + t + t ^ 2 = el 1 1 1 := by simp [el]
  have norm : (mat B (1 + t + t ^ 2)).det = 1 := by rw [e, (trace_norm 1 1 1).2]; norm_num
  have whole : IsIntegral ℤ (1 + t + t ^ 2) :=
    (isIntegral_one.add t_integral).add (t_integral.pow 2)
  exact ⟨norm, ((norm_integral B _).2.2 whole).mpr (Or.inl norm), by linear_combination t_cube⟩

/-- The characteristic polynomial of `γ = 1 + θ + θ²` is `X³ - 3X² - 3X - 1`. An element is a root of its
characteristic polynomial, so `γ (γ² - 3γ - 3) = 1`, and with `γ² = 5 + 4θ + 3θ²` the bracket is
`θ - 1`. -/
theorem inverse : (mat B (1 + t + t ^ 2)).charpoly = X ^ 3 - 3 * X ^ 2 - 3 * X - 1 ∧
    (1 + t + t ^ 2) * ((1 + t + t ^ 2) ^ 2 - 3 * (1 + t + t ^ 2) - 3) = 1 ∧
    (1 + t + t ^ 2) ^ 2 = 5 + 4 * t + 3 * t ^ 2 ∧
    (1 + t + t ^ 2) ^ 2 - 3 * (1 + t + t ^ 2) - 3 = t - 1 := by
  have e : 1 + t + t ^ 2 = el 1 1 1 := by simp [el]
  have char : (mat B (1 + t + t ^ 2)).charpoly = X ^ 3 - 3 * X ^ 2 - 3 * X - 1 := by
    rw [e, matrix, Matrix.charpoly, Matrix.det_fin_three]
    have c2 : (C 2 : ℚ[X]) = 2 := rfl
    simp [c2]
    ring
  have root : aeval (1 + t + t ^ 2) (mat B (1 + t + t ^ 2)).charpoly = 0 := by
    obtain ⟨d, h⟩ := (multiplication B).2.2 (1 + t + t ^ 2)
    have pos := Nat.div_pos (Nat.le_of_dvd finrank_pos d)
      (minpoly.natDegree_pos (IsIntegral.of_finite ℚ (1 + t + t ^ 2)))
    rw [h, map_pow, minpoly.aeval, zero_pow pos.ne']
  have square : (1 + t + t ^ 2) ^ 2 = 5 + 4 * t + 3 * t ^ 2 := by
    linear_combination (2 + t) * t_cube
  refine ⟨char, ?_, square, by rw [square]; ring⟩
  rw [char] at root
  simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat] at root
  linear_combination root

/-- `1 + θ` has the norm `3`, so its inverse is not an algebraic integer; it divides `3`. -/
theorem not_unit : (mat B (1 + t)).det = 3 ∧ ¬ IsIntegral ℤ (1 + t)⁻¹ ∧
    (1 + t) * (1 - t + t ^ 2) = 3 := by
  have e : 1 + t = el 1 1 0 := by simp [el]
  have norm : (mat B (1 + t)).det = 3 := by rw [e, (trace_norm 1 1 0).2]; norm_num
  have product : (1 + t) * (1 - t + t ^ 2) = 3 := by linear_combination t_cube
  have ne : 1 + t ≠ 0 := fun h => by rw [h, zero_mul] at product; norm_num at product
  refine ⟨norm, fun h => ?_, product⟩
  have := ((norm_integral B _).2.2 (isIntegral_one.add t_integral)).mp
    ⟨_, h, mul_inv_cancel₀ ne⟩
  rw [norm] at this
  norm_num at this

/-- `ω = (-1 + √-3) / 2`. -/
noncomputable def ω : ℂ := (-1 + (√3 : ℝ) * Complex.I) / 2

theorem ω_sum : ω ^ 2 + ω + 1 = 0 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold ω
  linear_combination (Complex.I ^ 2 / 4) * h + (3 / 4) * Complex.I_sq

theorem ω_im : ω.im = √3 / 2 ∧ (ω ^ 2).im = -(√3 / 2) := by
  have h : ω.im = √3 / 2 := by simp [ω]
  refine ⟨h, ?_⟩
  rw [show ω ^ 2 = -ω - 1 by linear_combination ω_sum]
  simp [h]

theorem θ_cube' : (θ : ℂ) ^ 3 = 2 := by exact_mod_cast θ_cube

theorem not_real : (ω * θ).im ≠ 0 ∧ (ω ^ 2 * θ).im ≠ 0 := by
  have s : (0 : ℝ) < √3 / 2 := by positivity
  rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal, ω_im.1, ω_im.2]
  exact ⟨(mul_pos s θ_pos).ne', (mul_neg_of_neg_of_pos (neg_lt_zero.mpr s) θ_pos).ne⟩

theorem distinct : (θ : ℂ) ≠ ω * θ ∧ (θ : ℂ) ≠ ω ^ 2 * θ ∧ ω * θ ≠ ω ^ 2 * θ := by
  refine ⟨fun h => not_real.1 (by rw [← h, Complex.ofReal_im]),
    fun h => not_real.2 (by rw [← h, Complex.ofReal_im]), fun h => ?_⟩
  have := congrArg Complex.im h
  have s : (0 : ℝ) < √3 / 2 * θ := mul_pos (by positivity) θ_pos
  rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal, ω_im.1, ω_im.2] at this
  linarith

/-- The homomorphisms of `K` to `ℂ` send `θ` to `θ`, `ωθ` and `ω²θ`, each by exactly one. -/
theorem images : (∀ σ : K →+* ℂ, σ t = θ ∨ σ t = ω * θ ∨ σ t = ω ^ 2 * θ) ∧
    ∀ r : ℂ, r = θ ∨ r = ω * θ ∨ r = ω ^ 2 * θ → ∃! σ : K →+* ℂ, σ t = r := by
  have ω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sum
  constructor
  · intro σ
    have h : (σ t) ^ 3 = 2 := by rw [← map_pow, t_cube, map_ofNat]
    have : (σ t - θ) * ((σ t - ω * θ) * (σ t - ω ^ 2 * θ)) = 0 := by
      linear_combination h - ω3 * (θ : ℂ) ^ 3 - θ_cube' -
        (σ t * θ * (σ t - θ * ω)) * ω_sum
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr ((mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp)
  · intro r hr
    have cube : r ^ 3 = 2 := by
      rcases hr with rfl | rfl | rfl
      · exact θ_cube'
      · rw [mul_pow, ω3, θ_cube', one_mul]
      · rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, ω3, θ_cube']; norm_num
    obtain ⟨e, he⟩ := Embeddings.step1 (algebraMap ℚ ℂ) θ θ_integralQ
    have poly : minpoly ℚ θ = X ^ 3 - C 2 := by
      have monic : (X ^ 3 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 three_ne_zero
      have vanish : aeval θ (X ^ 3 - C 2 : ℚ[X]) = 0 := by simp [θ_cube]
      have deg : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C _
      refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic θ_integralQ) monic
        (minpoly.dvd ℚ θ vanish) ?_).symm
      rw [deg, minimal]
    have root : ((minpoly ℚ θ).map (algebraMap ℚ ℂ)).eval r = 0 := by
      rw [poly]; simp [cube]
    refine ⟨(e.symm ⟨r, root⟩).1, ?_, fun σ hσ => ?_⟩
    · have := he (e.symm ⟨r, root⟩)
      rw [e.apply_symm_apply] at this
      exact this.symm
    · have : e ⟨σ, fun x => by simp⟩ = ⟨r, root⟩ := Subtype.ext ((he _).trans hσ)
      rw [← this, e.symm_apply_apply]

/-- The remark in the statement `nt.whole.embeddings`: only one image of `K` lies in `ℝ`. -/
theorem one_real : ∃! σ : K →+* ℂ, ∀ x, (σ x).im = 0 := by
  refine ⟨Complex.ofRealHom.comp (algebraMap K ℝ), fun x => Complex.ofReal_im _, fun σ h => ?_⟩
  refine (images.2 θ (Or.inl rfl)).unique ?_ rfl
  rcases images.1 σ with e | e | e
  · exact e
  · exact absurd (e ▸ h t) not_real.1
  · exact absurd (e ▸ h t) not_real.2

/-- For `1 + θ` the product of the three images is the norm. -/
theorem product_images :
    ∏ σ : K →+* ℂ, σ (1 + t) = (1 + θ) * (1 + ω * θ) * (1 + ω ^ 2 * θ) ∧
    (1 + θ) * (1 + ω * θ) * (1 + ω ^ 2 * θ) = 1 + (θ : ℂ) ^ 3 ∧ 1 + (θ : ℂ) ^ 3 = 3 ∧
    ((mat B (1 + t)).det : ℂ) = ∏ σ : K →+* ℂ, σ (1 + t) := by
  classical
  have ω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sum
  obtain ⟨d1, d2, d3⟩ := distinct
  have inj : Function.Injective fun σ : K →+* ℂ => σ t := fun σ ρ h =>
    (images.2 (ρ t) (images.1 ρ)).unique h rfl
  have all : Finset.univ.image (fun σ : K →+* ℂ => σ t) =
      ({(θ : ℂ), ω * θ, ω ^ 2 * θ} : Finset ℂ) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨σ, h⟩ => h ▸ images.1 σ, fun h => (images.2 r h).exists⟩
  refine ⟨?_, ?_, by rw [θ_cube']; norm_num, (Conjugates.conjugates B (1 + t)).2.1⟩
  · have := Finset.prod_image (s := Finset.univ) (g := fun σ : K →+* ℂ => σ t)
      (f := fun z => 1 + z) inj.injOn
    rw [all, Finset.prod_insert (by simp [d1, d2]), Finset.prod_insert (by simp [d3]),
      Finset.prod_singleton] at this
    simp only [map_add, map_one]
    rw [← this, mul_assoc]
  · linear_combination (θ : ℂ) * (1 + ω * θ) * ω_sum + (θ : ℂ) ^ 3 * ω3

end Cubic

/-- `nt.whole.eg-cubic-norm`. -/
theorem cubic_norm :
    open NumberFieldUnits.CubeRootTwo in
    (B 0 = 1 ∧ B 1 = t ∧ B 2 = t ^ 2 ∧ t ^ 3 = 2) ∧
    (∀ a b c : ℚ, el a b c * t = el (2 * c) a b ∧ el a b c * t ^ 2 = el (2 * b) (2 * c) a ∧
      mat B (el a b c) = !![a, 2 * c, 2 * b; b, a, 2 * c; c, b, a] ∧
      (mat B (el a b c)).trace = 3 * a ∧
      (mat B (el a b c)).det = a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) ∧
    ((mat B (1 + t + t ^ 2)).det = 1 ∧ (∃ β : K, IsIntegral ℤ β ∧ (1 + t + t ^ 2) * β = 1) ∧
      (mat B (1 + t + t ^ 2)).charpoly = X ^ 3 - 3 * X ^ 2 - 3 * X - 1 ∧
      (1 + t + t ^ 2) * ((1 + t + t ^ 2) ^ 2 - 3 * (1 + t + t ^ 2) - 3) = 1 ∧
      (1 + t + t ^ 2) ^ 2 = 5 + 4 * t + 3 * t ^ 2 ∧
      (1 + t + t ^ 2) ^ 2 - 3 * (1 + t + t ^ 2) - 3 = t - 1 ∧
      (t - 1) * (1 + t + t ^ 2) = 1) ∧
    ((mat B (1 + t)).det = 3 ∧ ¬ IsIntegral ℤ (1 + t)⁻¹ ∧ (1 + t) * (1 - t + t ^ 2) = 3) ∧
    ((∀ σ : K →+* ℂ, σ t = θ ∨ σ t = ω * θ ∨ σ t = ω ^ 2 * θ) ∧
      (∀ r : ℂ, r = θ ∨ r = ω * θ ∨ r = ω ^ 2 * θ → ∃! σ : K →+* ℂ, σ t = r) ∧
      ∏ σ : K →+* ℂ, σ (1 + t) = (1 + θ) * (1 + ω * θ) * (1 + ω ^ 2 * θ) ∧
      (1 + θ) * (1 + ω * θ) * (1 + ω ^ 2 * θ) = 1 + (θ : ℂ) ^ 3 ∧ 1 + (θ : ℂ) ^ 3 = 3) :=
  ⟨⟨basis_values.1, basis_values.2.1, basis_values.2.2, NumberFieldUnits.CubeRootTwo.t_cube⟩,
    fun a b c => ⟨(products a b c).1, (products a b c).2, matrix a b c, trace_norm a b c⟩,
    ⟨unit.1, unit.2.1, inverse.1, inverse.2.1, inverse.2.2.1, inverse.2.2.2, unit.2.2⟩,
    not_unit, images.1, images.2, product_images.1, product_images.2.1,
    product_images.2.2.1⟩

/-! ### An integer norm is not enough -/

/-- The basis `1, a, …, a^(n-1)` of `ℚ(a)`. -/
noncomputable def powers {a : ℂ} {n : ℕ} (ia : IsIntegral ℚ a) (h : (minpoly ℚ a).natDegree = n) :
    Basis (Fin n) ℚ ℚ⟮a⟯ :=
  (adjoin.powerBasis ia).basis.reindex (finCongr h)

theorem powers_apply {a : ℂ} {n : ℕ} (ia : IsIntegral ℚ a) (h : (minpoly ℚ a).natDegree = n)
    (i : Fin n) : powers ia h i = AdjoinSimple.gen ℚ a ^ (i : ℕ) := by
  simp [powers, adjoin.powerBasis_gen]
  rfl

theorem numberField {a : ℂ} (ia : IsIntegral ℚ a) : NumberField ℚ⟮a⟯ where
  to_finiteDimensional := adjoin.finiteDimensional ia

section Gaussian

theorem i_integral : IsIntegral ℚ Complex.I :=
  ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero, by simp⟩

theorem i_degree : (minpoly ℚ Complex.I).natDegree = 2 := by
  have deg : (X ^ 2 + C 1 : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C
  have monic : (X ^ 2 + C 1 : ℚ[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have irr : Irreducible (X ^ 2 + C 1 : ℚ[X]) := by
    rw [monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg]) (by rw [deg]; simp)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    have : x ^ 2 + 1 = 0 := by simpa using (mem_roots'.mp hx).2
    nlinarith [sq_nonneg x]
  rw [← minpoly.eq_of_irreducible_of_monic irr (by simp) monic, deg]

/-- The field `ℚ(i)`. -/
noncomputable abbrev Ki := ℚ⟮Complex.I⟯

instance : NumberField Ki := numberField i_integral

/-- The number `i` in `ℚ(i)`. -/
noncomputable abbrev i : Ki := AdjoinSimple.gen ℚ Complex.I

theorem i_sq : i ^ 2 = -1 := Subtype.ext (by simp)

/-- The basis `1, i`. -/
noncomputable def E : Basis (Fin 2) ℚ Ki := powers i_integral i_degree

theorem gaussian_matrix (x y : ℚ) : mat E ((x : Ki) + y * i) = !![x, -y; y, x] := by
  have e0 : E 0 = 1 := by simp [E, powers_apply]
  have e1 : E 1 = i := by simp [E, powers_apply]
  have coord (u v : ℚ) (k : Fin 2) : E.repr ((u : Ki) + v * i) k = ![u, v] k := by
    have : (u : Ki) + v * i = ∑ k, ![u, v] k • E k := by
      simp [Fin.sum_univ_two, e0, e1, Rat.smul_def]
    rw [this, Basis.repr_sum_self]
  apply Matrix.ext
  intro k j
  rw [mat, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  fin_cases j
  · change E.repr (_ * E 0) k = _
    rw [e0, mul_one, coord]; fin_cases k <;> rfl
  · change E.repr (_ * E 1) k = _
    have : ((x : Ki) + y * i) * i = ((-y : ℚ) : Ki) + x * i := by
      push_cast; linear_combination (y : Ki) * i_sq
    rw [e1, this, coord]; fin_cases k <;> rfl

theorem gaussian_norm (x y : ℚ) : (mat E ((x : Ki) + y * i)).det = x ^ 2 + y ^ 2 ∧
    (mat E ((x : Ki) + y * i)).trace = 2 * x := by
  rw [gaussian_matrix, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  constructor <;> ring

/-- The number `(3 + 4i)/5`: norm `1`, trace `6/5`, not an algebraic integer, and the quotient
of two numbers of norm `5`. -/
theorem gaussian : (mat E ((3 + 4 * i) / 5)).det = 1 ∧ (mat E ((3 + 4 * i) / 5)).trace = 6 / 5 ∧
    ¬ IsIntegral ℤ ((3 + 4 * i) / 5) ∧ (3 + 4 * i) / 5 = (2 + i) / (2 - i) ∧
    (mat E (2 + i)).det = 5 ∧ (mat E (2 - i)).det = 5 := by
  have e : (3 + 4 * i) / 5 = ((3 / 5 : ℚ) : Ki) + (4 / 5 : ℚ) * i := by push_cast; ring
  have e1 : 2 + i = ((2 : ℚ) : Ki) + (1 : ℚ) * i := by push_cast; ring
  have e2 : 2 - i = ((2 : ℚ) : Ki) + (-1 : ℚ) * i := by push_cast; ring
  have tr : (mat E ((3 + 4 * i) / 5)).trace = 6 / 5 := by
    rw [e, (gaussian_norm _ _).2]; norm_num
  have ne : 2 - i ≠ 0 := by
    intro h
    have : (2 - i) * (2 + i) = 5 := by linear_combination -i_sq
    rw [h, zero_mul] at this
    norm_num at this
  refine ⟨by rw [e, (gaussian_norm _ _).1]; norm_num, tr, fun h => ?_, ?_,
    by rw [e1, (gaussian_norm _ _).1]; norm_num, by rw [e2, (gaussian_norm _ _).1]; norm_num⟩
  · obtain ⟨z, hz⟩ := ((norm_integral E _).1.2.1 h).2
    rw [tr] at hz
    have : (6 : ℤ) = 5 * z := by
      have : (6 : ℚ) = 5 * z := by linarith
      exact_mod_cast this
    omega
  · rw [div_eq_div_iff (by norm_num) ne]
    linear_combination -4 * i_sq

end Gaussian

section Half

/-- The polynomial `X³ + X/2 + 1`. -/
noncomputable def p : ℚ[X] := X ^ 3 + C (1 / 2) * X + C 1

theorem p_degree : p.natDegree = 3 := by unfold p; compute_degree!

theorem p_monic : p.Monic := by unfold p; monicity!

/-- A rational root would be `±1`, `±2` or `±1/2`, and none of these is one. -/
theorem no_root (q : ℚ) : q ^ 3 + 1 / 2 * q + 1 ≠ 0 := by
  intro h
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : 2 * q.num ^ 3 + q.num * (q.den : ℤ) ^ 2 + 2 * (q.den : ℤ) ^ 3 = 0 := by
    have : (2 * q.num ^ 3 + q.num * (q.den : ℚ) ^ 2 + 2 * (q.den : ℚ) ^ 3 : ℚ) = 0 := by
      rw [← Rat.num_div_den q] at h
      field_simp at h
      linear_combination h
    exact_mod_cast this
  have cop : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have h1 : q.num ∣ 2 := by
    have : q.num ∣ 2 * (q.den : ℤ) ^ 3 :=
      ⟨-(2 * q.num ^ 2 + (q.den : ℤ) ^ 2), by linear_combination eq⟩
    exact (cop.pow_right (n := 3)).dvd_of_dvd_mul_right this
  have h2 : (q.den : ℤ) ∣ 2 := by
    have : (q.den : ℤ) ∣ 2 * q.num ^ 3 :=
      ⟨-(q.num * q.den + 2 * (q.den : ℤ) ^ 2), by linear_combination eq⟩
    exact (cop.symm.pow_right (n := 3)).dvd_of_dvd_mul_right this
  have b1 := Int.le_of_dvd two_pos h1
  have b2 := Int.le_of_dvd two_pos ((neg_dvd).mpr h1)
  have b3 := Int.le_of_dvd two_pos h2
  have b4 : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  generalize q.num = x at *
  generalize (q.den : ℤ) = y at *
  have : -2 ≤ x := by omega
  interval_cases x <;> interval_cases y <;> omega

theorem p_irreducible : Irreducible p := by
  rw [p_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [p_degree]; simp)
    (by rw [p_degree])]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => no_root x ?_
  simpa [p] using (mem_roots'.mp hx).2

/-- A root `α` of `X³ + X/2 + 1` has in `ℚ(α)` the trace `0` and the norm `-1`, and it is not
an algebraic integer. -/
theorem half (α : ℂ) (hα : aeval α p = 0) :
    finrank ℚ ℚ⟮α⟯ = 3 ∧ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ ℚ⟮α⟯),
      (mat b (AdjoinSimple.gen ℚ α)).trace = 0 ∧ (mat b (AdjoinSimple.gen ℚ α)).det = -1) ∧
    ¬ IsIntegral ℤ (AdjoinSimple.gen ℚ α) := by
  have min : minpoly ℚ α = p := (minpoly.eq_of_irreducible_of_monic p_irreducible hα p_monic).symm
  have ia : IsIntegral ℚ α := ⟨p, p_monic, hα⟩
  have := numberField ia
  have deg : finrank ℚ ℚ⟮α⟯ = 3 := by rw [adjoin.finrank ia, min, p_degree]
  have char {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ ℚ⟮α⟯) :
      (mat b (AdjoinSimple.gen ℚ α)).charpoly = p := by
    rw [((multiplication b).2.2 _).2, minpoly_gen, min, deg, p_degree, Nat.div_self three_pos,
      pow_one]
  refine ⟨deg, fun {ι} _ _ b => ?_, fun h => ?_⟩
  · have card : Fintype.card ι = 3 := (finrank_eq_card_basis b).symm.trans deg
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, char, card]
    constructor
    · simp [p, coeff_one]
    · simp [p]
      norm_num
  · obtain ⟨z, hz⟩ := ((norm_integral (finBasis ℚ ℚ⟮α⟯) _).1.1).mp h 1
    rw [char] at hz
    have : (1 / 2 : ℚ) = z := by rw [← hz]; simp [p, coeff_one]
    have : (1 : ℤ) = 2 * z := by
      have : (1 : ℚ) = 2 * z := by linarith
      exact_mod_cast this
    omega

end Half

/-- The claim `nt.whole.false-norm`. -/
def Claim : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Basis (Fin n) ℚ K) (α : K),
    (∃ z : ℤ, (mat b α).det = z) → IsIntegral ℤ α

/-- `nt.whole.false-norm.witness`. The number `(3 + 4i)/5` refutes the claim; in degree `2` norm
and trace together are enough; in degree `3` they are not, by a root of `X³ + X/2 + 1`; all
coefficients of the characteristic polynomial are enough. -/
theorem false_norm :
    ¬ Claim ∧
    ((mat E ((3 + 4 * i) / 5)).det = 1 ∧ (mat E ((3 + 4 * i) / 5)).trace = 6 / 5 ∧
      ¬ IsIntegral ℤ ((3 + 4 * i) / 5) ∧ (3 + 4 * i) / 5 = (2 + i) / (2 - i) ∧
      (mat E (2 + i)).det = 5 ∧ (mat E (2 - i)).det = 5) ∧
    (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Basis (Fin n) ℚ K) (α : K),
      (finrank ℚ K = 2 → (∃ z : ℤ, (mat b α).det = z) → (∃ z : ℤ, (mat b α).trace = z) →
        IsIntegral ℤ α) ∧
      ((∀ k, ∃ z : ℤ, (mat b α).charpoly.coeff k = z) → IsIntegral ℤ α)) ∧
    (Irreducible p ∧ (∃ α : ℂ, aeval α p = 0) ∧
      ∀ α : ℂ, aeval α p = 0 → finrank ℚ ℚ⟮α⟯ = 3 ∧
        (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ ℚ⟮α⟯),
          (mat b (AdjoinSimple.gen ℚ α)).trace = 0 ∧
          (mat b (AdjoinSimple.gen ℚ α)).det = -1) ∧
        ¬ IsIntegral ℤ (AdjoinSimple.gen ℚ α)) := by
  refine ⟨fun claim => gaussian.2.2.1 (claim Ki 2 E _ ⟨1, by rw [gaussian.1]; norm_num⟩),
    gaussian, fun K _ _ n b α => ⟨(norm_integral b α).1.2.2, (norm_integral b α).1.1.mpr⟩,
    p_irreducible, ?_, half⟩
  exact IsAlgClosed.exists_aeval_eq_zero ℂ p (by
    rw [degree_eq_natDegree p_monic.ne_zero, p_degree]; norm_num)

end Arche.Lessons.First.W8Whole.NormExamples
