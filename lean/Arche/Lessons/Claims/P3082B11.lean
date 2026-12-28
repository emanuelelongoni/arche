import Mathlib

/-!
Certificates for claims of the inquiry "Quick here, strong there" (batch P3082B11).
-/

namespace Arche.Lessons.Claims.P3082B11

open Complex Matrix
open scoped Real ComplexConjugate InnerProductSpace

/-! ### The arm -/

/-- Claim `arm-equally-quick`. -/
theorem armEquallyQuick (a f h : EuclideanSpace ℝ (Fin 2)) (ha : ‖a‖ = √2) (hf : ‖f‖ = 1)
    (hh : h = a + f) :
    ((∃ r : ℝ, ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → ‖p • h + q • f‖ = r) ↔ ⟪h, f⟫_ℝ = 0) ∧
    (⟪h, f⟫_ℝ = 0 ↔ InnerProductGeometry.angle (-a) f = π / 4) := by
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have haa : ‖a‖ ^ 2 = 2 := by rw [ha, Real.sq_sqrt (by norm_num)]
  have hhf : ⟪h, f⟫_ℝ = ⟪a, f⟫_ℝ + 1 := by rw [hh, inner_add_left, hff]
  have hhn : ‖h‖ ^ 2 = 3 + 2 * ⟪a, f⟫_ℝ := by
    rw [hh, norm_add_sq_real, haa, hf]; ring
  have key : ∀ p q : ℝ, ‖p • h + q • f‖ ^ 2
      = p ^ 2 * ‖h‖ ^ 2 + 2 * (p * q) * ⟪h, f⟫_ℝ + q ^ 2 := by
    intro p q
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hf,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, hr⟩
    have h10 := key 1 0
    have h01 := key 0 1
    rw [hr 1 0 (by norm_num)] at h10
    rw [hr 0 1 (by norm_num)] at h01
    have h2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hp := key (√2 / 2) (√2 / 2)
    have hm := key (√2 / 2) (-(√2 / 2))
    rw [hr _ _ (by rw [h2]; norm_num)] at hp
    rw [hr _ _ (by rw [neg_sq, h2]; norm_num)] at hm
    have e1 : √2 / 2 * (√2 / 2) = (1 / 2 : ℝ) := by rw [← sq, h2]
    rw [mul_neg, e1] at hm
    rw [e1] at hp
    linarith
  · intro h0
    have hn : ‖h‖ ^ 2 = 1 := by rw [hhn]; rw [hhf] at h0; linarith
    refine ⟨1, fun p q hpq => ?_⟩
    have : ‖p • h + q • f‖ ^ 2 = 1 := by rw [key, h0, hn]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · have h2 : (0:ℝ) < √2 := by positivity
    have hcos : Real.cos (π / 4) = 1 / √2 := by
      rw [Real.cos_pi_div_four, div_eq_div_iff two_ne_zero h2.ne', one_mul,
        Real.mul_self_sqrt (by norm_num)]
    have hang : Real.cos (InnerProductGeometry.angle (-a) f) = -⟪a, f⟫_ℝ / √2 := by
      rw [InnerProductGeometry.cos_angle, inner_neg_left, norm_neg, ha, hf, mul_one]
    have hiff : InnerProductGeometry.angle (-a) f = π / 4 ↔
        Real.cos (InnerProductGeometry.angle (-a) f) = Real.cos (π / 4) := by
      constructor
      · intro e; rw [e]
      · intro e
        exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
          InnerProductGeometry.angle_le_pi _ _⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ e
    rw [hiff, hang, hcos, div_left_inj₀ h2.ne', hhf]
    constructor <;> intro e <;> linarith

/-! ### Two wheels -/

/-- Claim `two-wheels`. -/
theorem twoWheels (A : ℂ →ₗ[ℝ] ℂ) :
    ∃! pq : ℂ × ℂ, ∀ z : ℂ, A z = pq.1 * z + pq.2 * conj z := by
  have hA : ∀ z : ℂ, A z = z.re * A 1 + z.im * A I := by
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      rw [real_smul, real_smul, mul_one, re_add_im]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  refine ⟨((A 1 - I * A I) / 2, (A 1 + I * A I) / 2), fun z => ?_, ?_⟩
  · have hc : conj z = z.re - z.im * I := by
      apply Complex.ext <;> simp
    rw [hA z]
    dsimp only
    rw [hc]
    conv_rhs => rw [← re_add_im z]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linear_combination ((z.im : ℂ) * A I) * I_sq
  · rintro ⟨p, q⟩ h
    have h1 := h 1
    have h2 := h I
    simp only [map_one, mul_one, conj_I, mul_neg] at h1 h2
    refine Prod.ext ?_ ?_
    · show p = (A 1 - I * A I) / 2
      linear_combination (-1/2 : ℂ) * h1 + (I/2) * h2 + ((p - q) / 2) * I_sq
    · show q = (A 1 + I * A I) / 2
      linear_combination (-1/2 : ℂ) * h1 - (I/2) * h2 - ((p - q) / 2) * I_sq

theorem norm_one_eq_range : {z : ℂ | ‖z‖ = 1} = Set.range fun t : ℝ => exp (t * I) := by
  ext z
  simp [Complex.norm_eq_one_iff]

/-- Claim `half-axes-from-the-wheels`. -/
theorem halfAxesFromTheWheels (p q : ℂ) :
    ∃ γ : ℝ, (fun z : ℂ => p * z + q * conj z) '' {z : ℂ | ‖z‖ = 1}
      = (fun w : ℂ => exp (γ * I) * w) ''
          Set.range (fun s : ℝ => (⟨(‖p‖ + ‖q‖) * Real.cos s, (‖p‖ - ‖q‖) * Real.sin s⟩ : ℂ)) := by
  refine ⟨(p.arg + q.arg) / 2, ?_⟩
  have key : ∀ s : ℝ,
      p * exp (((q.arg - p.arg) / 2 + s : ℝ) * I)
        + q * conj (exp (((q.arg - p.arg) / 2 + s : ℝ) * I))
      = exp (((p.arg + q.arg) / 2 : ℝ) * I)
          * ⟨(‖p‖ + ‖q‖) * Real.cos s, (‖p‖ - ‖q‖) * Real.sin s⟩ := by
    intro s
    have hw : (⟨(‖p‖ + ‖q‖) * Real.cos s, (‖p‖ - ‖q‖) * Real.sin s⟩ : ℂ)
        = ‖p‖ * exp (s * I) + ‖q‖ * exp ((-s : ℝ) * I) := by
      apply Complex.ext
      · simp only [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]; ring
      · simp only [add_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]; ring
    have hc : conj (exp (((q.arg - p.arg) / 2 + s : ℝ) * I))
        = exp ((-((q.arg - p.arg) / 2 + s) : ℝ) * I) := by
      rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, mul_neg, neg_mul]
    have e1 : exp (p.arg * I) * exp (((q.arg - p.arg) / 2 + s : ℝ) * I)
        = exp (((p.arg + q.arg) / 2 : ℝ) * I) * exp (s * I) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    have e2 : exp (q.arg * I) * exp ((-((q.arg - p.arg) / 2 + s) : ℝ) * I)
        = exp (((p.arg + q.arg) / 2 : ℝ) * I) * exp ((-s : ℝ) * I) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [hw, hc]
    conv_lhs => arg 1; arg 1; rw [← norm_mul_exp_arg_mul_I p]
    conv_lhs => arg 2; arg 1; rw [← norm_mul_exp_arg_mul_I q]
    linear_combination (‖p‖ : ℂ) * e1 + (‖q‖ : ℂ) * e2
  rw [norm_one_eq_range, ← Set.range_comp, ← Set.range_comp]
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t - (q.arg - p.arg) / 2, ?_⟩
    have := (key (t - (q.arg - p.arg) / 2)).symm
    rw [add_sub_cancel] at this
    exact this
  · rintro ⟨s, rfl⟩
    exact ⟨(q.arg - p.arg) / 2 + s, key s⟩

/-- Claim `rolling-coin`. -/
theorem rollingCoin (q : ℂ) (hq : ‖q‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ dist (-(2 * u)) (2 * u) = 4 ∧ midpoint ℝ (-(2 * u)) (2 * u) = 0 ∧
      Set.range (fun t : ℝ => exp (t * I) + q * exp (-(t * I)))
        = segment ℝ (-(2 * u)) (2 * u) := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff q).1 hq
  set u := exp ((θ / 2 : ℝ) * I) with hu
  have hun : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have key : ∀ t : ℝ, exp (t * I) + q * exp (-(t * I)) = (2 * Real.cos (t - θ / 2)) • u := by
    intro t
    have e1 : exp (t * I) = u * exp (((t - θ / 2 : ℝ) : ℂ) * I) := by
      rw [hu, ← exp_add]; congr 1; push_cast; ring
    have e2 : q * exp (-(t * I)) = u * exp (-((t - θ / 2 : ℝ) : ℂ) * I) := by
      rw [hu, ← hθ, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [e1, e2, ← mul_add, ← two_cos, real_smul, ofReal_mul, ofReal_cos, mul_comm]
    norm_num
  have seg : ∀ a : ℝ, (1 - a) • (-(2 * u)) + a • (2 * u) = (4 * a - 2) • u := by
    intro a
    simp only [real_smul]; push_cast; ring
  refine ⟨u, hun, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, show -(2 * u) - 2 * u = (-4) * u by ring, norm_mul, hun]; norm_num
  · rw [midpoint_eq_smul_add, neg_add_cancel, smul_zero]
  · rw [segment_eq_image]
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      have h1 := Real.neg_one_le_cos (t - θ / 2)
      have h2 := Real.cos_le_one (t - θ / 2)
      refine ⟨(Real.cos (t - θ / 2) + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only
      rw [seg, key]; congr 1; ring
    · rintro ⟨a, ⟨h0, h1⟩, rfl⟩
      refine ⟨Real.arccos (2 * a - 1) + θ / 2, ?_⟩
      dsimp only
      rw [seg, key, add_sub_cancel_right, Real.cos_arccos (by linarith) (by linarith)]
      congr 1; ring

/-! ### Singular values of a matrix with two columns -/

/-- The linear map of a matrix, between Euclidean spaces. -/
noncomputable abbrev lin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin A

theorem two_columns {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) :
    (lin A).singularValues 0 ^ 2 + (lin A).singularValues 1 ^ 2 = (Aᵀ * A).trace ∧
      (lin A).singularValues 0 ^ 2 * (lin A).singularValues 1 ^ 2 = (Aᵀ * A).det := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hcomp : LinearMap.adjoint (lin A) ∘ₗ lin A = lin (Aᵀ * A) := by
    rw [lin, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.toLpLin_mul 2 2 2 Aᵀ A).symm
  have hsym := (lin A).isSymmetric_adjoint_comp_self
  have h0 := (lin A).sq_singularValues_fin hn 0
  have h1 := (lin A).sq_singularValues_fin hn 1
  have htr := hsym.trace_eq_sum_eigenvalues hn
  have hdet := hsym.det_eq_prod_eigenvalues hn
  rw [Fin.sum_univ_two] at htr
  rw [Fin.prod_univ_two] at hdet
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  simp only [RCLike.ofReal_real_eq_id, id] at htr hdet
  rw [h0, h1, ← htr, ← hdet, hcomp, lin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq, LinearMap.det_toLin]
  exact ⟨rfl, rfl⟩

/-- Claim `half-axes-from-the-entries`. -/
theorem halfAxesFromTheEntries (a b c d s₁ s₂ : ℝ)
    (h1 : s₁ = (lin !![a, b; c, d]).singularValues 0)
    (h2 : s₂ = (lin !![a, b; c, d]).singularValues 1) :
    (s₁ + s₂) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * |a * d - b * c| ∧
      (s₁ - s₂) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * |a * d - b * c| := by
  obtain ⟨hs, hp⟩ := two_columns !![a, b; c, d]
  rw [← h1, ← h2] at hs hp
  have htr : (!![a, b; c, d]ᵀ * !![a, b; c, d]).trace = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdet : (!![a, b; c, d]ᵀ * !![a, b; c, d]).det = (a * d - b * c) ^ 2 := by
    rw [det_mul, det_transpose, det_fin_two_of, sq]
  rw [htr] at hs
  rw [hdet] at hp
  have n1 : 0 ≤ s₁ := h1 ▸ LinearMap.singularValues_nonneg _ _
  have n2 : 0 ≤ s₂ := h2 ▸ LinearMap.singularValues_nonneg _ _
  have hm : s₁ * s₂ = |a * d - b * c| := by
    rw [← abs_of_nonneg (mul_nonneg n1 n2), ← sq_eq_sq_iff_abs_eq_abs, mul_pow, hp]
  constructor
  · linear_combination hs + 2 * hm
  · linear_combination hs - 2 * hm

/-! ### Towers -/

/-- Claim `two-towers`. -/
theorem twoTowers (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (θ : ℝ)
    (hθ : InnerProductGeometry.angle e₁ e₂ = θ) :
    (lin !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]).singularValues 0 = √(1 + |Real.cos θ|) ∧
      (lin !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]).singularValues 1 = √(1 - |Real.cos θ|) := by
  have n1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq e₁
    rw [h1, Fin.sum_univ_two, one_pow] at this
    exact this.symm
  have n2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq e₂
    rw [h2, Fin.sum_univ_two, one_pow] at this
    exact this.symm
  have hc : Real.cos θ = e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 := by
    rw [← hθ, InnerProductGeometry.cos_angle, h1, h2, mul_one, div_one, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [mul_comm]
  obtain ⟨hs, hp⟩ := two_columns !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]
  set s := (lin !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]).singularValues 0 with hs0
  set t := (lin !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]).singularValues 1 with ht0
  have htr : (!![e₁ 0, e₁ 1; e₂ 0, e₂ 1]ᵀ * !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]).trace = 2 := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination n1 + n2
  have hdet : (!![e₁ 0, e₁ 1; e₂ 0, e₂ 1]ᵀ * !![e₁ 0, e₁ 1; e₂ 0, e₂ 1]).det
      = 1 - Real.cos θ ^ 2 := by
    rw [det_mul, det_transpose, det_fin_two_of, hc]
    linear_combination (e₂ 0 ^ 2 + e₂ 1 ^ 2) * n1 + n2
  rw [htr] at hs
  rw [hdet] at hp
  have ns : 0 ≤ s := LinearMap.singularValues_nonneg _ _
  have nt : 0 ≤ t := LinearMap.singularValues_nonneg _ _
  have hts : t ≤ s := LinearMap.singularValues_antitone _ (Nat.zero_le 1)
  have hsq : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ nt hts 2
  have hge : 0 ≤ s ^ 2 - 1 := by linarith
  have habs : s ^ 2 - 1 = |Real.cos θ| := by
    rw [← abs_of_nonneg hge, ← sq_eq_sq_iff_abs_eq_abs]
    linear_combination s ^ 2 * hs - hp
  constructor
  · rw [show 1 + |Real.cos θ| = s ^ 2 by linarith, Real.sqrt_sq ns]
  · rw [show 1 - |Real.cos θ| = t ^ 2 by linarith, Real.sqrt_sq nt]

/-- Claim `many-towers`. -/
theorem manyTowers (n : ℕ) (_hn : 2 ≤ n) (θ : Fin n → ℝ) (A : Matrix (Fin n) (Fin 2) ℝ)
    (hA : A = Matrix.of fun j => ![Real.cos (θ j), Real.sin (θ j)]) (s₂ : ℝ)
    (hs₂ : s₂ = (lin A).singularValues 1) :
    s₂ ^ 2 ≤ n / 2 ∧ (s₂ ^ 2 = n / 2 ↔ ∑ j, exp (2 * I * θ j) = 0) := by
  set z := ∑ j, exp (2 * I * θ j) with hz
  have he : ∀ j, exp (2 * I * θ j) = exp (((2 * θ j : ℝ) : ℂ) * I) := by
    intro j; congr 1; push_cast; ring
  have hre : z.re = ∑ j, Real.cos (2 * θ j) := by
    rw [hz, re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [he, exp_ofReal_mul_I_re]
  have him : z.im = ∑ j, Real.sin (2 * θ j) := by
    rw [hz, im_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [he, exp_ofReal_mul_I_im]
  have hcc : ∑ j, Real.cos (θ j) * Real.cos (θ j) = n / 2 + z.re / 2 := by
    have : ∀ j, Real.cos (θ j) * Real.cos (θ j) = 1 / 2 + Real.cos (2 * θ j) / 2 := by
      intro j; rw [← sq, Real.cos_sq]
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_div, hre]
    simp [div_eq_mul_inv]
  have hss : ∑ j, Real.sin (θ j) * Real.sin (θ j) = n / 2 - z.re / 2 := by
    have : ∀ j, Real.sin (θ j) * Real.sin (θ j) = 1 / 2 - Real.cos (2 * θ j) / 2 := by
      intro j; rw [← sq, Real.sin_sq, Real.cos_sq]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div, hre]
    simp [div_eq_mul_inv]
  have hcs : ∑ j, Real.cos (θ j) * Real.sin (θ j) = z.im / 2 := by
    have : ∀ j, Real.cos (θ j) * Real.sin (θ j) = Real.sin (2 * θ j) / 2 := by
      intro j; rw [Real.sin_two_mul]; ring
    simp only [this, ← Finset.sum_div, him]
  have hsc : ∑ j, Real.sin (θ j) * Real.cos (θ j) = z.im / 2 := by
    simp only [mul_comm (Real.sin _), hcs]
  have e00 : (Aᵀ * A) 0 0 = n / 2 + z.re / 2 := by
    rw [← hcc]; simp [Matrix.mul_apply, hA, Function.swap]
  have e11 : (Aᵀ * A) 1 1 = n / 2 - z.re / 2 := by
    rw [← hss]; simp [Matrix.mul_apply, hA, Function.swap]
  have e01 : (Aᵀ * A) 0 1 = z.im / 2 := by
    rw [← hcs]; simp [Matrix.mul_apply, hA, Function.swap]
  have e10 : (Aᵀ * A) 1 0 = z.im / 2 := by
    rw [← hsc]; simp [Matrix.mul_apply, hA, Function.swap]
  obtain ⟨hs, hp⟩ := two_columns A
  set s := (lin A).singularValues 0 with hs0
  rw [← hs₂] at hs hp
  rw [trace_fin_two, e00, e11] at hs
  rw [det_fin_two, e00, e11, e01, e10] at hp
  have n2 : 0 ≤ s₂ := hs₂ ▸ LinearMap.singularValues_nonneg _ _
  have hts : s₂ ≤ s := hs₂ ▸ LinearMap.singularValues_antitone _ (Nat.zero_le 1)
  have hsq : s₂ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ n2 hts 2
  have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have habs : (n : ℝ) - 2 * s₂ ^ 2 = ‖z‖ := by
    have hge : 0 ≤ (n : ℝ) - 2 * s₂ ^ 2 := by linarith
    rw [← abs_of_nonneg hge, ← abs_norm z, ← sq_eq_sq_iff_abs_eq_abs, hz2]
    have hs' : s ^ 2 = n - s₂ ^ 2 := by linarith
    rw [hs'] at hp
    linear_combination (-4 : ℝ) * hp
  refine ⟨by linarith [norm_nonneg z], ?_⟩
  rw [← norm_eq_zero]
  constructor <;> intro h <;> linarith

end Arche.Lessons.Claims.P3082B11
