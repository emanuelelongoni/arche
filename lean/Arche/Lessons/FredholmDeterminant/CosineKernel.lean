import Arche.Lessons.FredholmDeterminant.String
import Arche.Lessons.FredholmDeterminant.Determinant
import Arche.Lessons.FredholmDeterminant.Zero

/-!
The exercise x.ana.fredholm.cosine-kernel: the operator with the kernel `cos 2π(s-t)`.
The integral operators with a bounded kernel are those of `String.lean`.
-/

noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Arche.Lessons.FredholmDeterminant.CosineKernel
open FredholmOperators FredholmOperators.HilbertSchmidt FredholmOperators.Trace
  _root_.Arche.Lessons.FredholmDeterminant.String

/-- The kernel `cos 2π(s-t)`. -/
def kernel : Ker where
  k s t := ((Real.cos (2 * Real.pi * (s - t)) : ℝ) : ℂ)
  meas := by fun_prop
  bound s _ t _ := by rw [Complex.norm_real]; exact Real.abs_cos_le_one _

/-- The operator of the exercise. -/
def T : E →L[ℂ] E := kernel.op

theorem T_apply (f : E) : T f =ᵐ[unit] fun s =>
    ∫ t in Icc (0 : ℝ) 1, ((Real.cos (2 * Real.pi * (s - t)) : ℝ) : ℂ) * f t := kernel.apply f

/-! ### The two functions -/

lemma cos_memLp : MemLp (fun t : ℝ => ((√2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ)) 2 unit :=
  .of_bound (by fun_prop) √2 (Eventually.of_forall fun t => by
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _))

lemma sin_memLp : MemLp (fun t : ℝ => ((√2 * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) 2 unit :=
  .of_bound (by fun_prop) √2 (Eventually.of_forall fun t => by
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _))

/-- `u(t) = √2 cos 2πt`. -/
def u : E := cos_memLp.toLp
/-- `v(t) = √2 sin 2πt`. -/
def v : E := sin_memLp.toLp

lemma u_ae : u =ᵐ[unit] fun t : ℝ => ((√2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) :=
  cos_memLp.coeFn_toLp
lemma v_ae : v =ᵐ[unit] fun t : ℝ => ((√2 * Real.sin (2 * Real.pi * t) : ℝ) : ℂ) :=
  sin_memLp.coeFn_toLp

lemma inner_real {w : E} {h : ℝ → ℝ} (hw : w =ᵐ[unit] fun t => ((√2 * h t : ℝ) : ℂ)) (f : E) :
    ⟪w, f⟫_ℂ = (√2 : ℝ) * ∫ t, ((h t : ℝ) : ℂ) * f t ∂unit := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hw] with t ht
  rw [ht, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring

lemma inner_two {w x : E} {h k : ℝ → ℝ} (hw : w =ᵐ[unit] fun t => ((√2 * h t : ℝ) : ℂ))
    (hx : x =ᵐ[unit] fun t => ((√2 * k t : ℝ) : ℂ)) :
    ⟪w, x⟫_ℂ = ((∫ t in (0 : ℝ)..1, 2 * (h t * k t) : ℝ) : ℂ) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hw, hx] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  linear_combination (h t * k t) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

lemma s_deriv (x : ℝ) : HasDerivAt (fun x => Real.sin (2 * Real.pi * x))
    (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
  simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
lemma c_deriv (x : ℝ) : HasDerivAt (fun x => Real.cos (2 * Real.pi * x))
    (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := by
  simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos

/-- `cos²` has the mean `1/2`. -/
lemma inner_uu : ⟪u, u⟫_ℂ = 1 := by
  rw [inner_two u_ae u_ae, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x + Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) / (2 * Real.pi))
    (fun x _ => ((hasDerivAt_id x).add (((s_deriv x).mul (c_deriv x)).div_const _)).congr_deriv ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp
  · have := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    field_simp
    linear_combination -this

/-- `sin²` has the mean `1/2`. -/
lemma inner_vv : ⟪v, v⟫_ℂ = 1 := by
  rw [inner_two v_ae v_ae, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x - Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) / (2 * Real.pi))
    (fun x _ => ((hasDerivAt_id x).sub (((s_deriv x).mul (c_deriv x)).div_const _)).congr_deriv ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp
  · have := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    field_simp
    linear_combination -this

/-- `cos · sin` has the mean `0`. -/
lemma inner_uv : ⟪u, v⟫_ℂ = 0 := by
  rw [inner_two u_ae v_ae, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.sin (2 * Real.pi * x) ^ 2 / (2 * Real.pi))
    (fun x _ => (((s_deriv x).pow 2).div_const _).congr_deriv (by field_simp; norm_num; ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

lemma inner_vu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_uv, map_zero]

lemma orthonormal : Orthonormal ℂ ![u, v] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inner_uv, inner_vu, -inner_self_eq_norm_sq_to_K,
    inner_uu, inner_vv]

/-! ### Half of a projection -/

/-- `Tf = ½(⟨f,u⟩u + ⟨f,v⟩v)`, by the addition theorem. -/
theorem T_formula (f : E) : T f = (1 / 2 : ℂ) • (⟪u, f⟫_ℂ • u + ⟪v, f⟫_ℂ • v) := by
  refine Lp.ext ?_
  filter_upwards [T_apply f, Lp.coeFn_smul (1 / 2 : ℂ) (⟪u, f⟫_ℂ • u + ⟪v, f⟫_ℂ • v),
    Lp.coeFn_add (⟪u, f⟫_ℂ • u) (⟪v, f⟫_ℂ • v), Lp.coeFn_smul ⟪u, f⟫_ℂ u,
    Lp.coeFn_smul ⟪v, f⟫_ℂ v, u_ae, v_ae] with s h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7,
    inner_real u_ae, inner_real v_ae]
  have i (h : ℝ → ℝ) (hc : Continuous h) (hb : ∀ t, |h t| ≤ 1) :
      Integrable (fun t => ((h t : ℝ) : ℂ) * f t) unit :=
    (int f).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
      rw [Complex.norm_real]; exact hb t)
  have ic := (i (fun t => Real.cos (2 * Real.pi * t)) (by fun_prop)
    fun _ => Real.abs_cos_le_one _).const_mul ((Real.cos (2 * Real.pi * s) : ℝ) : ℂ)
  have is := (i (fun t => Real.sin (2 * Real.pi * t)) (by fun_prop)
    fun _ => Real.abs_sin_le_one _).const_mul ((Real.sin (2 * Real.pi * s) : ℝ) : ℂ)
  have e : ∫ t in Icc (0 : ℝ) 1, ((Real.cos (2 * Real.pi * (s - t)) : ℝ) : ℂ) * f t =
      ((Real.cos (2 * Real.pi * s) : ℝ) : ℂ) *
        ∫ t, ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * f t ∂unit +
      ((Real.sin (2 * Real.pi * s) : ℝ) : ℂ) *
        ∫ t, ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * f t ∂unit := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ic is]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [mul_sub, Real.cos_sub]; push_cast; ring
  have r : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]; norm_num
  rw [e]
  simp only [smul_eq_mul, Complex.ofReal_mul]
  generalize ∫ t, ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * f t ∂unit = A
  generalize ∫ t, ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * f t ∂unit = B
  linear_combination (-(1 / 2 : ℂ)) * (((Real.cos (2 * Real.pi * s) : ℝ) : ℂ) * A +
    ((Real.sin (2 * Real.pi * s) : ℝ) : ℂ) * B) * r

/-- The span of `u` and `v`. -/
def W : Submodule ℂ E := Submodule.span ℂ (Set.range ![u, v])

instance : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

lemma u_mem : u ∈ W := Submodule.subset_span ⟨0, rfl⟩
lemma v_mem : v ∈ W := Submodule.subset_span ⟨1, rfl⟩

lemma mem_W {f : E} : f ∈ W ↔ ∃ a b : ℂ, f = a • u + b • v := by
  rw [W, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
    Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩

lemma dim_W : Module.finrank ℂ W = 2 := by
  rw [W, finrank_span_eq_card orthonormal.linearIndependent, Fintype.card_fin]

lemma T_mem (f : E) : T f ∈ W := by
  rw [T_formula]
  exact W.smul_mem _ (W.add_mem (W.smul_mem _ u_mem) (W.smul_mem _ v_mem))

lemma T_on_W {f : E} (h : f ∈ W) : T f = (1 / 2 : ℂ) • f := by
  obtain ⟨a, b, rfl⟩ := mem_W.mp h
  rw [T_formula]
  simp only [inner_add_right, inner_smul_right, inner_uu, inner_uv, inner_vu, inner_vv]
  simp

/-- `T = ½P` with the perpendicular projection `P` to `W`. -/
theorem T_eq : T = (1 / 2 : ℂ) • W.starProjection := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hp := W.starProjection_apply_mem f
  have ho : f - W.starProjection f ∈ Wᗮ := W.sub_starProjection_mem_orthogonal f
  have z : T (f - W.starProjection f) = 0 := by
    rw [T_formula, (W.mem_orthogonal _).mp ho u u_mem, (W.mem_orthogonal _).mp ho v v_mem]
    simp
  rw [map_sub, sub_eq_zero] at z
  rw [z, T_on_W hp]; rfl

lemma T_sq : T * T = (1 / 2 : ℂ) • T :=
  ContinuousLinearMap.ext fun f => T_on_W (T_mem f)

/-! ### Part (a) -/

lemma zT_mem (z : ℂ) (f : E) : (z • T) f ∈ W := W.smul_mem z (T_mem f)

lemma zT_finite (z : ℂ) : FiniteRank (z • T) := .of_le W (zT_mem z)

/-- On `W` the operator `1 + zT` is the multiplication by `1 + z/2`. -/
theorem partA (z : ℂ) : det (z • T) = (1 + z / 2) ^ 2 := by
  rw [Determinant.det_finite (zT_finite z), Determinant.detFin_eq _ W (zT_mem z)]
  have : LinearMap.id + Determinant.onSpace (z • T) W (zT_mem z) =
      (1 + z / 2) • (LinearMap.id : W →ₗ[ℂ] W) := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    change (w : E) + z • T w = (1 + z / 2) • (w : E)
    rw [T_on_W w.2, add_smul, one_smul, smul_smul]
    ring_nf
  rw [this, LinearMap.det_smul, LinearMap.det_id, dim_W, mul_one]

/-! ### Parts (b) and (c) -/

lemma factor {z : ℂ} (hz : z ≠ -2) :
    (1 + z • T) * (1 - (2 * z / (2 + z)) • T) = 1 := by
  have h2 : 2 + z ≠ 0 := fun h => hz (by linear_combination h)
  have e : (1 + z • T) * (1 - (2 * z / (2 + z)) • T) =
      1 + (z - 2 * z / (2 + z) - z * (2 * z / (2 + z)) / 2) • T := by
    rw [mul_sub, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, T_sq, smul_smul]
    module
  have c : z - 2 * z / (2 + z) - z * (2 * z / (2 + z)) / 2 = 0 := by field_simp; ring
  rw [e, c]
  refine ContinuousLinearMap.ext fun f => ?_
  change f + (0 : ℂ) • T f = f
  rw [zero_smul, add_zero]

/-- For `z ≠ -2` the determinant is not `0`, so `1 + zT` is invertible, and the solution is
`g - 2z/(2+z) Tg`. -/
theorem solve {z : ℂ} (hz : z ≠ -2) (f g : E) :
    f + z • T f = g ↔ f = g - (2 * z / (2 + z)) • T g := by
  have hd : det (z • T) ≠ 0 := by
    rw [partA]
    exact pow_ne_zero 2 fun h => hz (by linear_combination 2 * h)
  have hu : IsUnit (1 + z • T) := (Zero.unit_iff (TraceClass.of_finiteRank (zT_finite z))).mpr hd
  have hi : (1 + z • T) (g - (2 * z / (2 + z)) • T g) = g :=
    DFunLike.congr_fun (factor hz) g
  constructor
  · intro h
    refine (bijective_of_isUnit hu).1 ?_
    rw [hi]; exact h
  · rintro rfl
    exact hi

lemma minus_two (f : E) : f + (-2 : ℂ) • T f = f - W.starProjection f := by
  rw [T_eq, _root_.smul_apply, smul_smul]
  module

/-- For `z = -2` the image is contained in the complement of `W`, and `(1-P)g = g` there. -/
lemma solvable (g : E) : (∃ f, f + (-2 : ℂ) • T f = g) ↔ g ∈ Wᗮ := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [minus_two]; exact W.sub_starProjection_mem_orthogonal f
  · intro h
    exact ⟨g, by rw [minus_two, (W.starProjection_apply_eq_zero_iff).mpr h, sub_zero]⟩

lemma not_surjective : ¬ ∀ g : E, ∃ f, f + (-2 : ℂ) • T f = g := fun h => by
  have := (W.mem_orthogonal _).mp ((solvable u).mp (h u)) u u_mem
  rw [inner_uu] at this
  exact one_ne_zero this

lemma perp_iff (g : E) : g ∈ Wᗮ ↔
    ∫ t in Icc (0 : ℝ) 1, g t * ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) = 0 ∧
    ∫ t in Icc (0 : ℝ) 1, g t * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) = 0 := by
  have r : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hu : ⟪u, g⟫_ℂ = 0 ↔
      ∫ t in Icc (0 : ℝ) 1, g t * ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) = 0 := by
    rw [inner_real u_ae, mul_eq_zero, or_iff_right r]; simp only [mul_comm]
  have hv : ⟪v, g⟫_ℂ = 0 ↔
      ∫ t in Icc (0 : ℝ) 1, g t * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) = 0 := by
    rw [inner_real v_ae, mul_eq_zero, or_iff_right r]; simp only [mul_comm]
  rw [← hu, ← hv, W.mem_orthogonal]
  refine ⟨fun h => ⟨h u u_mem, h v v_mem⟩, fun h w hw => ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_W.mp hw
  rw [inner_add_left, inner_smul_left, inner_smul_left, h.1, h.2, mul_zero, mul_zero, add_zero]

/-- The elements of `W` are the functions `a cos 2πt + b sin 2πt`. -/
lemma add_W (f g : E) : f - g ∈ W ↔ ∃ a b : ℂ, f =ᵐ[unit] fun t =>
    g t + a * ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) + b * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
  have r : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have ae (a b : ℂ) : (g + (a • u + b • v) : E) =ᵐ[unit] fun t =>
      g t + a * (√2 : ℝ) * ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        b * (√2 : ℝ) * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_add g (a • u + b • v), Lp.coeFn_add (a • u) (b • v),
      Lp.coeFn_smul a u, Lp.coeFn_smul b v, u_ae, v_ae] with t h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]
    push_cast; simp only [smul_eq_mul]; ring
  rw [mem_W]
  constructor
  · rintro ⟨a, b, h⟩
    rw [sub_eq_iff_eq_add'] at h
    exact ⟨_, _, h ▸ ae a b⟩
  · rintro ⟨a, b, h⟩
    refine ⟨a / (√2 : ℝ), b / (√2 : ℝ), sub_eq_iff_eq_add'.mpr (Lp.ext (h.trans ?_))⟩
    filter_upwards [ae (a / (√2 : ℝ)) (b / (√2 : ℝ))] with t ht
    rw [ht, div_mul_cancel₀ _ r, div_mul_cancel₀ _ r]

/-- x.ana.fredholm.cosine-kernel.solution, all parts. The first line says that `T` is the operator
of the exercise. -/
theorem solution :
    (∀ f : E, T f =ᵐ[unit] fun s =>
      ∫ t in Icc (0 : ℝ) 1, ((Real.cos (2 * Real.pi * (s - t)) : ℝ) : ℂ) * f t) ∧
    T = (1 / 2 : ℂ) • W.starProjection ∧
    (∀ z : ℂ, TraceClass (z • T) ∧ det (z • T) = (1 + z / 2) ^ 2) ∧
    (∀ z : ℂ, (∀ g : E, ∃ f, f + z • T f = g) ↔ z ≠ -2) ∧
    (∀ z : ℂ, z ≠ -2 → ∀ f g : E, f + z • T f = g ↔ f = g - (2 * z / (2 + z)) • T g) ∧
    (∀ g : E, (∃ f, f + (-2 : ℂ) • T f = g) ↔
      ∫ t in Icc (0 : ℝ) 1, g t * ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) = 0 ∧
      ∫ t in Icc (0 : ℝ) 1, g t * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) = 0) ∧
    (∀ g : E, (∃ f, f + (-2 : ℂ) • T f = g) → ∀ f : E, f + (-2 : ℂ) • T f = g ↔
      ∃ a b : ℂ, f =ᵐ[unit] fun t => g t + a * ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        b * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) := by
  refine ⟨T_apply, T_eq, fun z => ⟨.of_finiteRank (zT_finite z), partA z⟩, fun z => ⟨?_, ?_⟩,
    fun z hz => solve hz, fun g => (solvable g).trans (perp_iff g), fun g hg f => ?_⟩
  · rintro h rfl
    exact not_surjective h
  · exact fun hz g => ⟨_, (solve hz _ g).mpr rfl⟩
  · -- `g` is a solution, and the solutions of `(1-P)f = 0` are the elements of `W`
    have hg' : g + (-2 : ℂ) • T g = g := by
      rw [minus_two, (W.starProjection_apply_eq_zero_iff).mpr ((solvable g).mp hg), sub_zero]
    rw [← add_W]
    have e : f + (-2 : ℂ) • T f = g ↔ (f - g) + (-2 : ℂ) • T (f - g) = 0 := by
      rw [map_sub, smul_sub, ← sub_eq_zero]
      nth_rewrite 1 [← hg']
      rw [show f + (-2 : ℂ) • T f - (g + (-2 : ℂ) • T g) =
        f - g + ((-2 : ℂ) • T f - (-2 : ℂ) • T g) by abel]
    rw [e, minus_two, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

end Arche.Lessons.FredholmDeterminant.CosineKernel
