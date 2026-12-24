import Arche.Lessons.Wavelets.ZakFrames

/-! Step 1 of `ana.wavelets.balian-low-frames.proof` for one place `x`: a function on `[0,1]` with
the Fourier coefficients `c_k` that is bounded below, and the coefficients of `1/conj`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate ENNReal

namespace Arche.Lessons.Wavelets.DualSection

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.ZakIsometry

/-- The reciprocal of an integral that stays away from zero is an integral. -/
lemma inv_prim {u u' : ℝ → ℂ} (hu : Primitive u u') {m : ℝ} (hm : 0 < m) (h : ∀ x, m ≤ ‖u x‖) :
    Primitive (fun x => (u x)⁻¹) (fun x => -(u x ^ 2)⁻¹ * u' x) := by
  have ne (x : ℝ) : u x ≠ 0 := norm_pos_iff.mp (hm.trans_le (h x))
  have li : LocallyIntegrable (fun x => -(u x ^ 2)⁻¹ * u' x) :=
    hu.1.continuous_mul ((hu.continuous.pow 2).inv₀ fun x => pow_ne_zero 2 (ne x)).neg
  have lip : LipschitzOnWith (Real.toNNReal (m^2)⁻¹) (fun z : ℂ => z⁻¹) {z | m ≤ ‖z‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz v hv => ?_
    have hz : m ≤ ‖z‖ := hz
    have hv : m ≤ ‖v‖ := hv
    have z0 : z ≠ 0 := norm_pos_iff.mp (hm.trans_le hz)
    have v0 : v ≠ 0 := norm_pos_iff.mp (hm.trans_le hv)
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, inv_sub_inv z0 v0, norm_div,
      norm_mul, norm_sub_rev, div_eq_inv_mul]
    gcongr
    nlinarith
  refine ⟨li, fun a b l => ?_⟩
  have ac := (lip.comp_absolutelyContinuousOnInterval (fun x _ => h x) (hu.ac a b)).sub
    (ac_integral li a b)
  obtain ⟨C, hC⟩ := ac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hu.deriv, LocallyIntegrable.ae_hasDerivAt_integral li] with x h1 h3 _
    refine ((h1.inv (ne x)).sub (h3 a)).congr_deriv ?_
    rw [div_eq_mul_inv]; ring)
  have h1 := hC a left_mem_uIcc
  have h2 := hC b right_mem_uIcc
  simp only [Pi.sub_apply, Function.comp_apply, intervalIntegral.integral_same, sub_zero] at h1 h2
  change (u b)⁻¹ - (u a)⁻¹ = _
  rw [h1, ← h2]; ring

lemma mem_Ioc_J : ∀ᵐ x ∂J, x ∈ Ioc (0:ℝ) 1 := by rw [J_Ioc]; exact ae_restrict_mem measurableSet_Ioc

lemma J_int (f : ℝ → ℂ) : ∫ x, f x ∂J = ∫ x in (0:ℝ)..1, f x := by
  rw [J_Ioc, intervalIntegral.integral_of_le zero_le_one]

section
variable {c : ℤ → ℂ} (s2 : Summable fun k : ℤ => ‖(k:ℂ) * c k‖^2)
include s2

/-- The inequality of Cauchy and Schwarz: the coefficients are summable. -/
lemma summable_c : Summable fun k => ‖c k‖ := by
  have h := ((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two).add s2
  refine Summable.of_norm_bounded_eventually h ?_
  filter_upwards [(finite_singleton (0:ℤ)).compl_mem_cofinite] with k hk
  have p : 0 < ‖(k:ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hk)
  have e : (1:ℝ) / (k:ℝ)^2 = (‖(k:ℂ)‖⁻¹)^2 := by
    rw [Complex.norm_intCast, inv_pow, sq_abs, one_div]
  rw [norm_norm, e, norm_mul]
  have q : ‖c k‖ = ‖(k:ℂ)‖⁻¹ * (‖(k:ℂ)‖ * ‖c k‖) := by field_simp
  nlinarith [sq_nonneg (‖(k:ℂ)‖⁻¹ - ‖(k:ℂ)‖ * ‖c k‖), sq_nonneg (‖(k:ℂ)‖⁻¹), sq_nonneg (‖(k:ℂ)‖ * ‖c k‖)]

/-- The continuous function `G_x(ξ) = Σ c_k e^{-2πikξ}`. -/
def sm (c : ℤ → ℂ) (ξ : ℝ) : ℂ := ∑' k, c k * w (-k) ξ

lemma sm_cont : Continuous (sm c) :=
  continuous_tsum (fun k => continuous_const.mul (w_cont _)) (summable_c s2) fun k ξ => by
    rw [norm_mul, w_norm, mul_one]

lemma sm_hasSum (ξ : ℝ) : HasSum (fun k => c k * w (-k) ξ) (sm c ξ) :=
  (Summable.of_norm (by simpa only [norm_mul, w_norm, mul_one] using summable_c s2)).hasSum

lemma sm_mem : MemLp (sm c) 2 J := by
  refine MemLp.of_bound (sm_cont s2).aestronglyMeasurable (∑' k, ‖c k‖)
    (Eventually.of_forall fun ξ => ?_)
  refine tsum_of_norm_bounded (summable_c s2).hasSum fun k => ?_
  rw [norm_mul, w_norm, mul_one]

/-- Its Fourier coefficients are the `c_k`. -/
lemma sm_co (k : ℤ) : co (sm c) k = c k := by
  have e (j : ℤ) (ξ : ℝ) : c j * w (-j) ξ * w k ξ = c j * w (-j + k) ξ := by rw [w_add]; ring
  have h := hasSum_integral_of_summable_integral_norm (μ := J)
    (F := fun (j : ℤ) ξ => c j * w (-j) ξ * w k ξ) (fun j => by
      simp only [e]
      exact Integrable.const_mul ((memJ _).integrable (by norm_num)) _) (by
      simpa [norm_mul, w_norm] using summable_c s2)
  have q (j : ℤ) : (∫ ξ, c j * w (-j) ξ * w k ξ ∂J) = if j = k then c k else 0 := by
    simp only [e]
    rw [integral_const_mul, w_integral]
    by_cases hj : j = k
    · subst hj; simp
    · rw [ite_eq_right (by omega), ite_eq_right hj, mul_zero]
  simp only [q] at h
  rw [co, ← h.unique (hasSum_ite_eq k (c k))]
  congr 1; funext ξ
  exact ((sm_hasSum s2 ξ).mul_right _).tsum_eq.symm

/-- The function with the coefficients `-2πik c_k`: the derivative `D_x`. -/
lemma derivative_series : ∃ D : Lp ℂ 2 J,
    HasSum (fun k : ℤ => (-(2 * π * I) * (k * c k)) • basis k) D ∧
      ∀ k, co D k = -(2 * π * I) * (k * c k) := by
  have s : Summable fun k : ℤ => ‖-(2 * π * I) * (k * c k)‖^2 := by
    simp only [norm_mul (-(2 * π * I)), mul_pow]; exact s2.mul_left _
  let a : Frames.Coeff ℂ ℤ := ⟨_, Frames.mem_coeff s⟩
  refine ⟨basis.repr.symm a, basis.hasSum_repr_symm a, fun k => ?_⟩
  rw [← basis_inner (Lp.memLp _), Lp.toLp_coeFn, ← HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Integrate the series term by term over an interval. -/
lemma increment {D : Lp ℂ 2 J} (hD : HasSum (fun k : ℤ => (-(2 * π * I) * (k * c k)) • basis k) D)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : sm c y - sm c 0 = ∫ ξ in (0:ℝ)..y, D ξ := by
  have b2 : MemLp ((Ioc 0 y).indicator fun _ => (1:ℂ)) 2 J :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
  have i (u : ℝ → ℂ) : ∫ ξ, u ξ * conj ((Ioc 0 y).indicator (fun _ => (1:ℂ)) ξ) ∂J =
      ∫ ξ in (0:ℝ)..y, u ξ := by
    have e : (fun ξ => u ξ * conj ((Ioc 0 y).indicator (fun _ => (1:ℂ)) ξ)) = (Ioc 0 y).indicator u := by
      funext ξ; by_cases h : ξ ∈ Ioc 0 y <;> simp [h]
    rw [e, integral_indicator measurableSet_Ioc, J_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right hy.2), intervalIntegral.integral_of_le hy.1]
  have inn (u : Lp ℂ 2 J) : inner ℂ (b2.toLp _) u = ∫ ξ in (0:ℝ)..y, u ξ := by
    rw [← i, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [b2.coeFn_toLp] with ξ h
    rw [h, RCLike.inner_apply]
  have t := hD.mapL (innerSL ℂ (b2.toLp _))
  simp only [innerSL_apply_apply, inner_smul_right] at t
  rw [inn] at t
  refine ((sm_hasSum s2 y).sub (sm_hasSum s2 0)).unique (t.congr_fun fun k => ?_)
  have e : inner ℂ (b2.toLp _) (basis k) = ∫ ξ in (0:ℝ)..y, w (-k) ξ := by
    rw [← i, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [b2.coeFn_toLp, basis_ae k] with ξ h h'
    rw [h, h', RCLike.inner_apply]
  rw [e]
  by_cases hk : k = 0
  · subst hk; simp [w_zero]
  · have v := wave_integral 0 y ((-k : ℤ) : ℝ) (by exact_mod_cast neg_ne_zero.mpr hk)
    have v1 : (∫ ξ in (0:ℝ)..y, w (-k) ξ) * (2 * π * I * ((-k : ℤ) : ℝ)) = w (-k) y - w (-k) 0 := by
      rw [w, w]
      refine Eq.trans ?_ (v.trans ?_)
      · simp only [w, Complex.ofReal_intCast]
      · congr 2 <;> · push_cast; ring
    rw [← mul_sub, ← v1]; push_cast; ring

end

/-- The estimate for one place: if `|φ|² ≥ A` and `ψ = 1/conj φ`, then
`Σ k²|ψ_k|² ≤ A^{-2} Σ k²|φ_k|²` for the Fourier coefficients. -/
theorem estimate {φ ψ : ℝ → ℂ} (hφ : MemLp φ 2 J) {A : ℝ} (hA : 0 < A)
    (low : ∀ᵐ ξ ∂J, A ≤ ‖φ ξ‖^2) (inv : ψ =ᵐ[J] fun ξ => 1 / conj (φ ξ))
    (fin : ∑' k : ℤ, ‖(k:ℂ) * co φ k‖ₑ^2 ≠ ⊤) :
    ∑' k : ℤ, ‖(k:ℂ) * co ψ k‖ₑ^2 ≤ ENNReal.ofReal (A⁻¹^2) * ∑' k : ℤ, ‖(k:ℂ) * co φ k‖ₑ^2 := by
  have s2 : Summable fun k : ℤ => ‖(k:ℂ) * co φ k‖^2 := by
    refine (ENNReal.summable_toReal fin).congr fun k => ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  set γ := sm (co φ) with hγ
  have cγ : Continuous γ := sm_cont s2
  -- `φ` is equal to the continuous function `γ`
  have ae : γ =ᵐ[J] φ := by
    have e : (sm_mem s2).toLp _ = hφ.toLp φ := by
      apply basis.repr.injective
      apply lp.ext; funext k
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, basis_inner, basis_inner,
        sm_co s2]
    exact ((sm_mem s2).coeFn_toLp.symm.trans (by rw [e])).trans hφ.coeFn_toLp
  have per : γ 1 = γ 0 := by
    simp only [hγ, sm]
    refine tsum_congr fun k => ?_
    have := w_int (-k) 1 0
    rw [zero_add, Int.cast_one] at this
    rw [this]
  obtain ⟨D, hD, coD⟩ := derivative_series s2
  -- extend the derivative by zero
  let D' : ℝ → ℂ := (Ioc (0:ℝ) 1).indicator D
  have D2 : MemLp D' 2 volume := memJ_line (Lp.memLp D)
  have li : LocallyIntegrable D' := D2.locallyIntegrable (by norm_num)
  let u : ℝ → ℂ := fun y => γ 0 + ∫ ξ in (0:ℝ)..y, D' ξ
  have pu : Primitive u D' := ⟨li, fun x y _ => by
    simp only [u]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii li 0 x) (ii li x y)]; ring⟩
  have uin {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : u y = γ y := by
    have e : ∫ ξ in (0:ℝ)..y, D' ξ = ∫ ξ in (0:ℝ)..y, D ξ := by
      rw [intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun ξ hξ =>
        indicator_of_mem (show ξ ∈ Ioc (0:ℝ) 1 from ⟨hξ.1, hξ.2.trans hy.2⟩) _
    simp only [u]
    rw [e, ← increment s2 hD hy]; ring
  have u0 {x y : ℝ} (l : x ≤ y) (h : y ≤ 0 ∨ 1 ≤ x) : u y = u x := by
    have z : ∫ ξ in x..y, D' ξ = 0 := by
      rw [intervalIntegral.integral_of_le l, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc
        fun ξ hξ => indicator_of_notMem (fun q : ξ ∈ Ioc (0:ℝ) 1 => by
          rcases h with h | h <;> linarith [hξ.1, hξ.2, q.1, q.2]) _]
      simp
    rw [← sub_eq_zero, pu.2 x y l, z]
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the lower bound holds everywhere by continuity
  have lowγ : ∀ y ∈ Icc (0:ℝ) 1, √A ≤ ‖γ y‖ := by
    intro y hy
    have cl : IsClosed {y | √A ≤ ‖γ y‖} := isClosed_le continuous_const cγ.norm
    have sub : Icc (0:ℝ) 1 ⊆ {y | √A ≤ ‖γ y‖} := by
      by_contra hn
      obtain ⟨z, hz, hz'⟩ := not_subset.mp hn
      have c : z ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hz
      have ne := mem_closure_iff.mp c _ cl.isOpen_compl hz'
      have pos := (cl.isOpen_compl.inter isOpen_Ioo).measure_pos volume ne
      have aeγ : ∀ᵐ y ∂J, y ∉ {y | √A ≤ ‖γ y‖}ᶜ := by
        filter_upwards [ae, low] with y h1 h2 h3
        exact h3 (show √A ≤ ‖γ y‖ from Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by rw [h1]; exact h2⟩)
      have z0 := measure_eq_zero_iff_ae_notMem.mpr aeγ
      rw [J, Measure.restrict_apply cl.isOpen_compl.measurableSet] at z0
      exact pos.ne' (measure_mono_null (inter_subset_inter_right _ Ioo_subset_Icc_self) z0)
    exact sub hy
  have lowu (y : ℝ) : √A ≤ ‖u y‖ := by
    rcases le_total y 0 with h | h
    · rw [← u0 h (Or.inl le_rfl), uin i0]; exact lowγ 0 i0
    · rcases le_total y 1 with h' | h'
      · rw [uin ⟨h, h'⟩]; exact lowγ y ⟨h, h'⟩
      · rw [u0 h' (Or.inr le_rfl), uin i1]; exact lowγ 1 i1
  -- the reciprocal and its derivative
  have pR := inv_prim pu.star (Real.sqrt_pos.mpr hA) (fun x => by rw [RCLike.norm_conj]; exact lowu x)
  set R : ℝ → ℂ := fun x => (conj (u x))⁻¹
  set R' : ℝ → ℂ := fun x => -(conj (u x) ^ 2)⁻¹ * conj (D' x)
  have bR (x : ℝ) : ‖R' x‖ ≤ A⁻¹ * ‖D' x‖ := by
    simp only [R']
    rw [norm_mul, norm_neg, norm_inv, norm_pow, RCLike.norm_conj, RCLike.norm_conj]
    gcongr
    calc A = √A^2 := (Real.sq_sqrt hA.le).symm
      _ ≤ _ := by gcongr; exact lowu x
  have R2 : MemLp R' 2 J := (D2.restrict _).of_le_mul (pR.1.aestronglyMeasurable.restrict)
    (Eventually.of_forall bR)
  have ψR (k : ℤ) : co ψ k = co R k := by
    refine integral_congr_ae ?_
    filter_upwards [inv, ae, mem_Ioc_J] with ξ h1 h2 h3
    simp only [R]
    rw [h1, uin ⟨h3.1.le, h3.2⟩, h2, one_div]
  -- integration by parts
  have by_parts (k : ℤ) : co R' k = -(2 * π * I) * (k * co ψ k) := by
    have pw : Primitive (w k) (fun x => 2 * π * I * k * w k x) := by
      refine primitive_of_deriv (fun x => ?_) (continuous_const.mul (w_cont k))
      have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * π * I * k)).cexp
      exact h.congr_deriv (by simp [w, mul_comm])
    have h : R 1 * w k 1 - R 0 * w k 0 =
        ∫ x in (0:ℝ)..1, (R' x * w k x + R x * (2 * π * I * k * w k x)) :=
      (pR.mul pw).2 0 1 zero_le_one
    have e1 : R 1 = R 0 := by simp only [R]; rw [uin i1, uin i0, per]
    have e2 : w k 1 = w k 0 := by simpa using w_int k 1 0
    rw [e1, e2, sub_self, ← J_int, integral_add] at h
    · rw [ψR, co, co, ← integral_const_mul, ← integral_const_mul]
      rw [eq_comm, add_eq_zero_iff_eq_neg] at h
      rw [h, ← integral_neg]
      congr 1; funext x; ring
    · exact R2.integrable_mul (memJ k)
    · have cc : Continuous fun x => R x * (2 * π * I * k * w k x) :=
        pR.continuous.mul (continuous_const.mul (w_cont k))
      exact cc.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  -- the sums
  have p1 := (one_series R2).2.2
  have p2 := (one_series (Lp.memLp D)).2.2
  simp only [by_parts, coD, eNorm_mul (-(2 * π * I)), mul_pow, ENNReal.tsum_mul_left] at p1 p2
  have K0 : ‖-(2 * π * I)‖ₑ^2 ≠ 0 := by
    have : -(2 * π * I) ≠ 0 := neg_ne_zero.mpr (by simp [Real.pi_ne_zero])
    exact pow_ne_zero _ (eNorm_ne_zero.mpr this)
  have K1 : ‖-(2 * π * I)‖ₑ^2 ≠ ⊤ := ENNReal.pow_ne_top eNorm_ne_top
  rw [← ENNReal.mul_le_mul_iff_right K0 K1, p1, mul_left_comm, p2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [mem_Ioc_J] with ξ h
  have b := bR ξ
  simp only [D', indicator_of_mem h] at b
  rw [ENNReal.ofReal_pow (by positivity), ← mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal b

end
end Arche.Lessons.Wavelets.DualSection
