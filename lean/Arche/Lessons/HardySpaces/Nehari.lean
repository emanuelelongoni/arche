import Arche.Lessons.HardySpaces.HTwo
import Arche.Lessons.HardySpaces.Roots
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real Polynomial

namespace Arche.Lessons.HardySpaces.Nehari
noncomputable section

open HTwo (co hasSum_co L toL fn_toL norm_toL sq_sum bdd co_unique)

variable {a : ℕ → ℂ} {C : ℝ}

/-- Condition (1). -/
def Form (a : ℕ → ℂ) (C : ℝ) : Prop := ∀ (N : ℕ) (x y : ℕ → ℂ),
  ‖∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), a (j + k) * x j * y k‖ ≤
    C * √(∑ j ∈ Finset.range (N + 1), ‖x j‖ ^ 2) * √(∑ k ∈ Finset.range (N + 1), ‖y k‖ ^ 2)

/-! ### Step 1 -/

/-- The square of the norm of a polynomial in `L²`. -/
lemma poly_sq (x : ℕ → ℂ) (s : Finset ℕ) :
    ∫ ζ : Circle, ‖∑ j ∈ s, x j * (ζ : ℂ) ^ j‖ ^ 2 ∂m = ∑ j ∈ s, ‖x j‖ ^ 2 := by
  classical
  let b : ℕ → ℂ := fun j => if j ∈ s then x j else 0
  let f : ℂ → ℂ := fun z => ∑ j ∈ s, x j * z ^ j
  have h : ∀ z ∈ ball (0 : ℂ) 2, HasSum (fun n => b n * z ^ n) (f z) := fun z _ => by
    have : HasSum (fun n => b n * z ^ n) (∑ n ∈ s, b n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by simp [b, hn]
    convert this using 1
    exact Finset.sum_congr rfl fun j hj => by simp [b, hj]
  have := Series.square_mean h zero_le_one one_lt_two (by simp only [f]; unfold dil; fun_prop)
  have e := this.unique (hasSum_sum_of_ne_finset_zero (s := s) fun n hn => by simp [b, hn])
  simp only [dil, f, ofReal_one, one_mul, one_pow, mul_one] at e
  rw [e]
  exact Finset.sum_congr rfl fun j hj => by simp [b, hj]

lemma cont_poly (x : ℕ → ℂ) (s : Finset ℕ) : Continuous fun ζ : Circle => ∑ j ∈ s, x j * (ζ : ℂ) ^ j := by
  fun_prop

lemma memLp {g : Circle → ℂ} (h : Continuous g) (p : ℝ≥0∞) : MemLp g p m :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma necessary (hC : 0 ≤ C) {φ : Circle → ℂ} (hφ : MemLp φ ∞ m) (le : eLpNorm φ ∞ m ≤ ENNReal.ofReal C)
    (co : ∀ n : ℕ, ∫ ζ : Circle, φ ζ * (ζ : ℂ) ^ n ∂m = a n) : Form a C := by
  intro N x y
  let s := Finset.range (N + 1)
  let X : Circle → ℂ := fun ζ => ∑ j ∈ s, x j * (ζ : ℂ) ^ j
  let Y : Circle → ℂ := fun ζ => ∑ k ∈ s, y k * (ζ : ℂ) ^ k
  have cX : Continuous X := cont_poly x s
  have cY : Continuous Y := cont_poly y s
  have int {g : Circle → ℂ} (hg : Continuous g) : Integrable (fun ζ => φ ζ * g ζ) m :=
    MemLp.integrable_mul (p := ∞) (q := 1) hφ (memLp hg 1)
  have e : ∑ j ∈ s, ∑ k ∈ s, a (j + k) * x j * y k = ∫ ζ, φ ζ * (X ζ * Y ζ) ∂m := by
    have e1 (ζ : Circle) : φ ζ * (X ζ * Y ζ) =
        ∑ j ∈ s, ∑ k ∈ s, φ ζ * (x j * y k * (ζ : ℂ) ^ (j + k)) := by
      simp only [X, Y]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => int (by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => int (by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← co, mul_assoc, mul_comm]
    refine (integral_const_mul (x j * y k) _).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    ring
  have bd : ∀ᵐ ζ ∂m, ‖φ ζ‖ ≤ C := by
    rw [eLpNorm_exponent_top hφ.aestronglyMeasurable] at le
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := m)] with ζ h
    have := h.trans le
    rw [← ofReal_norm] at this
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp this
  change ‖∑ j ∈ s, ∑ k ∈ s, a (j + k) * x j * y k‖ ≤ _
  rw [e]
  have hol := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m) Real.HolderConjugate.two_two
    (f := fun ζ => ‖X ζ‖) (g := fun ζ => ‖Y ζ‖) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _) ((memLp cX _).norm) ((memLp cY _).norm)
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hol
  rw [poly_sq, poly_sq] at hol
  calc ‖∫ ζ, φ ζ * (X ζ * Y ζ) ∂m‖ ≤ ∫ ζ, C * (‖X ζ‖ * ‖Y ζ‖) ∂m := by
        refine norm_integral_le_of_norm_le (cont_int (by fun_prop)) ?_
        filter_upwards [bd] with ζ h
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hol hC

/-! ### Step 2 -/

/-- A function in `H¹` is a product of two functions in `H²`. -/
lemma split {f : ℂ → ℂ} (hf : MemH 1 f) (nz : ∃ z ∈ D, f z ≠ 0) :
    ∃ g h : ℂ → ℂ, MemH 2 g ∧ MemH 2 h ∧ (∀ z ∈ D, f z = g z * h z) ∧
      hnorm 2 g ≤ hnorm 2 h ∧ hnorm 2 h ^ 2 = hnorm 1 f := by
  have e1 : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
  obtain ⟨B, l, dB, dl, B1, eq, H2, N⟩ := Roots.root one_pos (e1.symm ▸ hf) nz
  set h : ℂ → ℂ := fun z => exp ((1 : ℝ) / 2 * l z)
  have le : hnorm 2 (fun z => B z * h z) ≤ hnorm 2 h := by
    refine iSup₂_mono fun r hr => ?_
    refine eLpNorm_mono (cont_dil (dB.mul H2.1).continuousOn hr).aestronglyMeasurable fun ζ => ?_
    simp only [dil, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (B1 _ (rcirc hr ζ))
  refine ⟨fun z => B z * h z, h, ⟨dB.mul H2.1, le.trans_lt H2.2⟩, H2, fun z hz => ?_, le, ?_⟩
  · rw [eq z hz, mul_assoc, ← exp_add]
    congr 2
    push_cast; ring
  · rw [e1, ENNReal.rpow_one] at N
    rw [← N]; norm_cast

lemma entry (h : Form a C) (n : ℕ) : ‖a n‖ ≤ C := by
  have := h n (fun j => if j = 0 then 1 else 0) (fun k => if k = n then 1 else 0)
  simpa [Finset.sum_ite_eq', apply_ite norm, ite_pow] using this

/-- An absolutely convergent double series, summed along the diagonals and along the squares. -/
lemma double {u : ℕ × ℕ → ℂ} (su : Summable u) :
    HasSum (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p) (∑' p, u p) ∧
    Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), u (j, k)) atTop
      (𝓝 (∑' p, u p)) := by
  constructor
  · have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr su.hasSum
    refine (h1.sigma fun n => hasSum_fintype _).congr_fun fun n => ?_
    rw [← Finset.sum_coe_sort]
    rfl
  · simp_rw [← Finset.sum_product']
    refine su.hasSum.comp (tendsto_atTop_finset_of_monotone (fun i j h => ?_) fun p => ⟨p.1 + p.2, ?_⟩)
    · exact Finset.product_subset_product (Finset.range_mono (by omega)) (Finset.range_mono (by omega))
    · simp only [Finset.mem_product, Finset.mem_range]; omega

/-- The coefficients of a product. -/
lemma co_mul {f g h : ℂ → ℂ} (df : DifferentiableOn ℂ f D) (dg : DifferentiableOn ℂ g D)
    (dh : DifferentiableOn ℂ h D) (e : ∀ z ∈ D, f z = g z * h z) :
    co f = fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, co g p.1 * co h p.2 := by
  refine co_unique df fun z hz => ?_
  have s1 := (hasSum_co dg hz)
  have s2 := (hasSum_co dh hz)
  have s3 := summable_norm_sum_mul_antidiagonal_of_summable_norm s1.summable.norm s2.summable.norm
  have e3 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s1.summable.norm s2.summable.norm
  rw [s1.tsum_eq, s2.tsum_eq, ← e z hz] at e3
  rw [e3]
  refine s3.of_norm.hasSum.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

/-- The norms of the truncated vectors. -/
lemma part (v : L) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (N : ℕ) :
    √(∑ j ∈ Finset.range (N + 1), ‖v j * (r : ℂ) ^ j‖ ^ 2) ≤ ‖v‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    ((sq_sum v).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq (sq_sum v).tsum_eq)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)) 2

/-- The estimate for `r < 1`. -/
lemma radial (hC : 0 ≤ C) (F : Form a C) {f g h : ℂ → ℂ} (hg : MemH 2 g) (hh : MemH 2 h)
    (df : DifferentiableOn ℂ f D) (e : ∀ z ∈ D, f z = g z * h z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖∑' n, a n * r ^ n * co f n‖ ≤ C * ‖toL g hg‖ * ‖toL h hh‖ := by
  have rD : (r : ℂ) ∈ D := mem_D.mpr (by rw [norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)
  let X : ℕ → ℂ := fun j => co g j * (r : ℂ) ^ j
  let Y : ℕ → ℂ := fun k => co h k * (r : ℂ) ^ k
  have sg : Summable fun j => ‖X j‖ := (hasSum_co hg.1 rD).summable.norm
  have sh : Summable fun k => ‖Y k‖ := (hasSum_co hh.1 rD).summable.norm
  let u : ℕ × ℕ → ℂ := fun p => a (p.1 + p.2) * X p.1 * Y p.2
  have su : Summable u := by
    refine Summable.of_norm_bounded ((sg.mul_of_nonneg sh (fun _ => norm_nonneg _)
      fun _ => norm_nonneg _).mul_left C) fun p => ?_
    simp only [u]
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (entry F _) (by positivity)
  obtain ⟨h1,h2⟩ := double su
  have diag (n : ℕ) : a n * r ^ n * co f n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p := by
    rw [co_mul df hg.1 hh.1 e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    simp only [u, X, Y]
    ring
  simp_rw [diag]
  rw [h1.tsum_eq]
  refine le_of_tendsto h2.norm (Eventually.of_forall fun N => ?_)
  exact (F N X Y).trans (mul_le_mul (mul_le_mul_of_nonneg_left (part (toL g hg) hr N) hC)
    (part (toL h hh) hr N) (Real.sqrt_nonneg _) (mul_nonneg hC (norm_nonneg _)))

/-- The functional `Λ`. -/
def Λ (a : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ := Polynomial.lsum fun n => a n • LinearMap.id

lemma Λ_eq (P : ℂ[X]) : Λ a P = ∑ n ∈ P.support, a n * P.coeff n := by
  simp [Λ, Polynomial.lsum_apply, Polynomial.sum_def]

lemma co_poly (P : ℂ[X]) : co (fun z => P.eval z) = P.coeff := by
  refine co_unique (by fun_prop) fun z _ => ?_
  rw [Polynomial.eval_eq_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by simp [Polynomial.notMem_support_iff.mp hn]

/-- For a polynomial the norm of `H¹` is at most the norm of `L¹` on the circle. -/
lemma hnorm_poly (P : ℂ[X]) : hnorm 1 (fun z => P.eval z) = eLpNorm (fun ζ : Circle => P.eval (ζ : ℂ)) 1 m := by
  have h := Means.limit (p := 1) one_pos (f := fun z => P.eval z) (by fun_prop)
  rw [ENNReal.ofReal_one] at h
  refine tendsto_nhds_unique h ?_
  have j (g : Circle → ℂ) (hg : Continuous g) : eLpNorm g 1 m = ENNReal.ofReal (∫ ζ, ‖g ζ‖ ∂m) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (cont_int hg)]
  have c : Continuous fun r : ℝ => ∫ ζ : Circle, ‖P.eval ((r : ℂ) * ζ)‖ ∂m := by
    have := continuous_parametric_integral_of_continuous (μ := m)
      (f := fun (r : ℝ) (ζ : Circle) => ‖P.eval ((r : ℂ) * ζ)‖)
      (by unfold Function.uncurry; fun_prop) (isCompact_univ (X := Circle))
    simpa using this
  have t := (ENNReal.continuous_ofReal.comp c).tendsto 1
  simp only [Function.comp_def, ofReal_one, one_mul] at t
  rw [j _ (by fun_prop)]
  refine (t.mono_left nhdsWithin_le_nhds).congr fun r => ?_
  rw [j]
  · rfl
  · unfold dil; fun_prop

/-- Step 2. -/
lemma bounded (hC : 0 ≤ C) (F : Form a C) (P : ℂ[X]) :
    ‖Λ a P‖ ≤ C * ∫ ζ : Circle, ‖P.eval (ζ : ℂ)‖ ∂m := by
  by_cases P0 : P = 0
  · simp [P0]
  let f : ℂ → ℂ := fun z => P.eval z
  have df : DifferentiableOn ℂ f D := by simp only [f]; fun_prop
  have e1 : hnorm 1 f = ENNReal.ofReal (∫ ζ : Circle, ‖P.eval (ζ : ℂ)‖ ∂m) := by
    rw [hnorm_poly, eLpNorm_one_eq_lintegral_eNorm (Continuous.aestronglyMeasurable (by fun_prop)),
      ofReal_integral_norm_eq_lintegral_eNorm (cont_int (by fun_prop))]
  have nz : ∃ z ∈ D, f z ≠ 0 := by
    by_contra h
    push Not at h
    refine P0 (Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono (s := D) (fun z hz => h z hz) ?_))
    exact infinite_of_mem_nhds 0 (openD.mem_nhds (mem_D.mpr (by simp)))
  obtain ⟨g,h,hg,hh,e,le,eq⟩ := split ⟨df, by rw [e1]; exact ENNReal.ofReal_lt_top⟩ nz
  have n1 : ‖toL g hg‖ ≤ ‖toL h hh‖ := by
    have : ‖toL g hg‖ₑ ≤ ‖toL h hh‖ₑ := by rwa [norm_toL, norm_toL]
    exact eNorm_le_iff_norm_le.mp this
  have n2 : ‖toL h hh‖ ^ 2 = ∫ ζ : Circle, ‖P.eval (ζ : ℂ)‖ ∂m := by
    have := eq
    rw [← norm_toL hh, e1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)).mp this
  have bd : ∀ r ∈ Ioo (0 : ℝ) 1, ‖∑ n ∈ P.support, a n * r ^ n * P.coeff n‖ ≤
      C * ∫ ζ : Circle, ‖P.eval (ζ : ℂ)‖ ∂m := by
    intro r hr
    have := radial hC F hg hh df e hr
    rw [co_poly, tsum_eq_sum (s := P.support) fun n hn => by
      simp [Polynomial.notMem_support_iff.mp hn]] at this
    refine this.trans ?_
    rw [← n2, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n1 (norm_nonneg _)) hC
  have c : Continuous fun r : ℝ => ‖∑ n ∈ P.support, a n * (r : ℂ) ^ n * P.coeff n‖ := by fun_prop
  have t := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  simp only [ofReal_one, one_pow, mul_one, ← Λ_eq] at t
  exact le_of_tendsto t (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using bd r hr)

/-! ### Step 3 -/

/-- The extension of `Λ` to `L¹`. -/
lemma extension (hC : 0 ≤ C) (F : Form a C) : ∃ Φ : Lp ℂ 1 m →L[ℂ] ℂ, ‖Φ‖ ≤ C ∧
    ∀ (P : ℂ[X]) (h : MemLp (fun ζ : Circle => P.eval (ζ : ℂ)) 1 m), Φ h.toLp = Λ a P := by
  have mem (P : ℂ[X]) : MemLp (fun ζ : Circle => P.eval (ζ : ℂ)) 1 m := memLp (by fun_prop) 1
  let e : ℂ[X] →ₗ[ℂ] Lp ℂ 1 m :=
    { toFun := fun P => (mem P).toLp
      map_add' := fun P Q => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (ae_of_all _ fun ζ => by simp)
      map_smul' := fun c P => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun ζ => by simp) }
  have ne (P) : ‖e P‖ = ∫ ζ : Circle, ‖P.eval (ζ : ℂ)‖ ∂m := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(mem P).coeFn_toLp] with ζ h
    rw [← h]; rfl
  obtain ⟨s,hs⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  have hs' (x : LinearMap.range e) : e (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  let l : LinearMap.range e →L[ℂ] ℂ := LinearMap.mkContinuous (Λ a ∘ₗ s) C fun x => by
    refine (bounded hC F (s x)).trans_eq ?_
    rw [← ne, hs']; rfl
  obtain ⟨Φ,h1,h2⟩ := exists_extension_norm_eq _ l
  refine ⟨Φ, h2.trans_le (LinearMap.mkContinuous_norm_le _ hC _), fun P _ => ?_⟩
  have h3 := h1 ⟨e P, P, rfl⟩
  change Φ (e P) = Λ a (s ⟨e P, _⟩) at h3
  refine h3.trans (sub_eq_zero.mp ?_)
  rw [← map_sub, ← norm_eq_zero]
  refine le_antisymm ((bounded hC F _).trans_eq ?_) (norm_nonneg _)
  rw [← ne, map_sub, hs', sub_self, norm_zero, mul_zero]

/-- The function that represents a functional on `L¹`. -/
lemma represent (Φ : Lp ℂ 1 m →L[ℂ] ℂ) : ∃ φ : Circle → ℂ, StronglyMeasurable φ ∧
    MemLp φ 2 m ∧ ∀ (f : Circle → ℂ) (h : MemLp f 2 m),
      Φ (h.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp = ∫ ζ, φ ζ * f ζ ∂m := by
  have le : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let ι : Lp ℂ 2 m →ₗ[ℂ] Lp ℂ 1 m :=
    { toFun := fun f => ((Lp.memLp f).mono_exponent le).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
  let l : Lp ℂ 2 m →L[ℂ] ℂ := LinearMap.mkContinuous (Φ.toLinearMap ∘ₗ ι) ‖Φ‖ fun f => by
    refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    change ‖((Lp.memLp f).mono_exponent le).toLp‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le le)
  let ψ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 m)).symm l
  have ψm : MemLp (fun ζ => conj (ψ ζ)) 2 m := (Lp.memLp ψ).star
  refine ⟨ψm.aestronglyMeasurable.mk _, ψm.aestronglyMeasurable.stronglyMeasurable_mk,
    (memLp_congr_ae ψm.aestronglyMeasurable.ae_eq_mk).mp ψm, fun f h => ?_⟩
  have h1 : inner ℂ ψ h.toLp = l h.toLp := InnerProductSpace.toDual_symm_apply
  have h2 : l h.toLp = Φ (h.mono_exponent le).toLp :=
    congrArg Φ (MemLp.toLp_congr ((Lp.memLp h.toLp).mono_exponent le) (h.mono_exponent le) h.coeFn_toLp)
  rw [← h2, ← h1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, ψm.aestronglyMeasurable.ae_eq_mk] with ζ h3 h4
  rw [h3, ← h4, RCLike.inner_apply']

/-- The bound `|φ| ≤ C`. -/
lemma small {φ : Circle → ℂ} (hφ : StronglyMeasurable φ) (φ2 : MemLp φ 2 m) (hC : 0 ≤ C)
    (h : ∀ f : Circle → ℂ, MemLp f 2 m → ‖∫ ζ, φ ζ * f ζ ∂m‖ ≤ C * ∫ ζ, ‖f ζ‖ ∂m) :
    ∀ᵐ ζ ∂m, ‖φ ζ‖ ≤ C := by
  have key : ∀ ε > 0, ∀ᵐ ζ ∂m, ‖φ ζ‖ < C + ε := by
    intro ε hε
    let S := {ζ | C + ε ≤ ‖φ ζ‖}
    have mS : MeasurableSet S := measurableSet_le measurable_const hφ.norm.measurable
    let f : Circle → ℂ := S.indicator fun ζ => conj (φ ζ) / ‖φ ζ‖
    have nf (ζ) : ‖f ζ‖ = S.indicator (fun _ => (1 : ℝ)) ζ := by
      by_cases hζ : ζ ∈ S
      · have : ‖φ ζ‖ ≠ 0 := by
          have : C + ε ≤ ‖φ ζ‖ := hζ
          linarith
        simp [f, hζ, this]
      · simp [f, hζ]
    have mf : StronglyMeasurable f := by
      refine StronglyMeasurable.indicator ?_ mS
      exact (((continuous_conj.measurable.comp hφ.measurable).div
        (measurable_ofReal.comp hφ.norm.measurable))).stronglyMeasurable
    have f2 : MemLp f 2 m := MemLp.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun ζ => by
      rw [nf]; exact indicator_le_self' (fun _ _ => zero_le_one) ζ)
    have e1 (ζ) : φ ζ * f ζ = ((S.indicator (fun ζ => ‖φ ζ‖) ζ : ℝ) : ℂ) := by
      by_cases hζ : ζ ∈ S
      · have : ‖φ ζ‖ ≠ 0 := by
          have : C + ε ≤ ‖φ ζ‖ := hζ
          linarith
        have : (‖φ ζ‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr this
        simp only [f, hζ, indicator_of_mem]
        rw [← mul_div_assoc, mul_conj', div_eq_iff this, sq]
      · simp [f, hζ]
    have i1 : Integrable (S.indicator fun ζ => ‖φ ζ‖) m := (φ2.integrable (by norm_num)).norm.indicator mS
    have h1 := h f f2
    simp_rw [e1, nf] at h1
    rw [integral_complex_ofReal, norm_real, Real.norm_of_nonneg (integral_nonneg fun ζ =>
      indicator_nonneg (fun _ _ => norm_nonneg _) ζ), integral_indicator mS, integral_indicator mS,
      setIntegral_const, smul_eq_mul, mul_one] at h1
    have h2 : (C + ε) * m.real S ≤ ∫ ζ in S, ‖φ ζ‖ ∂m := by
      have := setIntegral_mono_on (μ := m) (s := S) (f := fun _ => C + ε) (g := fun ζ => ‖φ ζ‖)
        (integrableOn_const (measure_ne_top _ _)) ((integrable_indicator_iff mS).mp i1) mS fun ζ hζ => hζ
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have h3 : m.real S = 0 := by
      have := measureReal_nonneg (μ := m) (s := S)
      nlinarith
    have h4 : m S = 0 := (measureReal_eq_zero_iff).mp h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h4] with ζ hζ
    exact not_le.mp hζ
  have all : ∀ᵐ ζ ∂m, ∀ n : ℕ, ‖φ ζ‖ < C + 1 / ((n : ℝ) + 1) :=
    ae_all_iff.mpr fun n => key _ (by positivity)
  filter_upwards [all] with ζ hζ
  have t : Tendsto (fun n : ℕ => C + 1 / ((n : ℝ) + 1)) atTop (𝓝 (C + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at t
  exact ge_of_tendsto t (Eventually.of_forall fun n => (hζ n).le)

lemma sufficient (hC : 0 ≤ C) (F : Form a C) : ∃ φ : Circle → ℂ, MemLp φ ∞ m ∧
    eLpNorm φ ∞ m ≤ ENNReal.ofReal C ∧ ∀ n : ℕ, ∫ ζ : Circle, φ ζ * (ζ : ℂ) ^ n ∂m = a n := by
  obtain ⟨Φ,n,hΦ⟩ := extension hC F
  obtain ⟨φ,sm,φ2,rep⟩ := represent Φ
  have bd := small sm φ2 hC fun f hf => by
    rw [← rep f hf]
    refine (Φ.le_opNorm _).trans (mul_le_mul n (le_of_eq ?_) (norm_nonneg _) hC)
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp] with ζ h
    rw [h]
  refine ⟨φ, MemLp.of_bound sm.aestronglyMeasurable C bd, ?_, fun n => ?_⟩
  · refine (eLpNorm_le_of_ae_bound sm.aestronglyMeasurable bd).trans ?_
    simp
  · rw [← rep (fun ζ : Circle => (ζ : ℂ) ^ n) (memLp (by fun_prop) 2)]
    have := hΦ (Polynomial.X ^ n) (memLp (by fun_prop) 1)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at this
    rw [this, Λ_eq, Polynomial.support_X_pow]
    simp

/-- ana.hardy.nehari.proof -/
theorem nehari (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ (N : ℕ) (x y : ℕ → ℂ),
      ‖∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), a (j + k) * x j * y k‖ ≤
        C * √(∑ j ∈ Finset.range (N + 1), ‖x j‖ ^ 2) * √(∑ k ∈ Finset.range (N + 1), ‖y k‖ ^ 2)) ↔
    ∃ φ : Circle → ℂ, MemLp φ ∞ m ∧ eLpNorm φ ∞ m ≤ ENNReal.ofReal C ∧
      ∀ n : ℕ, ∫ ζ : Circle, φ ζ * (ζ : ℂ) ^ n ∂m = a n :=
  ⟨sufficient hC, fun ⟨_,h1,h2,h3⟩ => necessary hC h1 h2 h3⟩

end
end Arche.Lessons.HardySpaces.Nehari
