import Arche.Lessons.Sparse.RangeFinderRows
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! `ana.sparse.matrix-mean.proof`, Steps 3 to 5: the size of the right inverse of a matrix with
independent rows, the mean of an inverse square, and the mean of the size for Gaussian rows. -/

namespace Arche.Lessons.Sparse.RangeFinderInverse

open Matrix Module WithLp Filter Topology MeasureTheory ProbabilityTheory Set
open Arche.Lessons.Sparse.RangeFinder Arche.Lessons.Sparse.RangeFinderMeasurable
open Arche.Lessons.Sparse.RangeFinderRows
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Step 3 -/

variable {k l : ℕ}

/-- The span `H_i` of the other rows. -/
def others (G : Matrix (Fin k) (Fin l) ℝ) (i : Fin k) : Submodule ℝ (EuclideanSpace ℝ (Fin l)) :=
  Submodule.span ℝ (rowV G '' {j | j ≠ i})

/-- The part `d_i` of the row `g_i` perpendicular to `H_i`. -/
def perp (G : Matrix (Fin k) (Fin l) ℝ) (i : Fin k) : EuclideanSpace ℝ (Fin l) :=
  rowV G i - (others G i).starProjection (rowV G i)

lemma norm_sub_proj (H : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (x : EuclideanSpace ℝ (Fin l)) :
    ‖x - H.starProjection x‖ = Metric.infDist x H := by
  rw [Submodule.starProjection_minimal, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]
  rfl

/-- The length of `d_i` is the distance of `g_i` from `H_i`. -/
lemma norm_perp (G : Matrix (Fin k) (Fin l) ℝ) (i : Fin k) :
    ‖perp G i‖ = Metric.infDist (rowV G i) (others G i) := norm_sub_proj _ _

/-- The matrix with the columns `d_i / D_i²`. -/
def rightInv (G : Matrix (Fin k) (Fin l) ℝ) : Matrix (Fin l) (Fin k) ℝ :=
  Matrix.of fun b i => perp G i b / ‖perp G i‖ ^ 2

lemma perp_pos (G : Matrix (Fin k) (Fin l) ℝ) (h : LinearIndependent ℝ (rowV G)) (i : Fin k) :
    0 < ‖perp G i‖ := by
  rw [norm_pos_iff, perp, sub_ne_zero]
  intro e
  have h1 : rowV G i ∈ others G i := Submodule.starProjection_eq_self_iff.mp e.symm
  exact h.notMem_span_image (s := {j | j ≠ i}) (by simp) h1

/-- Step 3. -/
theorem right_inverse (G : Matrix (Fin k) (Fin l) ℝ) (h : LinearIndependent ℝ (rowV G)) :
    G * rightInv G = 1 ∧
      frobSq (rightInv G) = ∑ i, 1 / Metric.infDist (rowV G i) (others G i) ^ 2 ∧
      ∀ i, 0 < Metric.infDist (rowV G i) (others G i) := by
  have ort (i : Fin k) : perp G i ∈ (others G i)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have off (i j : Fin k) (hj : j ≠ i) : ⟪rowV G j, perp G i⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (ort i) _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have diag (i : Fin k) : ⟪rowV G i, perp G i⟫_ℝ = ‖perp G i‖ ^ 2 := by
    have h1 : rowV G i = perp G i + (others G i).starProjection (rowV G i) := by simp [perp]
    conv_lhs => rw [h1, inner_add_left]
    rw [(Submodule.mem_orthogonal _ _).mp (ort i) _ (Submodule.starProjection_apply_mem _ _),
      add_zero, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_, fun i => by rw [← norm_perp]; exact perp_pos G h i⟩
  · ext j i
    have h1 : (G * rightInv G) j i = ⟪rowV G j, perp G i⟫_ℝ / ‖perp G i‖ ^ 2 := by
      simp only [Matrix.mul_apply, rightInv, Matrix.of_apply, PiLp.inner_apply, rowV,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by simp; ring
    rw [h1]
    by_cases e : j = i
    · subst e
      rw [diag, Matrix.one_apply_eq, div_self (pow_ne_zero 2 (perp_pos G h j).ne')]
    · rw [off i j e, Matrix.one_apply_ne e, zero_div]
  · rw [frobSq_col]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : colV (rightInv G) i = (‖perp G i‖ ^ 2)⁻¹ • perp G i := by
      ext b
      simp [colV, rightInv, div_eq_inv_mul]
    rw [this, norm_smul, ← norm_perp, Real.norm_of_nonneg (by positivity)]
    have := (perp_pos G h i).ne'
    field_simp

/-! ### Step 4 -/

/-- The exponential mean of the square of one variable, as in `prob.concentration.chi-square`. -/
lemma exp_mean {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x ^ 2) ∂gaussianReal 0 1 = (1 + 2 * t) ^ (-(1 / 2) : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (-t * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + 2 * t) / 2) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  congr 1
  field_simp

lemma integrable_exp {ι : Type*} [Fintype ι] (S : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ι → ℝ => Real.exp (-t * ∑ i ∈ S, x i ^ 2)) (gauss ι) := by
  have m : Measurable fun x : ι → ℝ => Real.exp (-t * ∑ i ∈ S, x i ^ 2) := by fun_prop
  refine Integrable.of_bound m.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ ∑ i ∈ S, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- The exponential mean of `Q`: the variables are independent. -/
lemma exp_mean_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * ∑ i ∈ S, x i ^ 2) ∂gauss ι = (1 + 2 * t) ^ (-(S.card / 2) : ℝ) := by
  have h (x : ι → ℝ) : Real.exp (-t * ∑ i ∈ S, x i ^ 2) =
      ∏ i, if i ∈ S then Real.exp (-t * x i ^ 2) else 1 := by
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun i (y : ℝ) => if i ∈ S then Real.exp (-t * y ^ 2) else 1)]
  have h2 (i : ι) : ∫ y, (if i ∈ S then Real.exp (-t * y ^ 2) else 1) ∂gaussianReal 0 1 =
      if i ∈ S then (1 + 2 * t) ^ (-(1 / 2) : ℝ) else 1 := by
    split_ifs
    · exact exp_mean ht
    · simp
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Real.rpow_mul_natCast
    (by positivity)]
  congr 1
  ring

lemma lintegral_exp {Q : ℝ} (hQ : 0 < Q) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t * Q)) = ENNReal.ofReal (1 / Q) := by
  have e (t : ℝ) : Real.exp (-t * Q) = Real.exp (-Q * t) := by congr 1; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith)]
  simp

lemma lintegral_power {d : ℝ} (hd : 2 < d) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal ((1 + 2 * t) ^ (-(d / 2))) = ENNReal.ofReal (1 / (d - 2)) := by
  let g : ℝ → ℝ := fun t => -(1 / (d - 2)) * (1 + 2 * t) ^ (1 - d / 2)
  have hd' : d - 2 ≠ 0 := by linarith
  have der : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((1 + 2 * t) ^ (-(d / 2))) t := by
    intro t ht
    have pos : (0 : ℝ) < 1 + 2 * t := by have : (0 : ℝ) ≤ t := ht; linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    have h2 := (h1.rpow_const (p := 1 - d / 2) (Or.inl pos.ne')).const_mul (-(1 / (d - 2)))
    convert h2 using 1
    rw [show 1 - d / 2 - 1 = -(d / 2) by ring]
    field_simp
    ring
  have lim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + 2 * t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop two_pos)
    have h2 := (tendsto_rpow_neg_atTop (y := d / 2 - 1) (by linarith)).comp h1
    have h3 := h2.const_mul (-(1 / (d - 2)))
    rw [mul_zero] at h3
    refine h3.congr fun t => ?_
    simp only [g, Function.comp]
    congr 2
    ring
  have nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + 2 * t) ^ (-(d / 2)) := by
    intro t ht
    have : (0 : ℝ) < t := ht
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' der nn lim)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall nn)),
    integral_Ioi_of_hasDerivAt_of_nonneg' der nn lim]
  simp [g]

/-- Step 4: the mean of `1 / Q` is `1 / (d - 2)`, where `Q` is the sum of the squares of `d ≥ 3`
of the independent variables. -/
theorem inverse_square {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (hS : 3 ≤ S.card) :
    ∫⁻ x, ENNReal.ofReal (1 / ∑ i ∈ S, x i ^ 2) ∂gauss ι =
      ENNReal.ofReal (1 / ((S.card : ℝ) - 2)) := by
  have h1 : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact ae_iff.mpr (by simp)
  obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have h2 : ∀ᵐ x ∂gauss ι, 0 < ∑ i ∈ S, x i ^ 2 := by
    filter_upwards [(measurePreserving_eval (fun _ => gaussianReal 0 1)
      i).quasiMeasurePreserving.ae h1] with x hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, by positivity⟩
  calc ∫⁻ x, ENNReal.ofReal (1 / ∑ i ∈ S, x i ^ 2) ∂gauss ι
      = ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t * ∑ i ∈ S, x i ^ 2))) ∂gauss ι :=
        lintegral_congr_ae (h2.mono fun x hx => (lintegral_exp hx).symm)
    _ = ∫⁻ t in Ioi 0, (∫⁻ x, ENNReal.ofReal (Real.exp (-t * ∑ i ∈ S, x i ^ 2)) ∂gauss ι) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        unfold Function.uncurry
        fun_prop
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal ((1 + 2 * t) ^ (-((S.card : ℝ) / 2))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 ≤ t := le_of_lt ht
        rw [← exp_mean_sum S ht', ofReal_integral_eq_lintegral_ofReal (integrable_exp S ht')
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    _ = _ := lintegral_power (by exact_mod_cast hS)

/-! ### Step 5 -/

/-- One Gaussian row and a fixed subspace `H` of dimension `r`. -/
lemma mean_distance {r : ℕ} (H : Submodule ℝ (EuclideanSpace ℝ (Fin l)))
    (hr : finrank ℝ H = r) (hl : r + 3 ≤ l) :
    ∫⁻ x, ENNReal.ofReal (1 / ‖toLp 2 x - H.starProjection (toLp 2 x)‖ ^ 2) ∂gauss (Fin l) =
      ENNReal.ofReal (1 / ((l : ℝ) - r - 2)) := by
  obtain ⟨b, h1, h2⟩ := adapted H hr
  let S : Finset (Fin l) := Finset.univ.filter fun i => r ≤ i.val
  have card : S.card = l - r := by
    have : S = Finset.Ici ⟨r, by omega⟩ := by ext i; simp [S, Fin.le_def]
    rw [this, Fin.card_Ici]
  have h (x : Fin l → ℝ) : ‖toLp 2 x - H.starProjection (toLp 2 x)‖ ^ 2 =
      ∑ i ∈ S, ⟪b i, toLp 2 x⟫_ℝ ^ 2 := by
    rw [← b.sum_sq_inner_right, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [inner_sub_right, real_inner_comm (H.starProjection _),
        (Submodule.mem_orthogonal _ _).mp (h2 i hi) _ (Submodule.starProjection_apply_mem _ _),
        sub_zero]
    · rw [(Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _
        (h1 i (not_le.mp hi))]
      simp
  simp only [h]
  have m : Measurable fun y : Fin l → ℝ => ENNReal.ofReal (1 / ∑ i ∈ S, y i ^ 2) := by fun_prop
  have := (coords_law b).lintegral_comp m
  rw [this, inverse_square S (by omega), card, Nat.cast_sub (by omega)]

lemma others_succ (G : Fin (k + 1) → Fin l → ℝ) (i : Fin (k + 1)) :
    others (Matrix.of G) i = colSpan (Matrix.of fun b j => G (i.succAbove j) b) := by
  rw [others, colSpan]
  congr 1
  have : {j | j ≠ i} = Set.range i.succAbove := by
    rw [Fin.range_succAbove]; rfl
  rw [this, ← Set.range_comp]
  rfl

/-- The square of the distance is a measurable function of the rows. -/
lemma measurable_dist :
    Measurable fun p : (Fin k → Fin l → ℝ) × (Fin l → ℝ) =>
      ‖toLp 2 p.2 - (colSpan (Matrix.of fun b j => p.1 j b)).starProjection (toLp 2 p.2)‖ ^ 2 := by
  have e (p : (Fin k → Fin l → ℝ) × (Fin l → ℝ)) :
      ‖toLp 2 p.2 - (colSpan (Matrix.of fun b j => p.1 j b)).starProjection (toLp 2 p.2)‖ ^ 2 =
      ∑ b, (p.2 b - ∑ c, rangeProj (Matrix.of fun b j => p.1 j b) b c * p.2 c) ^ 2 := by
    rw [← rangeProj_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.mulVec, dotProduct]
  simp only [e]
  have m (b c : Fin l) : Measurable fun p : (Fin k → Fin l → ℝ) × (Fin l → ℝ) =>
      rangeProj (Matrix.of fun b j => p.1 j b) b c :=
    (measurable_rangeProj b c).comp (g := fun Y : Fin l → Fin k → ℝ => rangeProj (Matrix.of Y) b c)
      (f := fun p : (Fin k → Fin l → ℝ) × (Fin l → ℝ) => fun b j => p.1 j b) (by fun_prop)
  fun_prop

/-- Step 5: the mean of the size of the right inverse of `k` Gaussian rows of length `k + q`. -/
theorem mean_size {q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    ∫⁻ g, ENNReal.ofReal (frobSq (rightInv (Matrix.of g)))
      ∂Measure.pi (fun _ : Fin k => gauss (Fin (k + q))) = ENNReal.ofReal (k / ((q : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let F : (Fin k → Fin (k + 1 + q) → ℝ) × (Fin (k + 1 + q) → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 / ‖toLp 2 p.2 -
      (colSpan (Matrix.of fun b j => p.1 j b)).starProjection (toLp 2 p.2)‖ ^ 2)
  have mF : Measurable F := (measurable_dist.const_div 1).ennreal_ofReal
  have e (g : Fin (k + 1) → Fin (k + 1 + q) → ℝ) (i : Fin (k + 1)) :
      ENNReal.ofReal (1 / Metric.infDist (rowV (Matrix.of g) i) (others (Matrix.of g) i) ^ 2) =
        F (fun j => g (i.succAbove j), g i) := by
    rw [others_succ, ← norm_sub_proj]
    rfl
  have one (i : Fin (k + 1)) : ∫⁻ g, F (fun j => g (i.succAbove j), g i)
      ∂Measure.pi (fun _ : Fin (k + 1) => gauss (Fin (k + 1 + q))) =
        ENNReal.ofReal (1 / ((q : ℝ) - 1)) := by
    rw [(split_row (gauss (Fin (k + 1 + q))) i).lintegral_comp mF,
      lintegral_prod _ mF.aemeasurable]
    have : ∀ᵐ h ∂Measure.pi (fun _ : Fin k => gauss (Fin (k + 1 + q))),
        ∫⁻ x, F (h, x) ∂gauss (Fin (k + 1 + q)) = ENNReal.ofReal (1 / ((q : ℝ) - 1)) := by
      filter_upwards [rows_independent (k := k) (l := k + 1 + q) (by omega)] with h hh
      have dim : finrank ℝ (colSpan (Matrix.of fun b j => h j b)) = k := by
        have := finrank_span_eq_card hh
        rwa [Fintype.card_fin] at this
      rw [mean_distance _ dim (by omega)]
      congr 2
      push_cast
      ring
    rw [lintegral_congr_ae this]
    simp
  calc _ = ∫⁻ g, ∑ i, F (fun j => g (i.succAbove j), g i)
        ∂Measure.pi (fun _ : Fin (k + 1) => gauss (Fin (k + 1 + q))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rows_independent (k := k + 1) (l := k + 1 + q) (by omega)] with g hg
        rw [(right_inverse (Matrix.of g) hg).2.1, ENNReal.ofReal_sum_of_nonneg
          fun _ _ => by positivity]
        exact Finset.sum_congr rfl fun i _ => e g i
    _ = ∑ i : Fin (k + 1), ENNReal.ofReal (1 / ((q : ℝ) - 1)) := by
        have m (i : Fin (k + 1)) : Measurable fun g : Fin (k + 1) → Fin (k + 1 + q) → ℝ =>
            F (fun j => g (i.succAbove j), g i) := mF.comp
          (split_row (gauss (Fin (k + 1 + q))) i).measurable
        rw [lintegral_finsetSum _ fun i _ => m i]
        exact Finset.sum_congr rfl fun i _ => one i
    _ = _ := by
        have hq' : (0 : ℝ) < (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq
          linarith
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        congr 1
        simp
        field_simp

end

end Arche.Lessons.Sparse.RangeFinderInverse
