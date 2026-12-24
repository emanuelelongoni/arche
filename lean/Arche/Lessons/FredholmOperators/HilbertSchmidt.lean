import Arche.Lessons.FredholmOperators.Shared
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic

noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Arche.Lessons.FredholmOperators.HilbertSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

local postfix:max "⋆" => ContinuousLinearMap.adjoint

/-- The sum of the squares `∑ ‖T eᵢ‖²` in `[0,∞]`. -/
def sumSq (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ := ∑' i, ‖T (e i)‖ₑ ^ 2

omit [CompleteSpace H] in
/-- Parseval's identity in `[0,∞]`. -/
lemma parseval (e : HilbertBasis ι ℂ H) (x : H) : ∑' i, ‖⟪e i, x⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := e.hasSum_norm_inner_sq x
  have := ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖⟪e i, x⟫_ℂ‖) h.summable
  rw [h.tsum_eq] at this
  simpa [ENNReal.ofReal_pow] using this.symm

/-- Step 1: summing the squares of the matrix entries by rows and by columns. -/
theorem sumSq_adjoint (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) :
    sumSq e T = sumSq f T⋆ := by
  calc sumSq e T = ∑' i, ∑' j, ‖⟪f j, T (e i)⟫_ℂ‖ₑ ^ 2 := by simp_rw [parseval, sumSq]
    _ = ∑' j, ∑' i, ‖⟪f j, T (e i)⟫_ℂ‖ₑ ^ 2 := tsum_comm
    _ = ∑' j, ∑' i, ‖⟪e i, T⋆ (f j)⟫_ℂ‖ₑ ^ 2 := by
      refine tsum_congr fun j => tsum_congr fun i => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]
    _ = sumSq f T⋆ := by simp_rw [parseval, sumSq]

/-- Step 1: the sum does not depend on the basis. -/
theorem sumSq_basis (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) :
    sumSq e T = sumSq f T := (sumSq_adjoint e f T).trans (sumSq_adjoint f f T).symm

/-- `T` is a Hilbert–Schmidt operator: the sum is finite for the orthonormal bases of `H`. -/
def IsHS (T : H →L[ℂ] H) : Prop :=
  ∀ (w : Set H) (e : HilbertBasis w ℂ H), sumSq e T ≠ ∞

variable (H) in
/-- One chosen orthonormal basis. -/
def std : HilbertBasis (exists_hilbertBasis ℂ H).choose ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

/-- The Hilbert–Schmidt norm. -/
def hsNorm (T : H →L[ℂ] H) : ℝ := √(sumSq (std H) T).toReal

lemma isHS_iff (e : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} : IsHS T ↔ sumSq e T ≠ ∞ :=
  ⟨fun h => sumSq_basis (std H) e T ▸ h _ _, fun h _ f => sumSq_basis e f T ▸ h⟩

lemma hsNorm_nonneg (T : H →L[ℂ] H) : 0 ≤ hsNorm T := Real.sqrt_nonneg _

lemma hsNorm_sq (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    hsNorm T ^ 2 = (sumSq e T).toReal := by
  rw [hsNorm, Real.sq_sqrt ENNReal.toReal_nonneg, sumSq_basis (std H) e]

lemma IsHS.hasSum (e : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (h : IsHS T) :
    HasSum (fun i => ‖T (e i)‖ ^ 2) (hsNorm T ^ 2) := by
  rw [hsNorm_sq e, sumSq, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ((isHS_iff e).mp h))]
  simpa using ENNReal.hasSum_toReal ((isHS_iff e).mp h)

lemma isHS_of_summable (e : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (h : Summable fun i => ‖T (e i)‖ ^ 2) : IsHS T := by
  rw [isHS_iff e, sumSq]
  have := ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖T (e i)‖) h
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at this
  exact this ▸ ENNReal.ofReal_ne_top

/-- Part (a), last claim: the adjoint is Hilbert–Schmidt with the same norm. -/
theorem IsHS.adjoint {T : H →L[ℂ] H} (h : IsHS T) : IsHS T⋆ :=
  (isHS_iff (std H)).mpr (sumSq_adjoint (std H) (std H) T ▸ h _ _)

theorem hsNorm_adjoint (T : H →L[ℂ] H) : hsNorm T⋆ = hsNorm T := by
  rw [hsNorm, hsNorm, sumSq_adjoint (std H) (std H) T]

/-! ### Step 2 -/

/-- A unit vector belongs to an orthonormal basis, so `‖T‖ ≤ ‖T‖₂`. -/
theorem opNorm_le {T : H →L[ℂ] H} (h : IsHS T) : ‖T‖ ≤ hsNorm T := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (hsNorm_nonneg T) fun x hx => ?_
  have ho : Orthonormal ℂ ((↑) : ({x} : Set H) → H) :=
    ⟨fun i => by rw [i.2]; exact hx, fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
  obtain ⟨w, b, hw, hb⟩ := ho.exists_hilbertBasis_extension
  have t := le_hasSum (h.hasSum b) ⟨x, hw rfl⟩ fun _ _ => sq_nonneg _
  rw [hb] at t
  exact (sq_le_sq₀ (norm_nonneg _) (hsNorm_nonneg T)).mp t

theorem IsHS.comp_left {T : H →L[ℂ] H} (h : IsHS T) (A : H →L[ℂ] H) :
    IsHS (A ∘L T) ∧ hsNorm (A ∘L T) ≤ ‖A‖ * hsNorm T := by
  have b (i) : ‖(A ∘L T) (std H i)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖T (std H i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  have s := (h.hasSum (std H)).mul_left (‖A‖ ^ 2)
  have hs := isHS_of_summable (std H) (s.summable.of_nonneg_of_le (fun _ => sq_nonneg _) b)
  refine ⟨hs, (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _))).mp ?_⟩
  rw [mul_pow]
  exact hasSum_le b (hs.hasSum _) s

theorem IsHS.comp_right {T : H →L[ℂ] H} (h : IsHS T) (B : H →L[ℂ] H) :
    IsHS (T ∘L B) ∧ hsNorm (T ∘L B) ≤ hsNorm T * ‖B‖ := by
  have k := h.adjoint.comp_left B⋆
  have e : (B⋆ ∘L T⋆)⋆ = T ∘L B := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  refine ⟨e ▸ k.1.adjoint, ?_⟩
  rw [← e, hsNorm_adjoint, ← hsNorm_adjoint T, mul_comm]
  simpa using k.2

/-- The family `(T eᵢ)` in the space of the square-summable families in `H`. -/
def fam (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (h : IsHS T) : lp (fun _ : ι => H) 2 :=
  ⟨fun i => T (e i), (memℓp_gen_iff (by norm_num)).mpr (by simpa using (h.hasSum e).summable)⟩

lemma norm_fam (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (h : IsHS T) :
    ‖fam e T h‖ = hsNorm T := by
  refine (sq_eq_sq₀ (norm_nonneg _) (hsNorm_nonneg _)).mp ?_
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (fam e T h)
  rw [← (h.hasSum e).tsum_eq]
  simpa [fam] using this

theorem IsHS.add {S T : H →L[ℂ] H} (hS : IsHS S) (hT : IsHS T) :
    IsHS (S + T) ∧ hsNorm (S + T) ≤ hsNorm S + hsNorm T := by
  have m := lp.memℓp (fam (std H) S hS + fam (std H) T hT)
  have h : IsHS (S + T) := isHS_of_summable (std H) (by
    simpa using! (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp m)
  refine ⟨h, ?_⟩
  rw [← norm_fam (std H) _ h, ← norm_fam (std H) _ hS, ← norm_fam (std H) _ hT]
  exact norm_add_le (fam (std H) S hS) (fam (std H) T hT)

theorem IsHS.smul {T : H →L[ℂ] H} (hT : IsHS T) (c : ℂ) :
    IsHS (c • T) ∧ hsNorm (c • T) = ‖c‖ * hsNorm T := by
  have m := lp.memℓp (c • fam (std H) T hT)
  have h : IsHS (c • T) := isHS_of_summable (std H) (by
    simpa using! (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp m)
  refine ⟨h, ?_⟩
  rw [← norm_fam (std H) _ h, ← norm_fam (std H) _ hT]
  exact norm_smul c (fam (std H) T hT)

lemma isHS_zero : IsHS (0 : H →L[ℂ] H) :=
  isHS_of_summable (std H) (by simp)

theorem hsNorm_eq_zero {T : H →L[ℂ] H} (h : IsHS T) : hsNorm T = 0 ↔ T = 0 := by
  refine ⟨fun h0 => norm_le_zero_iff.mp ((opNorm_le h).trans h0.le), ?_⟩
  rintro rfl
  simp [hsNorm, sumSq]

variable (H) in
/-- The vector space of the Hilbert–Schmidt operators. -/
def space : Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | IsHS T}
  add_mem' h k := (h.add k).1
  zero_mem' := isHS_zero
  smul_mem' c _ h := (h.smul c).1

/-! ### Step 3 -/

/-- An orthonormal basis of `H` that consists of one of `W` and vectors perpendicular to `W`. -/
theorem extend (W : Submodule ℂ H) [FiniteDimensional ℂ W] :
    ∃ (w : Set H) (e : HilbertBasis w ℂ H) (g : Fin (Module.finrank ℂ W) → w),
      Function.Injective g ∧ (∀ i, e (g i) = stdOrthonormalBasis ℂ W i) ∧
      ∀ j ∉ Set.range g, ∀ x ∈ W, ⟪x, e j⟫_ℂ = 0 := by
  let b := stdOrthonormalBasis ℂ W
  let v := fun i => (b i : H)
  have hv : Orthonormal ℂ v := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  obtain ⟨w, e, hw, he⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let g := fun i => (⟨v i, hw ⟨i, rfl⟩⟩ : w)
  have hg (i) : e (g i) = v i := by rw [he]
  have inj : Function.Injective g := fun i j h => by
    have h' : v i = v j := congrArg (fun z : w => (z : H)) h
    exact hv.linearIndependent.injective h'
  refine ⟨w, e, g, inj, hg,
    fun j hj x hx => ?_⟩
  have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • v i := by
    simpa [v] using congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
  rw [hx', sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_left, ← hg, e.orthonormal.2 (fun h => hj ⟨i, h⟩), mul_zero]

/-- An operator of finite rank is Hilbert–Schmidt: take a basis that extends one of `FH`. -/
theorem isHS_of_finiteRank (F : H →L[ℂ] H) (hF : FiniteRank F) : IsHS F := by
  have : FiniteDimensional ℂ F.range := hF
  obtain ⟨w, e, g, _, _, perp⟩ := extend F.range
  -- a basis vector outside the basis of `FH` is perpendicular to `FH`, so `F*` kills it
  have kill (j) (hj : j ∉ Set.range g) : F⋆ (e j) = 0 := by
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact perp j hj _ ⟨x, rfl⟩
  have hs : IsHS F⋆ := by
    refine isHS_of_summable e (summable_of_hasFiniteSupport ?_)
    refine (Set.finite_range g).subset fun j hj => ?_
    by_contra h
    exact hj (by simp [kill j h])
  simpa using hs.adjoint

/-- Hilbert–Schmidt operators are compact: `T P_s → T` for the projections `P_s` to the spans
of finitely many basis vectors. -/
theorem IsHS.isCompact {T : H →L[ℂ] H} (h : IsHS T) : IsCompactOperator T := by
  classical
  let e := std H
  let P := fun s : Finset (exists_hilbertBasis ℂ H).choose =>
    ∑ i ∈ s, (innerSL ℂ (e i)).smulRight (e i)
  have hP (s) (i) : P s (e i) = if i ∈ s then e i else 0 := by
    simp [P, _root_.sum_apply, orthonormal_iff_ite.mp e.orthonormal]
  have hr (s) : (T ∘L P s).range ≤ Submodule.span ℂ ((fun i => T (e i)) '' s) := by
    rintro _ ⟨x, rfl⟩
    simp only [P, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      _root_.sum_apply, map_sum, ContinuousLinearMap.smulRight_apply, map_smul]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have fin (s) : FiniteRank (T ∘L P s) := by
    have := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image fun i => T (e i))
    exact Submodule.finiteDimensional_of_le (hr s)
  -- `‖T - T P_s‖² ≤ ‖T - T P_s‖₂² = ∑_{i ∉ s} ‖T eᵢ‖²`
  have est (s) : ‖T - T ∘L P s‖ ^ 2 ≤ (∑' i : {i // i ∉ s}, ‖T (e i)‖ₑ ^ 2).toReal := by
    have hs : IsHS (T - T ∘L P s) := by
      have := h.add ((h.comp_right (P s)).1.smul (-1)).1
      simpa [sub_eq_add_neg] using this.1
    refine (pow_le_pow_left₀ (norm_nonneg _) (opNorm_le hs) 2).trans_eq ?_
    rw [hsNorm_sq e, sumSq]
    congr 1
    rw [show (∑' i : {i // i ∉ s}, ‖T (e i)‖ₑ ^ 2) = _ from
      tsum_subtype {i | i ∉ s} (fun i => ‖T (e i)‖ₑ ^ 2)]
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ s <;> simp [hP, hi]
  have lim : Tendsto (fun s => ‖T - T ∘L P s‖ ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_tsum_compl_atTop_zero (h _ e))
    exact squeeze_zero (fun _ => sq_nonneg _) est this
  refine isCompactOperator_of_tendsto (F := fun s => T ∘L P s) (l := atTop) ?_
    (Eventually.of_forall fun s => (fin s).compact)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := lim.sqrt
  simpa [Real.sqrt_sq, norm_sub_rev] using this

/-! ### Step 4: integral operators -/

omit [CompleteSpace H] in
lemma countable_index [TopologicalSpace.SeparableSpace H] (e : HilbertBasis ι ℂ H) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (e i) (1 / 2))
    (fun i j hij => ?_) (fun _ => Metric.isOpen_ball) (fun i => ⟨e i, by simp⟩)
  refine Metric.ball_disjoint_ball ?_
  have h : ‖e i - e j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (e i - e j)]

section Kernels
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

omit [SFinite μ] in
lemma enorm_sq (f : Lp ℂ 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero (Lp.aestronglyMeasurable f)
  simpa [Lp.eNorm_def] using this

/-- The function `s ↦ ∫ k(s,t) f(t) dt`. -/
def integralOp (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) (s : α) : ℂ := ∫ t, k (s, t) * f t ∂μ

open Classical in
/-- The row `t ↦ conj k(s,t)`, as an element of `L²` where that is possible. -/
def row (k : Lp ℂ 2 (μ.prod μ)) (s : α) : Lp ℂ 2 μ :=
  if h : MemLp (fun t => star (k (s, t))) 2 μ then h.toLp else 0

lemma enorm_sq_kernel (k : Lp ℂ 2 (μ.prod μ)) :
    ‖k‖ₑ ^ 2 = ∫⁻ s, ∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ ∂μ := by
  rw [enorm_sq, lintegral_prod _ ((Lp.aestronglyMeasurable k).eNorm.pow_const 2)]

/-- Almost every row of the kernel is square integrable. -/
lemma row_spec (k : Lp ℂ 2 (μ.prod μ)) : ∀ᵐ s ∂μ,
    (∀ f : Lp ℂ 2 μ, integralOp k f s = ⟪row k s, f⟫_ℂ) ∧
      ‖row k s‖ₑ ^ 2 = ∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ := by
  have hm := (Lp.aestronglyMeasurable k)
  have fin : ∀ᵐ s ∂μ, ∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ < ∞ := by
    refine ae_lt_top' (hm.eNorm.pow_const 2).lintegral_prod_right' ?_
    rw [← enorm_sq_kernel]
    exact ENNReal.pow_ne_top eNorm_ne_top
  filter_upwards [fin, hm.prodMk_left] with s hs hs'
  have h : MemLp (fun t => star (k (s, t))) 2 μ := by
    refine MemLp.star (f := fun t => k (s, t)) ?_
    have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hs'
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at this
    rw [← this] at hs
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <| (ENNReal.pow_lt_top_iff.mp hs).resolve_right two_ne_zero
  have hr : row k s = h.toLp := dite_eq_left h
  have ae : row k s =ᵐ[μ] fun t => star (k (s, t)) := hr ▸ h.coeFn_toLp
  constructor
  · intro f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae] with t ht
    simp [ht, mul_comm]
  · rw [enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [ae] with t ht
    simp [ht]

lemma memLp_integralOp (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    MemLp (integralOp k f) 2 μ ∧
      ∫⁻ s, ‖integralOp k f s‖ₑ ^ 2 ∂μ ≤ (‖k‖ₑ * ‖f‖ₑ) ^ 2 := by
  have hm : AEStronglyMeasurable (integralOp k f) μ :=
    ((Lp.aestronglyMeasurable k).mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  have b : ∫⁻ s, ‖integralOp k f s‖ₑ ^ 2 ∂μ ≤ (‖k‖ₑ * ‖f‖ₑ) ^ 2 := by
    calc _ ≤ ∫⁻ s, (∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ) * ‖f‖ₑ ^ 2 ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [row_spec k] with s hs
          rw [hs.1 f, ← hs.2, ← mul_pow]
          refine pow_le_pow_left ?_ 2
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = _ := by
          rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top), ← enorm_sq_kernel, mul_pow]
  refine ⟨?_, b⟩
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hm
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at this
  rw [← this] at b
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <| (ENNReal.pow_lt_top_iff.mp (b.trans_lt (ENNReal.pow_lt_top
    (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)))).resolve_right two_ne_zero

/-- The operator with the kernel `k`. -/
def kernelOp (k : Lp ℂ 2 (μ.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_integralOp k f).1.toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [row_spec k] with s hs
        simp [hs.1, inner_add_right]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [row_spec k] with s hs
        simp [hs.1, inner_smul_right] } ‖k‖ fun f => by
    have h : ‖(memLp_integralOp k f).1.toLp‖ₑ ^ 2 ≤ (‖k‖ₑ * ‖f‖ₑ) ^ 2 := by
      rw [enorm_sq]
      refine (lintegral_congr_ae ?_).trans_le (memLp_integralOp k f).2
      filter_upwards [(memLp_integralOp k f).1.coeFn_toLp] with s hs
      rw [hs]
    have h' := (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h
    simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) h'

theorem kernelOp_apply (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    kernelOp k f =ᵐ[μ] fun s => ∫ t, k (s, t) * f t ∂μ :=
  (memLp_integralOp k f).1.coeFn_toLp

/-- Step 4: exchange the sum over the basis with the integral over the rows. -/
theorem sumSq_kernelOp [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (k : Lp ℂ 2 (μ.prod μ)) :
    sumSq e (kernelOp k) = ‖k‖ₑ ^ 2 := by
  have := countable_index e
  calc sumSq e (kernelOp k) = ∑' i, ∫⁻ s, ‖kernelOp k (e i) s‖ₑ ^ 2 ∂μ := by
        simp_rw [sumSq, enorm_sq]
    _ = ∫⁻ s, ∑' i, ‖kernelOp k (e i) s‖ₑ ^ 2 ∂μ :=
        (lintegral_tsum fun i => (Lp.aestronglyMeasurable _).eNorm.pow_const 2).symm
    _ = ∫⁻ s, ∑' i, ‖⟪e i, row k s⟫_ℂ‖ₑ ^ 2 ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [row_spec k, ae_all_iff.mpr fun i => kernelOp_apply k (e i)] with s hs hk
        refine tsum_congr fun i => ?_
        rw [hk i, ← integralOp, hs.1, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]
    _ = ∫⁻ s, ∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [row_spec k] with s hs
        rw [parseval, hs.2]
    _ = _ := (enorm_sq_kernel k).symm

end Kernels

/-- The measure on `[0,1]`. -/
abbrev unit : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- ana.fredholm.hilbert-schmidt.proof, part (a). -/
theorem partA (T : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H) :
    ∑' i, ‖T (e i)‖ₑ ^ 2 = ∑' j, ‖T (f j)‖ₑ ^ 2 ∧
    ∑' i, ‖T (e i)‖ₑ ^ 2 = ∑' j, ‖T⋆ (f j)‖ₑ ^ 2 :=
  ⟨sumSq_basis e f T, sumSq_adjoint e f T⟩

/-- ana.fredholm.hilbert-schmidt.proof, part (b). -/
theorem partB {T : H →L[ℂ] H} (hT : IsHS T) :
    ‖T‖ ≤ hsNorm T ∧ IsCompactOperator T ∧
    (∀ A B : H →L[ℂ] H, IsHS (A ∘L T ∘L B) ∧ hsNorm (A ∘L T ∘L B) ≤ ‖A‖ * hsNorm T * ‖B‖) ∧
    (∀ S, IsHS S → IsHS (S + T) ∧ hsNorm (S + T) ≤ hsNorm S + hsNorm T) ∧
    (∀ c : ℂ, IsHS (c • T) ∧ hsNorm (c • T) = ‖c‖ * hsNorm T) ∧
    (hsNorm T = 0 ↔ T = 0) ∧
    (∀ F : H →L[ℂ] H, FiniteRank F → IsHS F) := by
  refine ⟨opNorm_le hT, hT.isCompact, fun A B => ?_, fun S hS => hS.add hT, hT.smul,
    hsNorm_eq_zero hT, isHS_of_finiteRank⟩
  have h := hT.comp_right B
  refine ⟨(h.1.comp_left A).1, (h.1.comp_left A).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg A)

/-- ana.fredholm.hilbert-schmidt.proof, part (c): the operator with the kernel `k` exists,
it is a Hilbert–Schmidt operator, and `‖T‖₂ = ‖k‖₂`. -/
theorem partC (k : Lp ℂ 2 (unit.prod unit)) :
    ∃! T : Lp ℂ 2 unit →L[ℂ] Lp ℂ 2 unit,
      (∀ f, T f =ᵐ[unit] fun s => ∫ t in Set.Icc 0 1, k (s, t) * f t) ∧
      IsHS T ∧ hsNorm T = ‖k‖ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have h := sumSq_kernelOp (std (Lp ℂ 2 unit)) k
  refine ⟨kernelOp k, ⟨kernelOp_apply k, ?_, ?_⟩, fun S hS => ?_⟩
  · rw [isHS_iff (std _), h]
    exact ENNReal.pow_ne_top eNorm_ne_top
  · rw [hsNorm, h]
    simp
  · refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    exact (hS.1 f).trans (kernelOp_apply k f).symm

/-- ana.fredholm.hilbert-schmidt.proof, all parts. The Hilbert–Schmidt operators are the
subspace `space H`. -/
theorem hilbertSchmidt :
    (∀ (T : H →L[ℂ] H) (v w : Set H) (e : HilbertBasis v ℂ H) (f : HilbertBasis w ℂ H),
      ∑' i, ‖T (e i)‖ₑ ^ 2 = ∑' j, ‖T (f j)‖ₑ ^ 2 ∧
      ∑' i, ‖T (e i)‖ₑ ^ 2 = ∑' j, ‖T⋆ (f j)‖ₑ ^ 2 ∧
      hsNorm T ^ 2 = (∑' i, ‖T (e i)‖ₑ ^ 2).toReal) ∧
    (∀ T ∈ space H, ‖T‖ ≤ hsNorm T ∧ IsCompactOperator T ∧
      (∀ A B : H →L[ℂ] H,
        A ∘L T ∘L B ∈ space H ∧ hsNorm (A ∘L T ∘L B) ≤ ‖A‖ * hsNorm T * ‖B‖) ∧
      (∀ S ∈ space H, hsNorm (S + T) ≤ hsNorm S + hsNorm T) ∧
      (∀ c : ℂ, hsNorm (c • T) = ‖c‖ * hsNorm T) ∧ (hsNorm T = 0 ↔ T = 0)) ∧
    (∀ F : H →L[ℂ] H, FiniteRank F → F ∈ space H) ∧
    (∀ k : Lp ℂ 2 (unit.prod unit), ∃! T : Lp ℂ 2 unit →L[ℂ] Lp ℂ 2 unit,
      (∀ f, T f =ᵐ[unit] fun s => ∫ t in Set.Icc 0 1, k (s, t) * f t) ∧
      IsHS T ∧ hsNorm T = ‖k‖) := by
  refine ⟨fun T v w e f => ⟨(partA T e f).1, (partA T e f).2, hsNorm_sq e T⟩, fun T hT => ?_, isHS_of_finiteRank, partC⟩
  obtain ⟨a, b, c, d, s, z, _⟩ := partB hT
  exact ⟨a, b, c, fun S hS => (d S hS).2, fun r => (s r).2, z⟩

end Arche.Lessons.FredholmOperators.HilbertSchmidt
