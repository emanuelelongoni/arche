import Mathlib

/-!
The operator with a square integrable kernel on `L²(μ)`: steps 1 and 3 of
`ana.hilbert.integral-operators.proof`, for real or complex scalars `𝕜` and any measure `μ` for
which the product `μ × μ` obeys Tonelli's theorem.

The inner product of Mathlib is linear in the second place, so `⟨f, g⟩` of the text is `⟪g, f⟫`.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open Filter Topology MeasureTheory
namespace Arche.Lessons.HilbertSpaces.KernelOperator

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {k k' : X × X → 𝕜}

/-- `(Tf)(s) = ∫ k(s,t) f(t) dt`. -/
def value (μ : Measure X) (k : X × X → 𝕜) (f : X → 𝕜) (s : X) : 𝕜 := ∫ t, k (s, t) * f t ∂μ

lemma square {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {ν : Measure Y} {f : Y → E}
    (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

lemma finite {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {ν : Measure Y} {f : Y → E} :
    MemLp f 2 ν ↔ eLpNorm f 2 ν < ∞ := memLp_iff_eLpNorm_of_ne_zero two_ne_zero

/-- Step 1, by Tonelli: `∫ (∫ |k(s,t)|² dt) ds = ‖k‖₂²`. -/
lemma tonelli (hk : MemLp k 2 (μ.prod μ)) :
    ∫⁻ s, (∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ) ∂μ = eLpNorm k 2 (μ.prod μ) ^ 2 := by
  rw [square hk.aestronglyMeasurable,
    lintegral_prod _ (hk.aestronglyMeasurable.eNorm.pow_const 2)]

/-- Step 1: `∫ |k(s,t)|² dt < ∞` for almost all `s`. -/
lemma sections (hk : MemLp k 2 (μ.prod μ)) : ∀ᵐ s ∂μ, MemLp (fun t => k (s, t)) 2 μ := by
  have fin : ∫⁻ s, (∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ) ∂μ ≠ ∞ := by
    rw [tonelli hk]
    exact ENNReal.pow_ne_top (finite.mp hk).ne
  have meas : AEMeasurable (fun s => ∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ) μ :=
    (hk.aestronglyMeasurable.eNorm.pow_const 2).lintegral_prod_right'
  filter_upwards [ae_lt_top' meas fin, hk.aestronglyMeasurable.prodMk_left] with s h m
  refine finite.mpr ?_
  rw [← square m] at h
  by_contra! top
  rw [top_le_iff.mp top] at h
  simp at h

/-- For almost all `s` the integral that defines `(Tf)(s)` exists. -/
lemma integrable (hk : MemLp k 2 (μ.prod μ)) :
    ∀ᵐ s ∂μ, ∀ f : X → 𝕜, MemLp f 2 μ → Integrable (fun t => k (s, t) * f t) μ := by
  filter_upwards [sections hk] with s h f hf
  exact h.integrable_mul hf

/-- Step 1: `|(Tf)(s)|² ≤ ∫ |k(s,t)|² dt · ‖f‖²` for almost all `s`. -/
lemma pointwise (hk : MemLp k 2 (μ.prod μ)) {f : X → 𝕜} (hf : MemLp f 2 μ) :
    ∀ᵐ s ∂μ, ‖value μ k f s‖ₑ ^ 2 ≤ (∫⁻ t, ‖k (s, t)‖ₑ ^ 2 ∂μ) * eLpNorm f 2 μ ^ 2 := by
  filter_upwards [sections hk] with s h
  rw [← square h.aestronglyMeasurable, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans
    (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) h.aestronglyMeasurable
      hf.aestronglyMeasurable))

lemma measurable (hk : MemLp k 2 (μ.prod μ)) {f : X → 𝕜} (hf : MemLp f 2 μ) :
    AEStronglyMeasurable (value μ k f) μ :=
  (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'

/-- Step 1: `‖Tf‖ ≤ ‖k‖₂ ‖f‖`, by integration over `s`. -/
lemma bound (hk : MemLp k 2 (μ.prod μ)) {f : X → 𝕜} (hf : MemLp f 2 μ) :
    eLpNorm (value μ k f) 2 μ ≤ eLpNorm k 2 (μ.prod μ) * eLpNorm f 2 μ := by
  refine not_lt.mp fun lt => (ENNReal.pow_lt_pow_left two_ne_zero lt).not_ge ?_
  rw [square (measurable hk hf), mul_pow, ← tonelli hk,
    ← lintegral_mul_const' _ _ (ENNReal.pow_ne_top (finite.mp hf).ne)]
  exact lintegral_mono_ae (pointwise hk hf)

lemma member (hk : MemLp k 2 (μ.prod μ)) {f : X → 𝕜} (hf : MemLp f 2 μ) :
    MemLp (value μ k f) 2 μ :=
  finite.mpr ((bound hk hf).trans_lt (ENNReal.mul_lt_top (finite.mp hk) (finite.mp hf)))

/-- `ana.hilbert.integral-operators.proof`, step 1: the operator `T` of the kernel `k` on
`L²(μ)`. -/
def op (k : X × X → 𝕜) (hk : MemLp k 2 (μ.prod μ)) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (member hk (Lp.memLp f)).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [integrable hk] with s h
        change value μ k (f + g : Lp 𝕜 2 μ) s = value μ k f s + value μ k g s
        unfold value
        rw [← integral_add (h f (Lp.memLp f)) (h g (Lp.memLp g))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with t e
        rw [e, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        refine ae_of_all _ fun s => ?_
        change value μ k (c • f : Lp 𝕜 2 μ) s = c • value μ k f s
        unfold value
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with t e
        rw [e, Pi.smul_apply, mul_smul_comm] }
    (eLpNorm k 2 (μ.prod μ)).toReal fun f => by
      change ‖(member hk (Lp.memLp f)).toLp‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_lt_top (finite.mp hk) (finite.mp (Lp.memLp f))).ne
        (bound hk (Lp.memLp f))

lemma op_apply (hk : MemLp k 2 (μ.prod μ)) (f : Lp 𝕜 2 μ) :
    op k hk f =ᵐ[μ] value μ k f :=
  MemLp.coeFn_toLp (member hk (Lp.memLp f))

/-- `ana.hilbert.integral-operators.proof`, step 1: `‖T‖ ≤ ‖k‖₂`. -/
theorem op_norm (hk : MemLp k 2 (μ.prod μ)) :
    ‖op k hk‖ ≤ (eLpNorm k 2 (μ.prod μ)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- The operator depends on the class of the kernel only. -/
lemma value_congr (h : k =ᵐ[μ.prod μ] k') (f : X → 𝕜) : value μ k f =ᵐ[μ] value μ k' f := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
  refine integral_congr_ae ?_
  filter_upwards [hs] with t e
  rw [e]

/-- The operators of two kernels differ by the operator of the difference. -/
lemma op_sub (hk : MemLp k 2 (μ.prod μ)) (hk' : MemLp k' 2 (μ.prod μ)) :
    op k hk - op k' hk' = op (k - k') (hk.sub hk') := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (op k hk f) (op k' hk' f), op_apply hk f, op_apply hk' f,
    op_apply (hk.sub hk') f, integrable hk, integrable hk'] with s a b c d i i'
  change ((op k hk f - op k' hk' f : Lp 𝕜 2 μ) : X → 𝕜) s = _
  rw [a, Pi.sub_apply, b, c, d]
  unfold value
  rw [← integral_sub (i f (Lp.memLp f)) (i' f (Lp.memLp f))]
  simp_rw [Pi.sub_apply, sub_mul]

omit [SFinite μ] in
/-- Step 3: `k(s,t) f(t) \overline{g(s)}` is integrable on the square. -/
lemma integrableSquare (hk : MemLp k 2 (μ.prod μ)) {f g : X → 𝕜} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    Integrable (fun p : X × X => k p * (conj (g p.1) * f p.2)) (μ.prod μ) := by
  refine hk.integrable_mul (q := 2) ?_
  have m : AEStronglyMeasurable (fun p : X × X => conj (g p.1) * f p.2) (μ.prod μ) :=
    (RCLike.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_fst).mul hf.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm m]
  have := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).mul_prod
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  refine this.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, RCLike.norm_conj, mul_pow]

/-- Step 3: `⟨Tf, g⟩ = ∬ k(s,t) f(t) \overline{g(s)} dt ds`. -/
lemma double (hk : MemLp k 2 (μ.prod μ)) (f g : Lp 𝕜 2 μ) :
    ⟪g, op k hk f⟫_𝕜 = ∫ s, ∫ t, k (s, t) * (conj (g s) * f t) ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [op_apply hk f] with s e
  rw [RCLike.inner_apply, e]
  unfold value
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change k (s, t) * f t * conj (g s) = _
  ring

/-- `ana.hilbert.integral-operators.proof`, step 3: if `k(t,s) = \overline{k(s,t)}` almost
everywhere, then `⟨Tf, g⟩ = ⟨f, Tg⟩`. -/
theorem symmetric (hk : MemLp k 2 (μ.prod μ))
    (h : ∀ᵐ p ∂μ.prod μ, k (p.2, p.1) = conj (k p)) (f g : Lp 𝕜 2 μ) :
    ⟪g, op k hk f⟫_𝕜 = ⟪op k hk g, f⟫_𝕜 := by
  rw [double hk, integral_integral_swap (f := fun s t => k (s, t) * (conj (g s) * f t))
    (integrableSquare hk (Lp.memLp f) (Lp.memLp g)), ← inner_conj_symm, double hk, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  rw [← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [ht] with s e
  change k (s, t) = conj (k (t, s)) at e
  rw [e]
  simp only [map_mul, RCLike.conj_conj]
  ring

end Arche.Lessons.HilbertSpaces.KernelOperator
