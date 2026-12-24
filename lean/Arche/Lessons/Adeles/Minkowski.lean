import Arche.Lessons.Adeles.Adeles
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Principal adeles in a large box

The conditions at the finite places define an ideal, and those at the infinite places a convex
body. Minkowski's theorem finds a number of the field that satisfies all of them.
-/

open Set Filter Topology IsDedekindDomain NumberField MeasureTheory Module
open NumberField.InfinitePlace
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ProductFormula Arche.Lessons.Adeles.Adeles
noncomputable section
namespace Arche.Lessons.Adeles.Minkowski

variable {K : Type*} [Field K] [NumberField K]

/-- Nonzero elements of `𝒪_v` have the absolute value `q ^ (-e)` with a natural number `e`. -/
theorem exists_expo (v : FinPlace K) (y : v.adicCompletion K) (h0 : y ≠ 0) (h1 : ‖y‖ ≤ 1) :
    ∃ e : ℕ, ‖y‖ = (q v ^ e)⁻¹ := by
  obtain ⟨m, hm⟩ := (norm_values v y).resolve_left h0
  have : m ≤ 0 := by
    rw [hm] at h1
    exact (zpow_le_one_iff_right₀ (one_lt_q v)).1 h1
  refine ⟨(-m).toNat, ?_⟩
  rw [hm, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by lia), neg_neg]

/-- Step 1. Let `m ≥ 1` be an integer with `m a_v ∈ 𝒪_v` at all finite places. The integers `r`
with `|r|_v ≤ |m a_v|_v` at all finite places form an ideal, the product of the powers of the
prime ideals with the exponents of `m a`, and its norm is `m ^ n / F`, where `F` is the product
of the `|a_v|_v` over the finite places. -/
theorem exists_ideal (a : 𝔸[K]ˣ) {m : ℕ} (hm : 0 < m)
    (hma : ∀ v : FinPlace K, ‖((m : K) : v.adicCompletion K) * a.1.2 v‖ ≤ 1) :
    ∃ J : Ideal (𝓞 K), J ≠ 0 ∧
      (∀ r : 𝓞 K, r ∈ J ↔ ∀ v : FinPlace K, ‖((r : K) : v.adicCompletion K)‖ ≤
        ‖((m : K) : v.adicCompletion K) * a.1.2 v‖) ∧
      (Ideal.absNorm J : ℝ) * ∏ᶠ v : FinPlace K, ‖a.1.2 v‖ = (m : ℝ) ^ finrank ℚ K := by
  classical
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  have hmO : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have mne (v : FinPlace K) : ((m : K) : v.adicCompletion K) ≠ 0 :=
    (map_ne_zero (FinitePlace.embedding v)).2 hmK
  choose e he using fun v : FinPlace K =>
    exists_expo v _ (mul_ne_zero (mne v) (idele_ne_fin a v)) (hma v)
  have fm : {v : FinPlace K | ‖((m : K) : v.adicCompletion K)‖ ≠ 1}.Finite := by
    simpa using finite_int hmO
  have fa : {v : FinPlace K | ‖a.1.2 v‖ ≠ 1}.Finite := idele_norm_eq_one a
  let S := (fm.union fa).toFinset
  have hS (v) (hv : v ∉ S) : ‖((m : K) : v.adicCompletion K) * a.1.2 v‖ = 1 := by
    have h : ¬ (v ∈ {v : FinPlace K | ‖((m : K) : v.adicCompletion K)‖ ≠ 1} ∪
      {v : FinPlace K | ‖a.1.2 v‖ ≠ 1}) := fun h => hv ((Set.Finite.mem_toFinset _).2 h)
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    rw [norm_mul, h.1, h.2, one_mul]
  let J : Ideal (𝓞 K) := ∏ v ∈ S, v.asIdeal ^ e v
  have cop : (S : Set (FinPlace K)).Pairwise
      (Function.onFun IsCoprime fun v => v.asIdeal ^ e v) := fun v _ w _ hvw =>
    IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2
      (v.isMaximal.coprime_of_ne w.isMaximal fun h => hvw (HeightOneSpectrum.ext h)))
  refine ⟨J, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot, fun r => ?_, ?_⟩
  · rw [show J = ⨅ v ∈ S, v.asIdeal ^ e v from
      Ideal.prod_eq_iInf_of_pairwise_isCoprime cop]
    simp only [Ideal.mem_iInf, ← norm_le_iff_mem_pow, ← he]
    refine ⟨fun h v => ?_, fun h v _ => h v⟩
    by_cases hv : v ∈ S
    · exact h v hv
    · rw [hS v hv]; exact norm_int_le_one v r
  · have h1 : (Ideal.absNorm J : ℝ) = ∏ v ∈ S, ‖((m : K) : v.adicCompletion K) * a.1.2 v‖⁻¹ := by
      simp only [J, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, he, inv_inv]
    have h2 : ∏ v ∈ S, ‖((m : K) : v.adicCompletion K) * a.1.2 v‖ =
        (∏ᶠ v : FinPlace K, ‖((m : K) : v.adicCompletion K)‖) *
          ∏ᶠ v : FinPlace K, ‖a.1.2 v‖ := by
      rw [← finprod_mul_distrib fm fa, finprod_eq_prod_of_mulSupport_subset (s := S)]
      · exact Finset.prod_congr rfl fun v _ => norm_mul _ _
      · intro v hv
        by_contra h
        exact hv ((norm_mul _ _).symm.trans (hS v h))
    have h3 : ∏ᶠ v : FinPlace K, ‖((m : K) : v.adicCompletion K)‖ =
        ((m : ℝ) ^ finrank ℚ K)⁻¹ := by
      have := finite_product hmO
      have hn : Algebra.norm ℚ (m : K) = (m : ℚ) ^ finrank ℚ K := by
        simpa using Algebra.norm_algebraMap (S := K) (m : ℚ)
      rw [show ((m : 𝓞 K) : K) = (m : K) from map_natCast _ m, hn] at this
      rw [this]
      push_cast
      rw [abs_of_nonneg (by positivity)]
    have pF : 0 < ∏ᶠ v : FinPlace K, ‖a.1.2 v‖ :=
      finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos)
        fun v => norm_pos_iff.2 (idele_ne_fin a v)
    rw [h1, Finset.prod_inv_distrib, h2, h3]
    have : (0 : ℝ) < (m : ℝ) ^ finrank ℚ K := by positivity
    field_simp

open scoped Classical in
/-- Step 2, the body: a product of closed intervals and discs. -/
def body (f : InfinitePlace K → ℝ) : Set (mixedEmbedding.mixedSpace K) :=
  (univ.pi fun w : {w : InfinitePlace K // IsReal w} => Metric.closedBall 0 (f w)) ×ˢ
    (univ.pi fun w : {w : InfinitePlace K // IsComplex w} => Metric.closedBall 0 (f w))

open scoped Classical in
/-- Step 2, the volume of the body: `2 ^ r₁ π ^ r₂` times the product of the radii, squared at
the complex places. -/
theorem volume_body (f : InfinitePlace K → ℝ) (hf : ∀ w, 0 ≤ f w) :
    volume (body f) = ENNReal.ofReal
      (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * ∏ w, f w ^ w.mult) := by
  have hr : volume (univ.pi fun w : {w : InfinitePlace K // IsReal w} =>
      Metric.closedBall (0 : ℝ) (f w)) = ENNReal.ofReal (∏ w : {w : InfinitePlace K // IsReal w},
        (2 * f w)) := by
    rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg
      (f := fun w : {w : InfinitePlace K // IsReal w} => 2 * f w)
      fun w _ => mul_nonneg zero_le_two (hf w)]
    exact Finset.prod_congr rfl fun w _ => Real.volume_closedBall _ _
  have hc : volume (univ.pi fun w : {w : InfinitePlace K // IsComplex w} =>
      Metric.closedBall (0 : ℂ) (f w)) =
        ENNReal.ofReal (∏ w : {w : InfinitePlace K // IsComplex w}, (f w ^ 2 * Real.pi)) := by
    rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg
      (f := fun w : {w : InfinitePlace K // IsComplex w} => f w ^ 2 * Real.pi) fun w _ =>
      mul_nonneg (pow_nonneg (hf w) 2) Real.pi_pos.le]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Complex.volume_closedBall, ENNReal.ofReal_mul (pow_nonneg (hf w) 2),
      ENNReal.ofReal_pow (hf w)]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  rw [body, Measure.volume_eq_prod, Measure.prod_prod, hr, hc, ← ENNReal.ofReal_mul
    (p := ∏ w : {w : InfinitePlace K // IsReal w}, 2 * f w)
    (Finset.prod_nonneg fun w _ => mul_nonneg zero_le_two (hf w)), prod_eq_prod_mul_prod]
  congr 1
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mult_isReal,
    mult_isComplex, pow_one, nrRealPlaces, nrComplexPlaces]
  ring

omit [NumberField K] in
theorem body_compact (f : InfinitePlace K → ℝ) : IsCompact (body f) :=
  (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

omit [NumberField K] in
theorem body_convex (f : InfinitePlace K → ℝ) : Convex ℝ (body f) :=
  (convex_pi fun _ _ => convex_closedBall _ _).prod (convex_pi fun _ _ => convex_closedBall _ _)

omit [NumberField K] in
theorem body_symm (f : InfinitePlace K → ℝ) : ∀ x ∈ body f, -x ∈ body f := by
  rintro x ⟨h1, h2⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have := h1 w hw
    rw [mem_closedBall_zero_iff] at this ⊢
    exact (norm_neg _).trans_le this
  · have := h2 w hw
    rw [mem_closedBall_zero_iff] at this ⊢
    exact (norm_neg _).trans_le this

omit [NumberField K] in
theorem mem_body (f : InfinitePlace K → ℝ) (x : K) (hx : mixedEmbedding K x ∈ body f)
    (w : InfinitePlace K) : w x ≤ f w := by
  by_cases h : w.IsReal
  · have := hx.1 ⟨w, h⟩ (mem_univ _)
    rw [mem_closedBall_zero_iff, mixedEmbedding.mixedEmbedding_apply_isReal,
      norm_embedding_of_isReal] at this
    exact this
  · have := hx.2 ⟨w, not_isReal_iff_isComplex.1 h⟩ (mem_univ _)
    rw [mem_closedBall_zero_iff, mixedEmbedding.mixedEmbedding_apply_isComplex,
      norm_embedding_eq] at this
    exact this

variable (K) in
/-- The constant `c = (2 / π) ^ r₂ √|d|`. -/
def bound : ℝ := (2 / Real.pi) ^ nrComplexPlaces K * √|(discr K : ℝ)|

variable (K) in
theorem bound_pos : 0 < bound K := by
  have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  unfold bound
  positivity

/-- nt.adeles.minkowski.proof. Let `c = (2 / π) ^ r₂ √|d|`. If `a` is an idele with `|a| ≥ c`,
there is a number `x ≠ 0` in the field with `|x|_v ≤ |a_v|_v` at all places. -/
theorem minkowski : 0 < bound K ∧ ∀ a : 𝔸[K]ˣ, bound K ≤ ideleAbs a → ∃ x : K, x ≠ 0 ∧
    (∀ v : InfinitePlace K, absInf v (x : v.Completion) ≤ absInf v (a.1.1 v)) ∧
    ∀ v : FinPlace K, ‖(x : v.adicCompletion K)‖ ≤ ‖a.1.2 v‖ := by
  classical
  refine ⟨bound_pos K, fun a ha => ?_⟩
  obtain ⟨m, hm, hma⟩ := exists_multiplier a.1
  obtain ⟨J, hJ, hmem, hnorm⟩ := exists_ideal a hm hma
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  set F := ∏ᶠ v : FinPlace K, ‖a.1.2 v‖ with hF
  have pF : 0 < F := finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos)
    fun v => norm_pos_iff.2 (idele_ne_fin a v)
  let f (w : InfinitePlace K) : ℝ := m * ‖a.1.1 w‖
  have hf (w) : 0 ≤ f w := by positivity
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
  -- Step 1: the image of the ideal is a lattice with the covolume `2 ^ (-r₂) √|d| N(J)`.
  have cov : volume (ZSpan.fundamentalDomain (mixedEmbedding.fractionalIdealLatticeBasis K I)) =
      ENNReal.ofReal (Ideal.absNorm J * (2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)|)) := by
    rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity)]
    congr 1
    · rw [show (I : FractionalIdeal (𝓞 K)⁰ K) = (J : FractionalIdeal (𝓞 K)⁰ K) from rfl,
        FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    · congr 1
      · rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos]
        norm_num
      · rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        rw [Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  -- Step 2: the body has a volume of at least `2 ^ n` times the covolume.
  have vol : volume (ZSpan.fundamentalDomain (mixedEmbedding.fractionalIdealLatticeBasis K I)) *
      2 ^ finrank ℝ (mixedEmbedding.mixedSpace K) ≤ volume (body f) := by
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [cov, volume_body f hf, two, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul
      (by positivity), mixedEmbedding.finrank]
    refine ENNReal.ofReal_le_ofReal ?_
    have hE : ∏ w, f w ^ w.mult = m ^ finrank ℚ K * ∏ w, absInf w (a.1.1 w) := by
      simp only [f, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
      rfl
    have hn : (2 : ℝ) ^ finrank ℚ K =
        2 ^ nrRealPlaces K * (2 ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K) := by
      rw [← card_add_two_mul_card_eq_rank K, pow_add, two_mul, pow_add]
    have hA : bound K ≤ (∏ w, absInf w (a.1.1 w)) * F := ha
    rw [hE, hn, ← hnorm]
    set E := ∏ w, absInf w (a.1.1 w)
    have e1 : (2 : ℝ)⁻¹ ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K = 1 := by
      rw [← mul_pow]; norm_num
    have e2 : Real.pi ^ nrComplexPlaces K * bound K =
        2 ^ nrComplexPlaces K * √|(discr K : ℝ)| := by
      rw [bound, div_pow]
      field_simp
    calc _ = (Ideal.absNorm J : ℝ) * 2 ^ nrRealPlaces K *
          (2 ^ nrComplexPlaces K * √|(discr K : ℝ)|) *
            ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K) := by ring
      _ = (Ideal.absNorm J : ℝ) * 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
          bound K := by rw [e1, ← e2]; ring
      _ ≤ (Ideal.absNorm J : ℝ) * 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
          (E * F) := by gcongr
      _ = _ := by ring
  -- Minkowski's theorem for compact bodies.
  let L := (Submodule.span ℤ (range (mixedEmbedding.fractionalIdealLatticeBasis K I))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (mixedEmbedding.fractionalIdealLatticeBasis K I) volume
  have : Countable L := by
    change Countable (Submodule.span ℤ (range (mixedEmbedding.fractionalIdealLatticeBasis K I)))
    infer_instance
  have : DiscreteTopology L := by
    change DiscreteTopology
      (Submodule.span ℤ (range (mixedEmbedding.fractionalIdealLatticeBasis K I)))
    infer_instance
  obtain ⟨⟨y, hy⟩, hy0, hyB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    fund (body_symm f) (body_convex f) (body_compact f) vol
  obtain ⟨x, hx, rfl⟩ := (mixedEmbedding.mem_span_fractionalIdealLatticeBasis K I).1 hy
  obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx
  have hr0 : algebraMap (𝓞 K) K r ≠ 0 := by
    intro h
    exact hy0 (Subtype.ext (by simp [h]))
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨algebraMap (𝓞 K) K r / m, div_ne_zero hr0 hmK, fun v => ?_, fun v => ?_⟩
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have h := mem_body f _ hyB v
    have hv : v (m : K) = m := by
      rw [← norm_embedding_eq, map_natCast, Complex.norm_natCast]
    rw [norm_coe_inf, map_div₀, hv, div_le_iff₀ mpos, mul_comm]
    exact h
  · have h := (hmem r).1 hr v
    have mne : ((m : K) : v.adicCompletion K) ≠ 0 :=
      (map_ne_zero (FinitePlace.embedding v)).2 hmK
    have e : ((algebraMap (𝓞 K) K r / m : K) : v.adicCompletion K) =
      ((r : K) : v.adicCompletion K) / ((m : K) : v.adicCompletion K) :=
      map_div₀ (FinitePlace.embedding v) _ _
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 mne), mul_comm, ← norm_mul]
    exact h

end Arche.Lessons.Adeles.Minkowski
