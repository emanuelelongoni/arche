import Arche.Lessons.DedekindZeta.Euler
import Arche.Lessons.DedekindZeta.Count
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The class number formula (`nt.dedekind-zeta.class-number-formula`). -/

namespace Arche.Lessons.DedekindZeta.ClassNumberFormula

open MeasureTheory Filter Topology Module NumberField NumberField.InfinitePlace
  NumberField.Units Ideal Set

open scoped nonZeroDivisors Real

variable (K : Type*) [Field K] [NumberField K]

/-- `A(x)`, the number of the nonzero ideals with norm at most `x`. -/
noncomputable def A (x : ℝ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}

/-- The right side of the formula. -/
noncomputable def kappa : ℝ :=
  2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * classNumber K * regulator K /
    (torsionOrder K * √|(discr K : ℝ)|)

/-- All factors in `κ` are positive. -/
theorem kappa_pos : 0 < kappa K := by
  have h1 : (0 : ℝ) < classNumber K := Nat.cast_pos.2 (classNumber_pos K)
  have h2 := regulator_pos K
  have h3 : (0 : ℝ) < torsionOrder K := Nat.cast_pos.2 (torsionOrder_pos K)
  have h4 : 0 < √|(discr K : ℝ)| :=
    Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))
  unfold kappa
  positivity

theorem finite_le (x : ℝ) :
    {I : (Ideal (𝓞 K))⁰ | (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊x⌋₊).subset fun _ h ↦ Nat.le_floor h

theorem A_nonneg (x : ℝ) : 0 ≤ A K x := Nat.cast_nonneg _

theorem A_mono : Monotone (A K) := fun x y h ↦ by
  have h1 : {I : (Ideal (𝓞 K))⁰ | (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} ⊆
      {I | (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y} := fun _ hI ↦ le_trans hI h
  exact Nat.cast_le.2 (Nat.card_mono (finite_le K y) h1)

theorem countable_ideals : Countable (Ideal (𝓞 K))⁰ := by
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion fun n : ℕ ↦ (finite_le K n).countable).mono fun I _ ↦ ?_
  exact Set.mem_iUnion.2 ⟨absNorm (I : Ideal (𝓞 K)), le_refl (absNorm (I : Ideal (𝓞 K)) : ℝ)⟩

/-- The average of the coefficients, from the count of the ideals. -/
theorem A_div : Tendsto (fun x ↦ A K x / x) atTop (𝓝 (kappa K)) := (Count.count K).2

/-- For every `η > 0` the difference `A(x) - κx` is at most `D + ηx`. -/
theorem A_bound {η : ℝ} (hη : 0 < η) :
    ∃ D, 0 ≤ D ∧ ∀ x, 1 ≤ x → |A K x - kappa K * x| ≤ D + η * x := by
  have hκ := kappa_pos K
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (A_div K)) η hη)
  let Y := max X 1
  refine ⟨A K Y + kappa K * Y, by have := A_nonneg K Y; positivity, fun x hx ↦ ?_⟩
  have hY : 0 < Y := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hx0 : 0 < x := by linarith
  have hD : 0 ≤ A K Y + kappa K * Y := by have := A_nonneg K Y; positivity
  rcases le_total Y x with h | h
  · have h1 := (hX x ((le_max_left _ _).trans h)).le
    rw [Real.dist_eq] at h1
    have h2 : A K x - kappa K * x = (A K x / x - kappa K) * x := by field_simp
    rw [h2, abs_mul, abs_of_pos hx0]
    nlinarith [mul_le_mul_of_nonneg_right h1 hx0.le]
  · have h1 := A_mono K h
    have h2 := mul_le_mul_of_nonneg_left h hκ.le
    have h3 := A_nonneg K x
    have h4 : 0 ≤ kappa K * x := by positivity
    have h5 : 0 ≤ η * x := by positivity
    have h6 := A_nonneg K Y
    rw [abs_le]; constructor <;> nlinarith

/-! ### Step 1. The integral -/

/-- `N(I)⁻ˢ / s = ∫_{N(I)}^∞ x^{-s-1} dx`, written on `(1, ∞)`. -/
theorem piece {s : ℝ} (hs : 1 < s) (I : (Ideal (𝓞 K))⁰) :
    IntegrableOn ((Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)).indicator fun x ↦ x ^ (-s - 1)) (Ioi 1) ∧
    ∫ x in Ioi (1 : ℝ), (Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)).indicator (fun x ↦ x ^ (-s - 1)) x =
      Euler.realTerm K s I / s := by
  have hN : (1 : ℝ) ≤ absNorm (I : Ideal (𝓞 K)) := by exact_mod_cast Euler.norm_pos I
  have hN0 : (0 : ℝ) < absNorm (I : Ideal (𝓞 K)) := by linarith
  have hsub : Ioi (1 : ℝ) ∩ Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ) =
      Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ) :=
    inter_eq_right.2 (Ioi_subset_Ioi hN)
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, hsub]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hN0
  · rw [setIntegral_indicator measurableSet_Ioi, hsub,
      integral_Ioi_rpow_of_lt (by linarith) hN0]
    change _ = (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) / s
    rw [show -s - 1 + 1 = -s by ring, div_neg, neg_div, neg_neg]

theorem sum_pieces (s x : ℝ) (hx : ∀ n : ℕ, x ≠ n) :
    ∑' I : (Ideal (𝓞 K))⁰,
      (Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)).indicator (fun x ↦ x ^ (-s - 1)) x =
      A K x * x ^ (-s - 1) := by
  have h (I : (Ideal (𝓞 K))⁰) :
      (Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)).indicator (fun x ↦ x ^ (-s - 1)) x =
      {I : (Ideal (𝓞 K))⁰ | (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}.indicator
        (fun _ ↦ x ^ (-s - 1)) I := by
    by_cases hI : (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x
    · rw [indicator_of_mem (mem_Ioi.2 (lt_of_le_of_ne hI (hx _).symm)), indicator_of_mem hI]
    · rw [indicator_of_notMem (fun h ↦ hI (le_of_lt h)), indicator_of_notMem hI]
  simp_rw [h]
  rw [← tsum_subtype, tsum_const, nsmul_eq_mul]
  rfl

/-- `ζ_K(s) = s ∫_1^∞ A(x) x^{-s-1} dx`. Sum and integral are exchanged; the terms are
nonnegative. -/
theorem integral_form {s : ℝ} (hs : 1 < s) :
    ∑' I, Euler.realTerm K s I = s * ∫ x in Ioi (1 : ℝ), A K x * x ^ (-s - 1) := by
  have hs0 : s ≠ 0 := by linarith
  have hnorm (I : (Ideal (𝓞 K))⁰) : ∫ x in Ioi (1 : ℝ),
      ‖(Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)).indicator (fun x ↦ x ^ (-s - 1)) x‖ =
      Euler.realTerm K s I / s := by
    rw [← (piece K hs I).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    refine Real.norm_of_nonneg ?_
    by_cases h : x ∈ Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)
    · rw [indicator_of_mem h]; exact Real.rpow_nonneg (by linarith [mem_Ioi.1 hx]) _
    · rw [indicator_of_notMem h]
  have := countable_ideals K
  have hsum := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (1 : ℝ)))
    (F := fun (I : (Ideal (𝓞 K))⁰) x ↦
      (Ioi (absNorm (I : Ideal (𝓞 K)) : ℝ)).indicator (fun x ↦ x ^ (-s - 1)) x)
    (fun I ↦ (piece K hs I).1) (by
      simp_rw [hnorm]; exact (Euler.summable_real K hs).div_const s)
  have h1 := hsum.tsum_eq
  simp_rw [(piece K hs _).2] at h1
  rw [tsum_div_const, div_eq_iff hs0] at h1
  rw [h1, mul_comm]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  have : ∀ᵐ x : ℝ, x ∉ range (fun n : ℕ ↦ (n : ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 ((countable_range _).measure_zero volume)
  filter_upwards [this] with x hx
  exact sum_pieces K s x fun n h ↦ hx ⟨n, h.symm⟩

/-! ### Step 2. The limit -/

/-- `(s-1)ζ_K(s) - κs = (s-1) s ∫_1^∞ (A(x) - κx) x^{-s-1} dx` is at most
`(s-1)sD + sη` in absolute value. -/
theorem error {η D : ℝ} (hbound : ∀ x, 1 ≤ x → |A K x - kappa K * x| ≤ D + η * x) (hD : 0 ≤ D)
    {s : ℝ} (hs : 1 < s) :
    |(s - 1) * ∑' I, Euler.realTerm K s I - kappa K * s| ≤ (s - 1) * s * D + s * η := by
  have hs1 : 0 < s - 1 := by linarith
  have i1 : IntegrableOn (fun x : ℝ ↦ x ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have i2 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have v1 : ∫ x in Ioi (1 : ℝ), x ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow, neg_div, ← div_neg]
    congr 1; ring
  have v2 : ∫ x in Ioi (1 : ℝ), x ^ (-2 : ℝ) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
  have hx1 {x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) : x * x ^ (-s - 1) = x ^ (-s) := by
    have h0 : (0 : ℝ) < x := by linarith [mem_Ioi.1 hx]
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add h0]; congr 1; ring
  have hle : ∀ x ∈ Ioi (1 : ℝ), ‖(A K x - kappa K * x) * x ^ (-s - 1)‖ ≤
      D * x ^ (-2 : ℝ) + η * x ^ (-s) := by
    intro x hx
    have hx' : (1 : ℝ) < x := hx
    have h0 : 0 ≤ x ^ (-s - 1) := Real.rpow_nonneg (by linarith) _
    have h1 : x ^ (-s - 1) ≤ x ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0, ← hx1 hx]
    calc |A K x - kappa K * x| * x ^ (-s - 1) ≤ (D + η * x) * x ^ (-s - 1) :=
          mul_le_mul_of_nonneg_right (hbound x hx'.le) h0
      _ = D * x ^ (-s - 1) + η * (x * x ^ (-s - 1)) := by ring
      _ ≤ _ := by gcongr
  have ibound : IntegrableOn (fun x : ℝ ↦ D * x ^ (-2 : ℝ) + η * x ^ (-s)) (Ioi 1) :=
    (i2.const_mul D).add (i1.const_mul η)
  have hmeas : Measurable fun x : ℝ ↦ (A K x - kappa K * x) * x ^ (-s - 1) :=
    ((A_mono K).measurable.sub (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const _)
  have iE : IntegrableOn (fun x : ℝ ↦ (A K x - kappa K * x) * x ^ (-s - 1)) (Ioi 1) :=
    Integrable.mono' ibound hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hle))
  have hE : |∫ x in Ioi (1 : ℝ), (A K x - kappa K * x) * x ^ (-s - 1)| ≤ D + η / (s - 1) := by
    refine (norm_integral_le_of_norm_le ibound
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hle))).trans_eq ?_
    rw [integral_add (i2.const_mul D) (i1.const_mul η), integral_const_mul, integral_const_mul,
      v1, v2]
    ring
  have hsplit : ∫ x in Ioi (1 : ℝ), A K x * x ^ (-s - 1) =
      (∫ x in Ioi (1 : ℝ), (A K x - kappa K * x) * x ^ (-s - 1)) + kappa K * (1 / (s - 1)) := by
    rw [← v1, ← integral_const_mul, ← integral_add iE (i1.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [← hx1 hx]; ring
  have key : (s - 1) * ∑' I, Euler.realTerm K s I - kappa K * s =
      (s - 1) * s * ∫ x in Ioi (1 : ℝ), (A K x - kappa K * x) * x ^ (-s - 1) := by
    rw [integral_form K hs, hsplit]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : 0 < (s - 1) * s)]
  calc (s - 1) * s * _ ≤ (s - 1) * s * (D + η / (s - 1)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (s - 1) * s * D + s * η := by field_simp

theorem limit : Tendsto (fun s : ℝ ↦ (s - 1) * ∑' I, Euler.realTerm K s I) (𝓝[>] 1)
    (𝓝 (kappa K)) := by
  have h0 : Tendsto (fun s : ℝ ↦ (s - 1) * ∑' I, Euler.realTerm K s I - kappa K * s) (𝓝[>] 1)
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨D, hD, hbound⟩ := A_bound K (half_pos hε)
    have hc : Tendsto (fun s : ℝ ↦ (s - 1) * s * D + s * (ε / 2)) (𝓝[>] 1) (𝓝 (ε / 2)) := by
      have : Continuous fun s : ℝ ↦ (s - 1) * s * D + s * (ε / 2) := by fun_prop
      have h := this.tendsto 1
      simp only [sub_self, zero_mul, zero_add, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds (half_lt_self hε))]
      with s hs hs'
    rw [Real.dist_eq, sub_zero]
    exact (error K hbound hD hs).trans_lt hs'
  have h1 : Tendsto (fun s : ℝ ↦ kappa K * s) (𝓝[>] 1) (𝓝 (kappa K)) := by
    have : Continuous fun s : ℝ ↦ kappa K * s := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa using h0.add h1

/-- `nt.dedekind-zeta.class-number-formula.proof`. For real `s → 1`, `s > 1`, the product
`(s-1)ζ_K(s)` tends to `κ`; this number is positive, and `ζ_K(s) → ∞`. -/
theorem classNumberFormula :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 ((2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * classNumber K * regulator K /
        (torsionOrder K * √|(discr K : ℝ)|) : ℝ) : ℂ)) ∧
    0 < 2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * classNumber K * regulator K /
        (torsionOrder K * √|(discr K : ℝ)|) ∧
    (∀ s : ℝ, 1 < s → (dedekindZeta K s).im = 0) ∧
    Tendsto (fun s : ℝ ↦ (dedekindZeta K s).re) (𝓝[>] 1) atTop := by
  refine ⟨?_, kappa_pos K, fun s hs ↦ by rw [Euler.zeta_real K hs, Complex.ofReal_im], ?_⟩
  · refine ((Complex.continuous_ofReal.tendsto _).comp (limit K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Euler.zeta_real K hs]
    simp
  · have h1 : Tendsto (fun s : ℝ ↦ (s - 1)⁻¹) (𝓝[>] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Continuous fun s : ℝ ↦ s - 1 := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (mem_Ioi.1 hs)
    refine (h1.atTop_mul_pos (kappa_pos K) (limit K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h0 : s - 1 ≠ 0 := (sub_pos.2 (mem_Ioi.1 hs)).ne'
    rw [Euler.zeta_real K hs, Complex.ofReal_re, inv_mul_cancel_left₀ h0]

end Arche.Lessons.DedekindZeta.ClassNumberFormula
