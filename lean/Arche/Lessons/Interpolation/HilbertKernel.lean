import Arche.Lessons.Interpolation.SchurTest
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.HilbertKernel

/-- The Lebesgue measure on the half-line. -/
def half : Measure ℝ := volume.restrict (Ioi 0)

/-- The operator with the kernel `1 / (x + y)`. -/
def T (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, f y / ((x + y : ℝ) : ℂ) ∂half

/-- Step 1. The integral with the weight, by the substitution `y = x s ^ 2`. -/
lemma one {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Ioi (0 : ℝ), .ofReal (y ^ (-(1 / 2) : ℝ) / (x + y)) =
      .ofReal (Real.pi * x ^ (-(1 / 2) : ℝ)) := by
  let g := fun s : ℝ => x * s ^ 2
  have im : g '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩
      have : 0 < s := hs
      exact mem_Ioi.mpr (by positivity)
    · intro hy
      have hy : 0 < y := hy
      refine ⟨√(y / x), Real.sqrt_pos.mpr (by positivity), ?_⟩
      simp only [g]
      rw [Real.sq_sqrt (by positivity)]; field_simp
  have inj : InjOn g (Ioi 0) := by
    intro s hs t ht h
    have hs : 0 < s := hs
    have ht : 0 < t := ht
    exact (pow_left_inj₀ hs.le ht.le two_ne_zero).mp (mul_left_cancel₀ hx.ne' h)
  have der (s : ℝ) (_ : s ∈ Ioi (0 : ℝ)) : HasDerivWithinAt g (x * (2 * s)) (Ioi 0) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul x).hasDerivWithinAt
  conv_lhs => rw [← im]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi der inj]
  have e : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal |x * (2 * s)| *
      .ofReal (g s ^ (-(1 / 2) : ℝ) / (x + g s)) =
      .ofReal (2 * x ^ (-(1 / 2) : ℝ) * (1 + s ^ 2)⁻¹) := by
    intro s hs
    have hs : 0 < s := hs
    have p1 : (s ^ 2) ^ (-(1 / 2) : ℝ) = s⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      norm_num [Real.rpow_neg_one]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
    congr 1
    simp only [g]
    rw [Real.mul_rpow hx.le (by positivity), p1]
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_one_add_sq.integrableOn.const_mul _)
      (.of_forall fun s => by positivity),
    integral_const_mul, integral_Ioi_inv_one_add_sq]
  congr 1
  simp; ring

/-- The weight `y ^ (-1/4)`, continued by one. -/
def weight (y : ℝ) : ℝ := if 0 < y then y ^ (-(1 / 4) : ℝ) else 1

lemma weight_pos (y : ℝ) : 0 < weight y := by
  unfold weight; split_ifs with h
  · positivity
  · norm_num

lemma weight_meas : Measurable weight :=
  Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const

lemma weight_sq {y : ℝ} (h : 0 < y) : weight y ^ (2 : ℝ) = y ^ (-(1 / 2) : ℝ) := by
  rw [weight, ite_eq_left h, ← Real.rpow_mul h.le]; norm_num

lemma condition {x : ℝ} (hx : 0 < x) :
    ∫⁻ y, .ofReal (1 / (x + y)) * .ofReal (weight y ^ (2 : ℝ)) ∂half ≤
      .ofReal (Real.pi * weight x ^ (2 : ℝ)) := by
  rw [weight_sq hx, ← one hx]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).le
  have hy : 0 < y := hy
  rw [weight_sq hy, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

instance : SigmaFinite half := by unfold half; infer_instance

lemma inside : ∀ᵐ x ∂half, 0 < x := ae_restrict_mem measurableSet_Ioi

/-- Step 2, part (a). Schur's test with the weight. -/
lemma upper {f : ℝ → ℂ} (hf : MemLp f 2 half) :
    (∀ᵐ x ∂half, Integrable (fun y => f y / ((x + y : ℝ) : ℂ)) half) ∧
      eLpNorm (T f) 2 half ≤ .ofReal Real.pi * eLpNorm f 2 half := by
  have two : ENNReal.ofReal 2 = 2 := by norm_num
  have ker {x : ℝ} (hx : 0 < x) : (fun y => ((ENNReal.ofReal (1 / (x + y))).toReal : ℂ) * f y)
      =ᵐ[half] fun y => f y / ((x + y : ℝ) : ℂ) := by
    filter_upwards [inside] with y hy
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast; ring
  have S := SchurTest.certificate (μ := half) (ν := half) (p := 2) (p' := 2)
    (K := fun z : ℝ × ℝ => .ofReal (1 / (z.1 + z.2))) (u := weight) (w := weight)
    (A := Real.pi) (B := Real.pi)
    (measurable_const.div (measurable_fst.add measurable_snd)).ennreal_ofReal
    weight_meas weight_meas weight_pos weight_pos Real.pi_pos.le Real.pi_pos.le
    (by norm_num) (by norm_num) (inside.mono fun x hx => condition hx)
    (inside.mono fun y hy => by simpa only [add_comm] using condition hy)
    (f := f) (by rwa [two])
  rw [two] at S
  refine ⟨?_, ?_⟩
  · filter_upwards [S.1, inside] with x hx h0
    exact hx.2.congr (ker h0)
  · have e : T f =ᵐ[half] fun x =>
        ∫ y, ((ENNReal.ofReal (1 / (x + y))).toReal : ℂ) * f y ∂half := by
      filter_upwards [inside] with x hx
      exact (integral_congr_ae (ker hx)).symm
    rw [eLpNorm_congr_ae e]
    refine S.2.2.trans_eq ?_
    rw [← Real.rpow_add Real.pi_pos]
    norm_num

/-- The integral `J_N`. -/
def J (N : ℝ) : ℝ≥0∞ := ∫⁻ t in Icc N⁻¹ N, .ofReal (t ^ (-(1 / 2) : ℝ) / (1 + t))

/-- The numbers `J_N` come as close to `π` as we like. -/
lemma J_large {c : ℝ≥0∞} (hc : c < .ofReal Real.pi) : ∃ N : ℝ, 1 < N ∧ c < J N := by
  let s := fun k : ℕ => Icc ((k : ℝ) + 2)⁻¹ (k + 2)
  have mono : Monotone s := by
    intro a b h
    have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    exact Icc_subset_Icc (by gcongr) (by linarith)
  have cover : ⋃ k, s k = Ioi 0 := by
    ext t; simp only [mem_iUnion, s, mem_Icc, mem_Ioi]
    constructor
    · rintro ⟨k, h, _⟩
      exact lt_of_lt_of_le (by positivity) h
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_ge (max t t⁻¹)
      have h1 := (le_max_left _ _).trans hk
      have h2 := (le_max_right _ _).trans hk
      exact ⟨k, inv_le_of_inv_le₀ ht (by linarith), by linarith⟩
  have := one (x := 1) one_pos
  rw [Real.one_rpow, mul_one, ← cover,
    setLIntegral_iUnion_of_directed _ mono.directed_le] at this
  rw [← this, lt_iSup_iff] at hc
  obtain ⟨k, hk⟩ := hc
  exact ⟨k + 2, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hk⟩

/-- The test function. -/
def cut (R y : ℝ) : ℂ := (Icc 1 R).indicator (fun y => ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) y

lemma log_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x in Icc a b, .ofReal x⁻¹ = .ofReal (Real.log b - Real.log a) := by
  have ii : IntegrableOn (fun x : ℝ => x⁻¹) (Icc a b) := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono fun x hx => ?_)
    exact (ha.trans_le hx.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal ii
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => inv_nonneg.mpr (ha.le.trans hx.1)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']

lemma half_Icc {a b : ℝ} (ha : 0 < a) : half.restrict (Icc a b) = volume.restrict (Icc a b) := by
  rw [half, restrict_restrict measurableSet_Icc]
  congr 1
  exact inter_eq_left.mpr fun x hx => ha.trans_le hx.1

lemma cut_meas (R : ℝ) : Measurable (cut R) :=
  (Complex.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Icc

lemma cut_enorm (R y : ℝ) :
    ‖cut R y‖ₑ = (Icc 1 R).indicator (fun y => ENNReal.ofReal (y ^ (-(1 / 2) : ℝ))) y := by
  unfold cut
  by_cases h : y ∈ Icc 1 R
  · have : 0 < y := one_pos.trans_le h.1
    rw [indicator_of_mem h, indicator_of_mem h, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [indicator_of_notMem h, indicator_of_notMem h, eNorm_zero]

/-- The square of the norm of the test function is `ln R`. -/
lemma cut_square {R : ℝ} (hR : 1 < R) :
    ∫⁻ y, ‖cut R y‖ₑ ^ (2 : ℝ) ∂half = .ofReal (Real.log R) := by
  have e (y : ℝ) : ‖cut R y‖ₑ ^ (2 : ℝ) = (Icc 1 R).indicator (fun y => ENNReal.ofReal y⁻¹) y := by
    rw [cut_enorm]
    by_cases h : y ∈ Icc 1 R
    · have : 0 < y := one_pos.trans_le h.1
      rw [indicator_of_mem h, indicator_of_mem h,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul this.le]
      norm_num [Real.rpow_neg_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; norm_num
  simp only [e]
  rw [lintegral_indicator measurableSet_Icc, half_Icc one_pos, log_integral one_pos hR.le,
    Real.log_one, sub_zero]

/-- The operator applied to the test function. -/
lemma T_cut {R x : ℝ} (hx : 0 < x) :
    ‖T (cut R) x‖ₑ = ∫⁻ y in Icc 1 R, .ofReal (y ^ (-(1 / 2) : ℝ) / (x + y)) := by
  have e : T (cut R) x = ((∫ y in Icc 1 R, y ^ (-(1 / 2) : ℝ) / (x + y) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← half_Icc one_pos, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [cut]
    by_cases h : y ∈ Icc 1 R
    · rw [indicator_of_mem h, indicator_of_mem h]; push_cast; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_div]
  have pos : 0 ≤ᵐ[volume.restrict (Icc 1 R)] fun y => y ^ (-(1 / 2) : ℝ) / (x + y) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_
    have : 0 < y := one_pos.trans_le hy.1
    simp only [Pi.zero_apply]
    positivity
  have ii : IntegrableOn (fun y => y ^ (-(1 / 2) : ℝ) / (x + y)) (Icc 1 R) := by
    refine ContinuousOn.integrableOn_Icc fun y hy => ?_
    have : 0 < y := one_pos.trans_le hy.1
    exact ((Real.continuousAt_rpow_const _ _ (.inl this.ne')).div
      (continuousAt_const.add continuousAt_id) (add_pos hx this).ne').continuousWithinAt
  rw [e, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg_of_ae pos),
    ofReal_integral_eq_lintegral_ofReal ii pos]

/-- The inner integral after the substitution `y = x t`. -/
lemma inner {N R x : ℝ} (hN : 1 < N) (h1 : N ≤ x) (h2 : x ≤ R / N) :
    .ofReal x⁻¹ * J N ≤ .ofReal (x ^ (-(1 / 2) : ℝ)) *
      ∫⁻ y in Icc 1 R, .ofReal (y ^ (-(1 / 2) : ℝ) / (x + y)) := by
  have N0 : 0 < N := one_pos.trans hN
  have x0 : 0 < x := N0.trans_le h1
  have sub : (fun t => x * t) '' Icc N⁻¹ N ⊆ Icc 1 R := by
    rintro _ ⟨t, ht, rfl⟩
    constructor
    · calc (1 : ℝ) = N * N⁻¹ := by field_simp
        _ ≤ x * t := mul_le_mul h1 ht.1 (by positivity) x0.le
    · calc x * t ≤ R / N * N := mul_le_mul h2 ht.2 ((by positivity : 0 ≤ N⁻¹).trans ht.1)
            (x0.le.trans h2)
        _ = R := by field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (lintegral_mono_set sub) _)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul x).hasDerivWithinAt)
    (fun a _ b _ h => mul_left_cancel₀ x0.ne' h), J,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have t0 : 0 < t := (inv_pos.mpr N0).trans_le ht.1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos x0]
  congr 1
  have p : x ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ) = x⁻¹ := by
    rw [← Real.rpow_add x0]; norm_num [Real.rpow_neg_one]
  rw [Real.mul_rpow x0.le t0.le, show x ^ (-(1 / 2) : ℝ) * (x * (x ^ (-(1 / 2) : ℝ) *
    t ^ (-(1 / 2) : ℝ) / (x + x * t))) = (x ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ)) *
    (x * t ^ (-(1 / 2) : ℝ) / (x + x * t)) by ring, p]
  field_simp

/-- The two estimates of the double integral. -/
lemma compare {C N R : ℝ} (hN : 1 < N) (hR : N ^ 2 < R)
    (hC : ∀ f : ℝ → ℂ, MemLp f 2 half →
      eLpNorm (T f) 2 half ≤ .ofReal C * eLpNorm f 2 half) :
    .ofReal (Real.log R - 2 * Real.log N) * J N ≤ .ofReal C * .ofReal (Real.log R) := by
  have N0 : 0 < N := one_pos.trans hN
  have R1 : 1 < R := (one_lt_pow₀ hN two_ne_zero).trans hR
  have L0 : 0 < Real.log R := Real.log_pos R1
  have cm := (cut_meas R).aestronglyMeasurable (μ := half)
  have two0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have twot : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have nc : eLpNorm (cut R) 2 half = .ofReal (Real.log R) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two0 twot cm]
    simp only [ENNReal.toReal_ofNat, cut_square R1]
  have mem : MemLp (cut R) 2 half := by
    rw [memLp_iff_eLpNorm_of_ne_zero two0, nc]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hT := hC _ mem
  have Tm : AEStronglyMeasurable (T (cut R)) half := by
    have : AEStronglyMeasurable (fun z : ℝ × ℝ => cut R z.2 / ((z.1 + z.2 : ℝ) : ℂ))
        (half.prod half) :=
      (((cut_meas R).comp measurable_snd).div (Complex.measurable_ofReal.comp
        (measurable_fst.add measurable_snd))).aestronglyMeasurable
    exact this.integral_prod_right'
  have upper : ∫⁻ x, ‖cut R x‖ₑ * ‖T (cut R) x‖ₑ ∂half ≤ .ofReal C * .ofReal (Real.log R) := by
    have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq half Real.HolderConjugate.two_two
      cm.eNorm Tm.eNorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two0 twot Tm] at hT
    simp only [ENNReal.toReal_ofNat] at hT
    refine cs.trans ?_
    rw [cut_square R1]
    refine (mul_le_mul_right hT _).trans_eq ?_
    rw [nc, mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  refine le_trans ?_ upper
  have hNR : N ≤ R / N := by rw [le_div_iff₀ N0]; nlinarith
  have logs : Real.log (R / N) - Real.log N = Real.log R - 2 * Real.log N := by
    rw [Real.log_div (by positivity) N0.ne']; ring
  rw [← logs, ← log_integral N0 hNR, ← lintegral_mul_const _ measurable_inv.ennreal_ofReal,
    ← half_Icc N0]
  refine le_trans (setLIntegral_mono_ae' measurableSet_Icc (.of_forall fun x hx => ?_))
    (setLIntegral_le_lintegral _ _)
  have x0 : 0 < x := N0.trans_le hx.1
  have mem : x ∈ Icc 1 R :=
    ⟨hN.le.trans hx.1, hx.2.trans (div_le_self (by positivity) hN.le)⟩
  rw [T_cut x0, cut_enorm, indicator_of_mem mem]
  exact inner hN hx.1 hx.2

/-- Step 3, part (b). -/
lemma lower {C : ℝ} (hC : ∀ f : ℝ → ℂ, MemLp f 2 half →
    eLpNorm (T f) 2 half ≤ .ofReal C * eLpNorm f 2 half) : Real.pi ≤ C := by
  by_contra! lt
  have : ENNReal.ofReal C < .ofReal Real.pi := (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr lt
  obtain ⟨N, hN, big⟩ := J_large this
  obtain ⟨d, hd, hdJ⟩ := ENNReal.lt_iff_exists_real_btwn.mp big
  rw [ENNReal.ofReal_lt_ofReal_iff'] at hdJ
  have cd := hdJ.1.1
  have d0 := hdJ.1.2
  have l0 : 0 < Real.log N := Real.log_pos hN
  let L := 2 * Real.log N + 1 + 2 * Real.log N * d / (d - C)
  have gap : 0 < d - C := by linarith
  have L1 : 2 * Real.log N < L := by
    have : 0 ≤ 2 * Real.log N * d / (d - C) := by positivity
    simp only [L]; linarith
  have hR : N ^ 2 < Real.exp L := by
    rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]; exact_mod_cast L1
  have cmp := compare hN hR hC
  rw [Real.log_exp] at cmp
  have := (mul_le_mul_right hdJ.2.le (ENNReal.ofReal (L - 2 * Real.log N))).trans cmp
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul' (by linarith),
    ENNReal.ofReal_le_ofReal_iff'] at this
  rcases this with h | h
  · have e : L * (d - C) = (2 * Real.log N + 1) * (d - C) + 2 * Real.log N * d := by
      simp only [L]; field_simp
    nlinarith
  · nlinarith [mul_pos (sub_pos.mpr L1) d0]

/-- x.ana.interpolation.hilbert-kernel.solution. Both parts: the bound with the constant `π`, and
no smaller constant is possible. -/
theorem certificate :
    (∀ f : ℝ → ℂ, MemLp f 2 half →
      (∀ᵐ x ∂half, Integrable (fun y => f y / ((x + y : ℝ) : ℂ)) half) ∧
      eLpNorm (T f) 2 half ≤ .ofReal Real.pi * eLpNorm f 2 half) ∧
    ∀ C : ℝ, (∀ f : ℝ → ℂ, MemLp f 2 half →
      eLpNorm (T f) 2 half ≤ .ofReal C * eLpNorm f 2 half) → Real.pi ≤ C :=
  ⟨fun _ hf => upper hf, fun _ hC => lower hC⟩

end Arche.Lessons.Interpolation.HilbertKernel

