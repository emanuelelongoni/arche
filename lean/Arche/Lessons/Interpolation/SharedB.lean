import Arche.Lessons.LebesgueMeasure.Maximal

/-!
The maximal function on real space for functions with values in `[0,∞]`, the theorem of
Marcinkiewicz for the exponents one and infinity, and the potential.
-/

open MeasureTheory Measure Filter Set Metric
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.SharedB

/-- Real space of dimension `n` with the Lebesgue measure. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Interpolation

/-- The power of a number in `[0,∞]` as an integral over the levels below it. -/
lemma power_levels (a : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), (if .ofReal t < a then .ofReal (s * t ^ (s - 1)) else 0) = a ^ s := by
  have fin (b : ℝ) (hb : 0 ≤ b) :
      ∫⁻ t in Ioc 0 b, ENNReal.ofReal (s * t ^ (s - 1)) = .ofReal b ^ s := by
    have ii : IntervalIntegrable (fun t : ℝ => s * t ^ (s - 1)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp ii)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        mul_nonneg hs.le (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      integral_rpow (.inl (by linarith)), ENNReal.ofReal_rpow_of_nonneg hb hs.le]
    congr 1
    rw [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]; field_simp
  induction a with
  | top =>
    rw [ENNReal.top_rpow_of_pos hs]
    simp only [ENNReal.ofReal_lt_top, ite_true]
    refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
    have h := fin ((c : ℝ) ^ (1 / s)) (by positivity)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le, ← Real.rpow_mul c.coe_nonneg,
      one_div_mul_cancel hs.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal] at h
    rw [← h]
    exact lintegral_mono_set fun t ht => ht.1
  | coe b =>
    have h := fin b b.coe_nonneg
    rw [ENNReal.ofReal_coe_nnreal] at h
    rw [← h, ← restrict_Ioo_eq_restrict_Ioc, show Ioo (0 : ℝ) b = Iio (b : ℝ) ∩ Ioi 0 by
      ext; simp [and_comm], ← restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have e : ENNReal.ofReal t < b ↔ t < b := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]
    simp only [e, indicator, mem_Iio]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- ana.sobolev.marcinkiewicz in the case of the exponents one and infinity, with the constant of
its proof, for operators on functions with values in `[0,∞]`. The function is cut at the height
`t / 2`, and the bounded part does not contribute. -/
theorem marcinkiewicz [SigmaFinite μ] [SigmaFinite ν] (T : (X → ℝ≥0∞) → Y → ℝ≥0∞) {A : ℝ}
    (hA : 0 ≤ A) (mT : ∀ f, Measurable f → Measurable (T f))
    (sub : ∀ f g, Measurable f → Measurable g → ∀ᵐ y ∂ν, T (f + g) y ≤ T f y + T g y)
    (weak : ∀ f, Measurable f → ∀ t : ℝ, 0 < t →
      ν {y | .ofReal t < T f y} ≤ .ofReal A * ((∫⁻ x, f x ∂μ) / .ofReal t))
    (strong : ∀ f, Measurable f → ∀ c : ℝ, (∀ᵐ x ∂μ, f x ≤ .ofReal c) →
      ∀ᵐ y ∂ν, T f y ≤ .ofReal c)
    {r : ℝ} (hr : 1 < r) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, T f y ^ r ∂ν ≤ .ofReal (A * 2 ^ r * r / (r - 1)) * ∫⁻ x, f x ^ r ∂μ := by
  have r0 : 0 < r := by linarith
  have s0 : 0 < r - 1 := by linarith
  -- one level
  have level (t : ℝ) (ht : 0 < t) : ν {y | .ofReal t < T f y} ≤
      .ofReal A * ((∫⁻ x, (if .ofReal (t / 2) < f x then f x else 0) ∂μ) / .ofReal (t / 2)) := by
    let g := fun x => if ENNReal.ofReal (t / 2) < f x then f x else 0
    let h := fun x => if ENNReal.ofReal (t / 2) < f x then 0 else f x
    have ms : MeasurableSet {x | ENNReal.ofReal (t / 2) < f x} :=
      measurableSet_lt measurable_const hf
    have mg : Measurable g := Measurable.ite ms hf measurable_const
    have mh : Measurable h := Measurable.ite ms measurable_const hf
    have e : f = g + h := by
      ext x; simp only [g, h, Pi.add_apply]; split_ifs <;> simp
    have small := strong h mh (t / 2) (.of_forall fun x => by
      simp only [h]; split_ifs with hx
      · exact zero_le
      · exact not_lt.mp hx)
    refine le_trans (measure_mono_ae ?_) (weak g mg (t / 2) (by positivity))
    filter_upwards [sub g h mg mh, small] with y h1 h2 h3
    have h3 : ENNReal.ofReal t < T f y := h3
    rw [← e] at h1
    change ENNReal.ofReal (t / 2) < T g y
    by_contra! h4
    have := h1.trans (add_le_add h4 h2)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
    exact absurd h3 this.not_gt
  let w := fun t : ℝ => ENNReal.ofReal (r * t ^ (r - 1))
  have mw : Measurable w := ((measurable_id.pow_const _).const_mul r).ennreal_ofReal
  have m1 : Measurable fun z : Y × ℝ => if ENNReal.ofReal z.2 < T f z.1 then w z.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd.ennreal_ofReal
      ((mT f hf).comp measurable_fst)) (mw.comp measurable_snd) measurable_const
  have m2 : Measurable fun z : ℝ × X => if ENNReal.ofReal (z.1 / 2) < f z.2 then f z.2 else 0 :=
    Measurable.ite (measurableSet_lt (measurable_fst.div_const 2).ennreal_ofReal
      (hf.comp measurable_snd)) (hf.comp measurable_snd) measurable_const
  let v := fun t : ℝ => ENNReal.ofReal (2 * A * r / (r - 1) * ((r - 1) * t ^ (r - 1 - 1)))
  have mv : Measurable v :=
    (((measurable_id.pow_const _).const_mul (r - 1)).const_mul _).ennreal_ofReal
  calc ∫⁻ y, T f y ^ r ∂ν
      = ∫⁻ y, ∫⁻ t in Ioi (0 : ℝ), (if .ofReal t < T f y then w t else 0) ∂volume ∂ν := by
        simp only [w, power_levels _ r0]
    _ = ∫⁻ t in Ioi (0 : ℝ), w t * ν {y | .ofReal t < T f y} := by
      rw [lintegral_lintegral_swap m1.aemeasurable]
      refine lintegral_congr fun t => ?_
      have ms : MeasurableSet {y | ENNReal.ofReal t < T f y} :=
        measurableSet_lt measurable_const (mT f hf)
      rw [← setLIntegral_const, ← lintegral_indicator ms]
      simp only [indicator, mem_ofPred_eq]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, v t * (if .ofReal (t / 2) < f x then f x else 0) ∂μ := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht : 0 < t := ht
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (level t ht) _).trans_eq ?_
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
        mul_comm (∫⁻ _, _ ∂μ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Real.rpow_sub_one ht.ne' (r - 1)]
      field_simp
    _ = ∫⁻ x, f x * (.ofReal (2 * A * r / (r - 1)) * (2 * f x) ^ (r - 1)) ∂μ := by
      rw [lintegral_lintegral_swap ((mv.comp measurable_fst).mul m2).aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [← power_levels _ s0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul]
      · refine lintegral_congr fun t => ?_
        have e : ENNReal.ofReal (t / 2) < f x ↔ ENNReal.ofReal t < 2 * f x := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
            ENNReal.div_lt_iff (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
        simp only [e, v]
        split_ifs
        · rw [ENNReal.ofReal_mul (by positivity), mul_comm]
        · simp
      · exact (Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
          ((measurable_id.pow_const _).const_mul _).ennreal_ofReal measurable_const).const_mul _
    _ = _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      have e : f x ^ r = f x * f x ^ (r - 1) := by
        conv_rhs => rw [← ENNReal.rpow_one (f x), ← ENNReal.rpow_mul, one_mul,
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one s0.le]
        congr 1; ring
      rw [e, ENNReal.mul_rpow_of_nonneg _ _ s0.le, ← ENNReal.ofReal_ofNat 2,
        ENNReal.ofReal_rpow_of_pos two_pos, show A * 2 ^ r * r / (r - 1) =
          2 * A * r / (r - 1) * 2 ^ (r - 1) by rw [Real.rpow_sub_one two_ne_zero]; ring,
        ENNReal.ofReal_mul (p := 2 * A * r / (r - 1)) (by positivity)]
      ring

end Interpolation

variable {n : ℕ} {f g : Space n → ℝ≥0∞}

/-- The maximal function with averages over the open balls around the point. -/
def maxi (f : Space n → ℝ≥0∞) (x : Space n) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, (∫⁻ y in ball x r, f y) / volume (ball x r)

lemma maxi_eq (f : Space n → ℝ≥0∞) :
    maxi f = LebesgueMeasure.Maximal.maximal volume (volume.withDensity f) := by
  ext x
  simp only [maxi, LebesgueMeasure.Maximal.maximal, withDensity_apply _ measurableSet_ball]

lemma lt_maxi {t : ℝ≥0∞} {x : Space n} : t < maxi f x ↔
    ∃ r : ℝ, 0 < r ∧ t * volume (ball x r) < ∫⁻ y in ball x r, f y := by
  rw [maxi_eq, LebesgueMeasure.Maximal.big_iff]
  simp only [withDensity_apply _ measurableSet_ball]

lemma level_open (f : Space n → ℝ≥0∞) (t : ℝ≥0∞) : IsOpen {x | t < maxi f x} := by
  by_cases ht : t = ∞
  · simp [ht]
  · rw [maxi_eq]; exact LebesgueMeasure.Maximal.level_open _ _ ht

lemma maxi_measurable (f : Space n → ℝ≥0∞) : Measurable (maxi f) :=
  measurable_of_Ioi fun t => (level_open f t).measurableSet

lemma ball_pos (x : Space n) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ 0 :=
  (measure_ball_pos volume x hr).ne'

lemma ball_top (x : Space n) (r : ℝ) : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne

/-- The integral over a ball is at most its volume times the maximal function. -/
lemma ball_le (f : Space n → ℝ≥0∞) (x : Space n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, f y ≤ volume (ball x r) * maxi f x := by
  rw [mul_comm, ← ENNReal.div_le_iff (ball_pos x hr) (ball_top x r)]
  exact le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) => (∫⁻ y in ball x r, f y) / volume (ball x r)) r hr

lemma maxi_le {c : ℝ≥0∞} {x : Space n}
    (h : ∀ r : ℝ, 0 < r → ∫⁻ y in ball x r, f y ≤ c * volume (ball x r)) : maxi f x ≤ c :=
  iSup₂_le fun r hr => ENNReal.div_le_of_le_mul (h r hr)

lemma maxi_add (hf : Measurable f) (x : Space n) : maxi (f + g) x ≤ maxi f x + maxi g x := by
  refine maxi_le fun r hr => ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_left hf, mul_comm, mul_add]
  exact add_le_add (ball_le f x hr) (ball_le g x hr)

lemma maxi_mono (h : ∀ x, f x ≤ g x) (x : Space n) : maxi f x ≤ maxi g x := by
  refine maxi_le fun r hr => (lintegral_mono h).trans ?_
  rw [mul_comm]; exact ball_le g x hr

lemma maxi_bound {c : ℝ≥0∞} (h : ∀ᵐ x, f x ≤ c) (x : Space n) : maxi f x ≤ c := by
  refine maxi_le fun r _ => ?_
  rw [← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae h)

lemma maxi_one (x : Space n) : maxi (fun _ => 1) x = 1 := by
  refine le_antisymm (maxi_bound (.of_forall fun _ => le_rfl) x) ?_
  have := ball_le (fun _ => (1 : ℝ≥0∞)) x one_pos
  rw [setLIntegral_const, one_mul] at this
  conv_lhs at this => rw [← mul_one (volume _)]
  exact (ENNReal.mul_le_mul_iff_right (ball_pos x one_pos) (ball_top x 1)).mp this

/-- If the function is not zero almost everywhere, the maximal function is positive everywhere. -/
lemma maxi_pos (hf : Measurable f) (h : ¬ f =ᵐ[volume] 0) (x : Space n) : 0 < maxi f x := by
  by_contra! h0
  apply h
  have z (k : ℕ) : ∫⁻ y in ball x (k + 1), f y = 0 := by
    have := ball_le f x (r := k + 1) (by positivity)
    rwa [le_antisymm h0 zero_le, mul_zero, nonpos_iff_eq_zero] at this
  have cover : ⋃ k : ℕ, ball x ((k : ℝ) + 1) = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (dist y x)
    exact ⟨k, mem_ball.mpr (by linarith)⟩
  have : ∫⁻ y in ⋃ k : ℕ, ball x ((k : ℝ) + 1), f y = 0 :=
    le_antisymm ((lintegral_iUnion_le _ _).trans_eq (by simp [z])) zero_le
  rw [cover, setLIntegral_univ] at this
  exact (lintegral_eq_zero_iff hf).mp this

/-- ana.lebesgue.maximal: the weak bound with the constant `3 ^ n`. -/
lemma maxi_weak (f : Space n → ℝ≥0∞) {t : ℝ≥0∞} (h0 : t ≠ 0) (ht : t ≠ ∞) :
    volume {x | t < maxi f x} ≤ .ofReal (3 ^ n) * ((∫⁻ x, f x) / t) := by
  have := LebesgueMeasure.Maximal.weak (E := Space n) volume (volume.withDensity f) h0 ht
  rwa [← maxi_eq, withDensity_apply _ .univ, setLIntegral_univ, LebesgueMeasure.Maximal.factor,
    finrank_euclideanSpace_fin] at this

/-- ana.sobolev.marcinkiewicz (b): the bound of the maximal function in `L ^ r`. -/
theorem maxi_strong {r : ℝ} (hr : 1 < r) (hf : Measurable f) :
    ∫⁻ x, maxi f x ^ r ≤ .ofReal (3 ^ n * 2 ^ r * r / (r - 1)) * ∫⁻ x, f x ^ r :=
  marcinkiewicz maxi (by positivity) (fun f _ => maxi_measurable f)
    (fun _ _ hf _ => .of_forall fun x => maxi_add hf x)
    (fun f _ _ ht => maxi_weak f (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top)
    (fun _ _ _ h => .of_forall fun x => maxi_bound h x) hr hf

/-- The potential of the text. -/
def potential (α : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, f y / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)

/-- The potential of the absolute value, with values in `[0,∞]`. -/
def size (α : ℝ) (f : Space n → ℂ) (x : Space n) : ℝ≥0∞ :=
  ∫⁻ y, ‖f y‖ₑ * .ofReal (‖x - y‖ ^ (α - n))

lemma term_eNorm (α : ℝ) (f : Space n → ℂ) (x y : Space n) :
    ‖f y / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)‖ₑ = ‖f y‖ₑ * .ofReal (‖x - y‖ ^ (α - n)) := by
  rw [div_eq_mul_inv, eNorm_mul, ← Complex.ofReal_inv, ← Real.rpow_neg (norm_nonneg _), neg_sub,
    ← ofReal_norm (((‖x - y‖ ^ (α - n) : ℝ) : ℂ)), Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma potential_le (α : ℝ) (f : Space n → ℂ) (x : Space n) : ‖potential α f x‖ₑ ≤ size α f x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp only [term_eNorm]; rfl

lemma kernel_measurable (α : ℝ) :
    Measurable fun z : Space n × Space n => ‖z.1 - z.2‖ ^ α :=
  (measurable_fst.sub measurable_snd).norm.pow_const _

lemma integrable_of_size {α : ℝ} {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {x : Space n} (h : size α f x < ∞) :
    Integrable fun y => f y / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact hf.mul (Complex.measurable_ofReal.comp
      ((kernel_measurable _).comp measurable_prodMk_left)).inv.aestronglyMeasurable
  · simp only [HasFiniteIntegral, term_eNorm]; exact h

lemma size_measurable {α : ℝ} {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEMeasurable (size α f) volume := by
  have : AEMeasurable (fun z : Space n × Space n => ‖f z.2‖ₑ * .ofReal (‖z.1 - z.2‖ ^ (α - n)))
      (volume.prod volume) :=
    hf.comp_snd.eNorm.mul (kernel_measurable _).ennreal_ofReal.aemeasurable
  exact this.lintegral_prod_right'

lemma potential_measurable {α : ℝ} {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (potential α f) volume := by
  have : AEStronglyMeasurable (fun z : Space n × Space n =>
      f z.2 / ((‖z.1 - z.2‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)) (volume.prod volume) := by
    simp only [div_eq_mul_inv]
    exact hf.comp_snd.mul
      (Complex.measurable_ofReal.comp (kernel_measurable _)).inv.aestronglyMeasurable
  exact this.integral_prod_right'

end Arche.Lessons.Interpolation.SharedB
