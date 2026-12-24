import Arche.Lessons.HardySpaces.Arcs
import Arche.Lessons.HardySpaces.Roots

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Carleson
noncomputable section

open Arcs

/-- `S(ζ, h) = {z ∈ D : |z - ζ| < h}`. -/
def S (ζ : Circle) (h : ℝ) : Set ℂ := {z ∈ D | ‖z - ζ‖ < h}

lemma S_meas (ζ : Circle) (h : ℝ) : MeasurableSet (S ζ h) :=
  openD.measurableSet.inter
    (measurableSet_lt (f := fun z : ℂ => ‖z - ζ‖) (by fun_prop) measurable_const)

/-! ### Step 1 -/

/-- The test function, `((1 - |a|²) / (1 - conj a z)²)^(1/p)`. -/
def test (p : ℝ) (a z : ℂ) : ℂ :=
  ((1 - ‖a‖ ^ 2 : ℝ) ^ p⁻¹ : ℝ) * (1 - conj a * z) ^ ((-2 * p⁻¹ : ℝ) : ℂ)

lemma re_pos {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) : 0 < (1 - conj a * z).re := by
  have := re_le_norm (conj a * z)
  rw [norm_mul, norm_conj] at this
  have : ‖a‖ * ‖z‖ < 1 := by nlinarith [mem_D.mp ha, mem_D.mp hz, norm_nonneg a, norm_nonneg z]
  simp only [sub_re, one_re]; linarith

lemma sq_lt {a : ℂ} (ha : a ∈ D) : 0 < 1 - ‖a‖ ^ 2 := by
  nlinarith [mem_D.mp ha, norm_nonneg a]

lemma test_pow {p : ℝ} (hp : 0 < p) {a : ℂ} (ha : a ∈ D) (z : ℂ) :
    ‖test p a z‖ ^ p = (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  have q := sq_lt ha
  rw [test, norm_mul, norm_real, norm_cpow_real, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul q.le, ← Real.rpow_mul (norm_nonneg _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one,
    Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]

lemma test_diff (p : ℝ) {a : ℂ} (ha : a ∈ D) : DifferentiableOn ℂ (test p a) D := by
  refine DifferentiableOn.const_mul (DifferentiableOn.cpow_const (by fun_prop) fun z hz => ?_) _
  exact Or.inl (re_pos ha hz)

/-- On the circle of radius `r` the `p`-th power is at most the Poisson kernel of `r a`. -/
lemma test_circ {p : ℝ} (hp : 0 < p) {a : ℂ} (ha : a ∈ D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (ζ : Circle) : ‖test p a (r * ζ)‖ ^ p ≤ P (r * a) ζ := by
  rw [test_pow hp ha, P]
  have e : ‖1 - conj a * (r * ζ)‖ = ‖(ζ : ℂ) - r * a‖ := by
    have : (ζ : ℂ) - r * a = ζ * conj (1 - conj a * (r * ζ)) := by
      have u : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by rw [mul_conj, Circle.normSq_coe]; simp
      simp only [map_sub, map_one, map_mul, conj_conj, conj_ofReal]
      linear_combination ((r : ℂ) * a) * u
    rw [this, norm_mul, Circle.norm_coe, one_mul, norm_conj]
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1, mul_pow]
  have : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  nlinarith [sq_nonneg ‖a‖]

lemma test_norm {p : ℝ} (hp : 0 < p) {a : ℂ} (ha : a ∈ D) :
    hnorm (ENNReal.ofReal p) (test p a) ^ p ≤ 1 := by
  have b := hnorm_rpow (p := ENNReal.ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top
    (test_diff p ha).continuousOn
  rw [ENNReal.toReal_ofReal hp.le] at b
  rw [b]
  refine iSup₂_le fun r hr => ?_
  have hra : (r : ℂ) * a ∈ D := rmem hr (mem_D.mp ha).le
  calc ∫⁻ ζ, ‖dil (test p a) r ζ‖ₑ ^ p ∂m ≤ ∫⁻ ζ, ENNReal.ofReal (P (r * a) ζ) ∂m := by
        refine lintegral_mono fun ζ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
        exact ENNReal.ofReal_le_ofReal (test_circ hp ha hr ζ)
    _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (cont_int (cont_P hra))
          (ae_of_all _ fun ζ => (P_pos hra ζ).le), Kernel.total hra, ENNReal.ofReal_one]

/-- Condition (1) with the constant `C`. -/
def One (μ : Measure ℂ) (C : ℝ≥0) : Prop :=
  ∀ ζ : Circle, ∀ h ∈ Ioc (0 : ℝ) 2, μ (S ζ h) ≤ C * ENNReal.ofReal h

/-- The inequality in (2) and (3) with the constant `C`. -/
def Emb (μ : Measure ℂ) (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ f, MemH (ENNReal.ofReal p) f →
    ∫⁻ z in D, ‖f z‖ₑ ^ p ∂μ ≤ C * hnorm (ENNReal.ofReal p) f ^ p

lemma step1 (μ : Measure ℂ) [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) {C : ℝ≥0} (H : Emb μ p C) :
    ∃ C', One μ C' := by
  refine ⟨4 * C + (μ univ).toNNReal, fun ζ h hh => ?_⟩
  have fin : ((μ univ).toNNReal : ℝ≥0∞) = μ univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [ENNReal.coe_add, add_mul, fin]
  rcases le_or_gt h 1 with h1 | h1
  · refine le_add_of_le_of_nonneg ?_ zero_le
    let a : ℂ := (1 - h : ℝ) * ζ
    have na : ‖a‖ = 1 - h := by simp [a, abs_of_nonneg (sub_nonneg.mpr h1), -ofReal_sub]
    have ha : a ∈ D := by rw [mem_D, na]; linarith [hh.1]
    have hM : MemH (ENNReal.ofReal p) (test p a) := ⟨test_diff p ha,
      (ENNReal.rpow_lt_top_iff_of_pos hp).mp ((test_norm hp ha).trans_lt ENNReal.one_lt_top)⟩
    have low : ∀ z ∈ S ζ h, ENNReal.ofReal (1 / (4 * h)) ≤ ‖test p a z‖ₑ ^ p := by
      rintro z ⟨hz, hs⟩
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have zn := (mem_D.mp hz).le
      have k1 : ‖1 - conj (ζ : ℂ) * z‖ = ‖z - ζ‖ := by
        have : z - ζ = -(ζ * (1 - conj (ζ : ℂ) * z)) := by
          have u : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by rw [mul_conj, Circle.normSq_coe]; simp
          linear_combination (-z) * u
        rw [this, norm_neg, norm_mul, Circle.norm_coe, one_mul]
      have k2 : ‖1 - conj a * z‖ ≤ 2 * h := by
        have : 1 - conj a * z = (1 - conj (ζ : ℂ) * z) + h * (conj (ζ : ℂ) * z) := by
          simp only [a, map_mul, conj_ofReal]; push_cast; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [k1, norm_mul, norm_mul, norm_conj, Circle.norm_coe, one_mul, norm_real,
          Real.norm_of_nonneg hh.1.le]
        nlinarith [hh.1]
      have pos : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr fun e => by
        have := re_pos ha hz
        rw [e] at this; simp at this
      rw [test_pow hp ha, na]
      calc 1 / (4 * h) = h / (2 * h) ^ 2 := by have := hh.1.ne'; field_simp; ring
        _ ≤ h / ‖1 - conj a * z‖ ^ 2 := by gcongr; exact hh.1.le
        _ ≤ _ := by gcongr; nlinarith [hh.1]
    have key : ENNReal.ofReal (1 / (4 * h)) * μ (S ζ h) ≤ C := by
      calc _ = ∫⁻ _ in S ζ h, ENNReal.ofReal (1 / (4 * h)) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in S ζ h, ‖test p a z‖ₑ ^ p ∂μ := setLIntegral_mono' (S_meas ζ h) low
        _ ≤ ∫⁻ z in D, ‖test p a z‖ₑ ^ p ∂μ := lintegral_mono_set fun z hz => hz.1
        _ ≤ C * _ := H _ hM
        _ ≤ C * 1 := by gcongr; exact test_norm hp ha
        _ = C := mul_one _
    have h4 : 0 < 4 * h := by linarith [hh.1]
    calc μ (S ζ h) = ENNReal.ofReal (4 * h) * (ENNReal.ofReal (1 / (4 * h)) * μ (S ζ h)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul h4.le, mul_one_div_cancel h4.ne', ENNReal.ofReal_one,
            one_mul]
      _ ≤ ENNReal.ofReal (4 * h) * C := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.coe_mul]
          push_cast; ring
  · refine le_add_of_nonneg_of_le zero_le ?_
    calc μ (S ζ h) ≤ μ univ := measure_mono (subset_univ _)
      _ = μ univ * ENNReal.ofReal 1 := by simp
      _ ≤ _ := by gcongr

/-! ### Step 2 -/

lemma step2 (μ : Measure ℂ) {C : ℝ≥0} (H : Emb μ 2 C) {p : ℝ} (hp : 0 < p) : Emb μ p C := by
  intro f hf
  by_cases nz : ∃ z ∈ D, f z ≠ 0
  · obtain ⟨B, l, -, -, B1, eq, h2, N⟩ := Roots.root hp hf nz
    rw [← N]
    have e2 : ENNReal.ofReal 2 = 2 := by simp
    have := H _ (e2.symm ▸ h2)
    rw [e2] at this
    refine le_trans (setLIntegral_mono' openD.measurableSet fun z hz => ?_) this
    have n0 := norm_nonneg (exp (l z))
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two, Means.exp_half]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
    rw [eq z hz, norm_mul]
    exact mul_le_of_le_one_left n0 (B1 z hz)
  · push Not at nz
    rw [setLIntegral_congr_fun (g := fun _ => 0) openD.measurableSet fun z hz => by
      simp [nz z hz, hp]]
    simp

/-! ### Step 3 -/

/-- The maximal function: the supremum of the averages of `|q|` over the arcs around `ζ` and over
the circle. -/
def M (q : Circle → ℂ) (ζ : Circle) : ℝ≥0∞ :=
  (∫⁻ η, ‖q η‖ₑ ∂m) ⊔ ⨆ s ∈ Ioc (0 : ℝ) 2, (∫⁻ η in ball ζ s, ‖q η‖ₑ ∂m) / m (ball ζ s)

lemma ball_ne (ζ : Circle) {s : ℝ} (hs : 0 < s) : m (ball ζ s) ≠ 0 :=
  (isOpen_ball.measure_pos m ⟨ζ, mem_ball_self hs⟩).ne'

lemma avg (q : Circle → ℂ) (ζ : Circle) {s : ℝ} (hs : 0 < s) :
    ∫⁻ η in ball ζ s, ‖q η‖ₑ ∂m ≤ ENNReal.ofReal (s / 2) * M q ζ := by
  rcases le_or_gt s 2 with h2 | h2
  · calc _ = m (ball ζ s) * ((∫⁻ η in ball ζ s, ‖q η‖ₑ ∂m) / m (ball ζ s)) :=
          (ENNReal.mul_div_cancel (ball_ne ζ hs) (measure_ne_top _ _)).symm
      _ ≤ _ := by
          gcongr
          · exact arc_le ζ hs.le
          · exact le_sup_of_le_right (le_iSup₂ (f := fun (s : ℝ) (_ : s ∈ Ioc (0 : ℝ) 2) =>
              (∫⁻ η in ball ζ s, ‖q η‖ₑ ∂m) / m (ball ζ s)) s ⟨hs, h2⟩)
  · calc _ ≤ ∫⁻ η, ‖q η‖ₑ ∂m := setLIntegral_le_lintegral _ _
      _ ≤ 1 * M q ζ := by rw [one_mul]; exact le_sup_left
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The bounds for the kernel on the shells. -/
def c (δ : ℝ) (k : ℕ) : ℝ := if k = 0 then 2 / δ else 72 / (4 ^ k * δ)

lemma kernel {z : ℂ} (hz : z ∈ D) {ξ ζ : Circle} (hξ : z = ‖z‖ * ξ) (hd : dist ζ ξ ≤ 1 - ‖z‖)
    (η : Circle) :
    ∃ k : ℕ, η ∈ ball ζ (2 ^ k * (1 - ‖z‖)) ∧ P z η ≤ c (1 - ‖z‖) k := by
  have z1 := mem_D.mp hz
  set δ := 1 - ‖z‖ with hδ
  have d0 : 0 < δ := by linarith
  have a1 : δ ≤ ‖(η : ℂ) - z‖ := by
    have := norm_sub_norm_le (η : ℂ) z
    rwa [Circle.norm_coe] at this
  have a2 : ‖z - ξ‖ = δ := by
    have : z - ξ = -((δ : ℝ) * ξ) := by
      conv_lhs => rw [hξ]
      rw [hδ]; push_cast; ring
    rw [this, norm_neg, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg d0.le]
  have a3 : dist η ζ ≤ 3 * ‖(η : ℂ) - z‖ := by
    have t1 : dist (η : ℂ) ζ ≤ dist (η : ℂ) z + dist z (ξ : ℂ) + dist (ξ : ℂ) ζ := dist_triangle4 _ _ _ _
    have t2 : dist (ξ : ℂ) ζ ≤ δ := by rw [dist_comm]; exact hd
    rw [Complex.dist_eq (η : ℂ) z, Complex.dist_eq z ξ, a2] at t1
    change dist (η : ℂ) ζ ≤ _
    linarith
  have a4 : P z η ≤ 2 * δ / ‖(η : ℂ) - z‖ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [norm_nonneg z]
  rcases lt_or_ge (dist η ζ) δ with h | h
  · refine ⟨0, by simpa using h, a4.trans ?_⟩
    calc 2 * δ / ‖(η : ℂ) - z‖ ^ 2 ≤ 2 * δ / δ ^ 2 := by gcongr
      _ = c δ 0 := by rw [c, ite_eq_left rfl]; field_simp
  · obtain ⟨n, n1, n2⟩ := exists_nat_pow_near ((one_le_div d0).mpr h) one_lt_two
    rw [le_div_iff₀ d0] at n1
    rw [div_lt_iff₀ d0] at n2
    refine ⟨n + 1, n2, a4.trans ?_⟩
    have low : 2 ^ n * δ / 3 ≤ ‖(η : ℂ) - z‖ := by linarith
    calc 2 * δ / ‖(η : ℂ) - z‖ ^ 2 ≤ 2 * δ / (2 ^ n * δ / 3) ^ 2 := by gcongr
      _ = c δ (n + 1) := by
          rw [c, ite_eq_right (by omega), show (4 : ℝ) ^ (n + 1) = 4 * (2 ^ n) ^ 2 by
            rw [← pow_mul, mul_comm n, pow_mul, pow_succ]; norm_num; ring]
          field_simp
          ring

lemma sum_c {δ : ℝ} (d0 : 0 < δ) :
    ∑' k, ENNReal.ofReal (c δ k) * ENNReal.ofReal (2 ^ k * δ / 2) = 37 := by
  have e (k : ℕ) : ENNReal.ofReal (c δ k) * ENNReal.ofReal (2 ^ k * δ / 2) =
      ENNReal.ofReal (if k = 0 then 1 else 36 * (1 / 2) ^ k) := by
    rw [← ENNReal.ofReal_mul (by rw [c]; split_ifs <;> positivity)]
    congr 1
    rw [c]; split_ifs with h
    · rw [h]; field_simp
    · rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, one_div, inv_pow]
      field_simp; norm_num
  simp_rw [e]
  have s : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 36 * (1 / 2) ^ k) 37 := by
    rw [← hasSum_nat_add_iff' 1]
    have := (hasSum_geometric_two).mul_left (18 : ℝ)
    convert this using 1
    · ext k; rw [ite_eq_right (by omega), pow_succ]; ring
    · norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by split_ifs <;> positivity) s.summable, s.tsum_eq]
  norm_num

/-- Step 3. -/
lemma step3 {q : Circle → ℂ} (mq : Measurable q) {z : ℂ} (hz : z ∈ D) {ξ ζ : Circle}
    (hξ : z = ‖z‖ * ξ) (hd : dist ζ ξ ≤ 1 - ‖z‖) :
    ∫⁻ η, ENNReal.ofReal (P z η) * ‖q η‖ₑ ∂m ≤ 37 * M q ζ := by
  have d0 : 0 < 1 - ‖z‖ := by linarith [mem_D.mp hz]
  set δ := 1 - ‖z‖
  calc _ ≤ ∫⁻ η, ∑' k : ℕ, (ball ζ (2 ^ k * δ)).indicator
          (fun η => ENNReal.ofReal (c δ k) * ‖q η‖ₑ) η ∂m := by
        refine lintegral_mono fun η => ?_
        obtain ⟨k, k1, k2⟩ := kernel hz hξ hd η
        refine le_trans ?_ (le_tsum _ k)
        rw [indicator_of_mem k1]
        gcongr
    _ = ∑' k : ℕ, ENNReal.ofReal (c δ k) * ∫⁻ η in ball ζ (2 ^ k * δ), ‖q η‖ₑ ∂m := by
        rw [lintegral_tsum fun k => ((mq.eNorm.const_mul _).indicator
          isOpen_ball.measurableSet).aemeasurable]
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_const_mul _ mq.eNorm]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (c δ k) * ENNReal.ofReal (2 ^ k * δ / 2) * M q ζ := by
        refine tsum_le_tsum fun k => ?_
        rw [mul_assoc]
        gcongr
        exact avg q ζ (by positivity)
    _ = _ := by rw [ENNReal.tsum_mul_right, sum_c d0]

/-! ### Step 4 -/

/-- The integral over an arc of fixed length is lower semicontinuous in the centre. -/
lemma open_arc {g : Circle → ℝ≥0∞} (s : ℝ) (t : ℝ≥0∞) :
    IsOpen {ζ : Circle | t < ∫⁻ η in ball ζ s, g η ∂m} := by
  rw [Metric.isOpen_iff]
  intro ζ h
  have e : ball ζ s = ⋃ n : ℕ, ball ζ (s - 1 / (n + 1)) := by
    ext η
    simp only [mem_iUnion, mem_ball]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  have mo : Monotone fun n : ℕ => ball ζ (s - 1 / ((n : ℝ) + 1)) := fun a b ab =>
    ball_subset_ball (by gcongr)
  rw [mem_ofPred_eq, ← withDensity_apply _ isOpen_ball.measurableSet, e, mo.measure_iUnion,
    lt_iSup_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨1 / (n + 1), by positivity, fun η hη => hn.trans_le ?_⟩
  rw [withDensity_apply _ isOpen_ball.measurableSet]
  refine lintegral_mono_set (ball_subset_ball' ?_)
  rw [mem_ball, dist_comm] at hη
  linarith

lemma open_M (q : Circle → ℂ) (t : ℝ≥0∞) : IsOpen {ζ | t < M q ζ} := by
  have : {ζ | t < M q ζ} = {ζ | t < ∫⁻ η, ‖q η‖ₑ ∂m} ∪
      ⋃ s ∈ Ioc (0 : ℝ) 2, {ζ | t * ENNReal.ofReal (len s / π) < ∫⁻ η in ball ζ s, ‖q η‖ₑ ∂m} := by
    ext ζ
    simp only [M, mem_ofPred_eq, mem_union, mem_iUnion, lt_sup_iff, lt_iSup_iff]
    refine or_congr_right (exists_congr fun s => exists_congr fun hs => ?_)
    rw [← arc_meas ζ hs.1.le hs.2, ENNReal.lt_div_iff_mul_lt (Or.inl (ball_ne ζ hs.1))
      (Or.inl (measure_ne_top _ _))]
  rw [this]
  exact isOpen_const.union (isOpen_biUnion fun s _ => open_arc s _)

lemma step4 {μ : Measure ℂ} {C : ℝ≥0} (H : One μ C) {f : ℂ → ℂ} {q : Circle → ℂ} (mq : Measurable q)
    (hf : ∀ z ∈ D, ‖f z‖ₑ ≤ ∫⁻ η, ENNReal.ofReal (P z η) * ‖q η‖ₑ ∂m) (s : ℝ≥0∞) :
    μ {z ∈ D | s < ‖f z‖ₑ} ≤ ENNReal.ofReal (2 * π) * C * m {ζ | s < 37 * M q ζ} := by
  set E := {ζ | s < 37 * M q ζ}
  have oE : IsOpen E := by
    have : E = {ζ | s / 37 < M q ζ} := by
      ext ζ
      exact (mul_comm (M q ζ) 37 ▸ ENNReal.div_lt_iff (a := M q ζ) (b := 37) (c := s)
        (Or.inl (by norm_num)) (Or.inl (by norm_num))).symm
    rw [this]; exact open_M q _
  by_cases eu : E = univ
  · have sub : {z ∈ D | s < ‖f z‖ₑ} ⊆ S 1 2 := fun z hz => ⟨hz.1, by
      have := norm_sub_le z (1 : Circle)
      rw [Circle.norm_coe] at this
      linarith [mem_D.mp hz.1]⟩
    rw [eu, measure_univ, mul_one, mul_comm]
    refine (measure_mono sub).trans ((H 1 2 ⟨by norm_num, le_rfl⟩).trans ?_)
    gcongr
    linarith [Real.pi_gt_three]
  obtain ⟨T, ζ, h, cT, ar, dis, un, conn⟩ := arcs oE eu
  have sub : {z ∈ D | s < ‖f z‖ₑ} ⊆ ⋃ I ∈ T, S (ζ I) (min (2 * h I) 2) := by
    rintro z ⟨hz, hs⟩
    have z1 := mem_D.mp hz
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Circle, z = ‖z‖ * ξ :=
      ⟨Circle.exp (arg z), by rw [Circle.coe_exp, norm_mul_exp_arg_mul_I]⟩
    have d0 : 0 < 1 - ‖z‖ := by linarith
    have inE : closedBall ξ (1 - ‖z‖) ⊆ E := fun η hη =>
      hs.trans_le ((hf z hz).trans (step3 mq hz hξ hη))
    obtain ⟨I, hI, AI⟩ := conn _ inE ⟨ξ, mem_closedBall_self d0.le⟩
      (closed_arc ξ d0.le (by linarith [norm_nonneg z]))
    obtain ⟨h0, h2, eI⟩ := ar I hI
    rw [eI] at AI
    have r := radius_le d0.le (by linarith [norm_nonneg z]) AI
    have x : ‖(ξ : ℂ) - ζ I‖ < h I := by
      have : dist (ξ : ℂ) (ζ I) < h I := AI (mem_closedBall_self d0.le)
      rwa [Complex.dist_eq] at this
    refine mem_iUnion₂.mpr ⟨I, hI, hz, lt_min ?_ ?_⟩
    · have a2 : ‖z - ξ‖ = 1 - ‖z‖ := by
        have : z - ξ = -((1 - ‖z‖ : ℝ) * ξ) := by
          conv_lhs => rw [hξ]
          push_cast; ring
        rw [this, norm_neg, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg d0.le]
      have := norm_sub_le_norm_sub_add_norm_sub z (ξ : ℂ) (ζ I : ℂ)
      linarith
    · have := norm_sub_le z (ζ I : ℂ)
      rw [Circle.norm_coe] at this
      linarith
  have := cT.to_subtype
  calc _ ≤ μ (⋃ I ∈ T, S (ζ I) (min (2 * h I) 2)) := measure_mono sub
    _ ≤ ∑' I : T, μ (S (ζ I) (min (2 * h I) 2)) := measure_biUnion_le μ cT _
    _ ≤ ∑' I : T, ENNReal.ofReal (2 * π) * C * m (I : Set Circle) := by
        refine tsum_le_tsum fun ⟨I, hI⟩ => ?_
        obtain ⟨h0, h2, eI⟩ := ar I hI
        calc _ ≤ C * ENNReal.ofReal (min (2 * h I) 2) :=
              H _ _ ⟨lt_min (by linarith) two_pos, min_le_right _ _⟩
          _ ≤ C * (ENNReal.ofReal (2 * π) * ENNReal.ofReal (h I / π)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              gcongr
              refine (min_le_left _ _).trans_eq ?_
              field_simp
          _ ≤ C * (ENNReal.ofReal (2 * π) * m I) := by
              gcongr
              conv_rhs => rw [eI]
              exact le_arc _ h0.le h2
          _ = _ := by ring
    _ = ENNReal.ofReal (2 * π) * C * m E := by
        rw [ENNReal.tsum_mul_left, ← un, sUnion_eq_biUnion,
          measure_biUnion (f := fun I => I) cT dis fun I hI => by
            rw [(ar I hI).2.2]; exact isOpen_ball.measurableSet]

/-! ### Step 5 -/

/-- The integral of the square, by the measure of the sets where the function is large. -/
lemma cake {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {F : X → ℂ} {G : Y → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ∞) (mF : AEMeasurable F μ) (mG : Measurable G)
    (fin : ∫⁻ y, G y ^ (2 : ℝ) ∂ν ≠ ∞) (H : ∀ s : ℝ≥0∞, μ {x | s < ‖F x‖ₑ} ≤ K * ν {y | s < G y}) :
    ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ ≤ K * ∫⁻ y, G y ^ (2 : ℝ) ∂ν := by
  have Gf : ∀ᵐ y ∂ν, G y < ∞ := by
    filter_upwards [ae_lt_top (mG.pow_const _) fin] with y hy
    exact (ENNReal.rpow_lt_top_iff_of_pos two_pos).mp hy
  have a := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => ‖F x‖)
    (ae_of_all _ fun _ => norm_nonneg _) mF.norm two_pos
  have b := lintegral_rpow_eq_lintegral_meas_lt_mul ν (f := fun y => (G y).toReal)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) mG.ennreal_toReal.aemeasurable two_pos
  have a' : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ (2 : ℝ)) ∂μ :=
    lintegral_congr fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have b' : ∫⁻ y, G y ^ (2 : ℝ) ∂ν = ∫⁻ y, ENNReal.ofReal ((G y).toReal ^ (2 : ℝ)) ∂ν := by
    refine lintegral_congr_ae (Gf.mono fun y hy => ?_)
    simp only
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hy.ne]
  rw [a', b', a, b, mul_left_comm]
  gcongr
  rw [← lintegral_const_mul' _ _ hK]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [← mul_assoc]
  gcongr
  have h := H (ENNReal.ofReal t)
  have e1 : {x | ENNReal.ofReal t < ‖F x‖ₑ} = {x | t < ‖F x‖} := by
    ext x
    rw [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]; rfl
  have e2 : ν {y | ENNReal.ofReal t < G y} = ν {y | t < (G y).toReal} := by
    refine measure_congr (Gf.mono fun y hy => ?_)
    exact ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy.ne
  rwa [e1, e2] at h

/-- The maximal function on the circle is at most the one on the line. -/
lemma M_le (q : Circle → ℂ) {t : ℝ} (ht : |t| ≤ π) :
    M q (Circle.exp t) ≤ TauCeti.maximalFunction volume
      ((Ioo (-(3 * π)) (3 * π)).indicator fun t => q (Circle.exp t)) t := by
  have pp := Real.pi_pos
  have arc : ∀ s ∈ Ioc (0 : ℝ) 2, (∫⁻ η in ball (Circle.exp t) s, ‖q η‖ₑ ∂m) / m (ball (Circle.exp t) s) ≤
      TauCeti.maximalFunction volume
        ((Ioo (-(3 * π)) (3 * π)).indicator fun t => q (Circle.exp t)) t := by
    intro s hs
    have l0 : 0 < len s := hs.1.trans_le (le_len hs.1.le hs.2)
    refine le_trans (le_of_eq ?_) (TauCeti.setLAverage_le_maximalFunction volume _ t l0)
    have one := lintegral_arc (g := fun _ => 1) t hs.1.le hs.2
    simp only [lintegral_one, Measure.restrict_apply_univ] at one
    rw [one, lintegral_arc t hs.1.le hs.2, ENNReal.mul_div_mul_left _ _
      (by simp [pp]) ENNReal.ofReal_ne_top, setLAverage_eq]
    congr 1
    refine setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
    rw [indicator_of_mem]
    rw [mem_ball, Real.dist_eq, abs_lt] at hx
    have := abs_le.mp ht
    have := len_le_pi s
    constructor <;> linarith [hx.1, hx.2]
  refine sup_le ?_ (iSup₂_le arc)
  refine le_trans (le_of_eq ?_) (arc 2 ⟨two_pos, le_rfl⟩)
  have one : m (ball (Circle.exp t) 2) = 1 := by
    rw [arc_meas _ two_pos.le le_rfl, len, div_self two_ne_zero, Real.arcsin_one,
      mul_div_cancel₀ _ two_ne_zero, div_self pp.ne', ENNReal.ofReal_one]
  rw [one, div_one, ← setLIntegral_univ]
  exact setLIntegral_congr (ae_eq_univ.mpr ((prob_compl_eq_zero_iff
    isOpen_ball.measurableSet).mpr one)).symm

/-- The maximal theorem on the line, for `p = 2` (`ana.sobolev.marcinkiewicz`). -/
lemma line : ∃ K : ℝ≥0, ∀ g : ℝ → ℂ, Measurable g →
    ∫⁻ t, TauCeti.maximalFunction volume g t ^ (2 : ℝ) ≤ K * ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) := by
  refine ⟨(TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2).toNNReal, fun g mg => ?_⟩
  rw [ENNReal.coe_toNNReal (TauCeti.maximalFunctionConst_ne_top _ _)]
  exact TauCeti.lintegral_rpow_maximalFunction_le volume mg.eNorm.aemeasurable one_lt_two

/-- `g`, extended by `0`, has three times the integral of `q`. -/
lemma three (q : Circle → ℂ) :
    ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ t, ‖(Ioo (-(3 * π)) (3 * π)).indicator
      (fun t => q (Circle.exp t)) t‖ₑ ^ (2 : ℝ) ≤ 3 * ∫⁻ ζ, ‖q ζ‖ₑ ^ (2 : ℝ) ∂m := by
  have pp := Real.pi_pos
  have per (b : ℝ) : ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ t in Ioc b (b + 2 * π),
      ‖q (Circle.exp t)‖ₑ ^ (2 : ℝ) = ∫⁻ ζ, ‖q ζ‖ₑ ^ (2 : ℝ) ∂m := by
    rw [lintegral_m (g := fun ζ => ‖q ζ‖ₑ ^ (2 : ℝ)) b]
  have sub : Ioo (-(3 * π)) (3 * π) ⊆ Ioc (-(3 * π)) (-(3 * π) + 2 * π) ∪
      (Ioc (-π) (-π + 2 * π) ∪ Ioc π (π + 2 * π)) := by
    intro t ht
    rcases le_or_gt t (-π) with h | h
    · exact Or.inl ⟨ht.1, by linarith⟩
    rcases le_or_gt t π with h' | h'
    · exact Or.inr (Or.inl ⟨h, by linarith⟩)
    · exact Or.inr (Or.inr ⟨h', by linarith [ht.2]⟩)
  have e : ∫⁻ t, ‖(Ioo (-(3 * π)) (3 * π)).indicator (fun t => q (Circle.exp t)) t‖ₑ ^ (2 : ℝ) =
      ∫⁻ t in Ioo (-(3 * π)) (3 * π), ‖q (Circle.exp t)‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases h : t ∈ Ioo (-(3 * π)) (3 * π)
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  rw [e]
  refine (mul_le_mul_right ((lintegral_mono_set sub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add_right (lintegral_union_le _ _ _) _))) _).trans_eq ?_
  rw [mul_add, mul_add, per, per, per]; ring

lemma maximal : ∃ K : ℝ≥0, ∀ q : Circle → ℂ, Measurable q →
    ∫⁻ ζ, M q ζ ^ (2 : ℝ) ∂m ≤ K * ∫⁻ ζ, ‖q ζ‖ₑ ^ (2 : ℝ) ∂m := by
  obtain ⟨K, hK⟩ := line
  refine ⟨K * 3, fun q mq => ?_⟩
  have pp := Real.pi_pos
  have mg : Measurable ((Ioo (-(3 * π)) (3 * π)).indicator fun t => q (Circle.exp t)) :=
    (mq.comp Circle.exp.continuous.measurable).indicator measurableSet_Ioo
  have h1 : ∫⁻ t in Ioc (-π) (-π + 2 * π), M q (Circle.exp t) ^ (2 : ℝ) ≤
      K * ∫⁻ t, ‖(Ioo (-(3 * π)) (3 * π)).indicator (fun t => q (Circle.exp t)) t‖ₑ ^ (2 : ℝ) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      ((setLIntegral_le_lintegral _ _).trans (hK _ mg))
    exact ENNReal.rpow_le_rpow (M_le q (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩)) (by norm_num)
  rw [lintegral_m (-π)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [mul_left_comm, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (three q) _

lemma step5 {μ : Measure ℂ} {C : ℝ≥0} (H : One μ C) : ∃ C', Emb μ 2 C' := by
  obtain ⟨K, hK⟩ := maximal
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  refine ⟨(ENNReal.ofReal (2 * π)).toNNReal * C * (37 ^ 2 * K), fun f hf => ?_⟩
  rw [e2] at hf ⊢
  obtain ⟨q₀, hq₀, eq₀, -, -, -, -, nq₀⟩ := Poisson.square hf (a := Series.tc f)
    (fun z hz => Series.tc_sum hf.1 hz)
  -- a measurable representative of the boundary function
  obtain ⟨q, sq, qq⟩ := hq₀.aestronglyMeasurable
  have mq := sq.measurable
  have hq : MemLp q 2 m := hq₀.ae_eq qq
  have eq : ∀ z ∈ D, f z = PI q z := fun z hz => (eq₀ z hz).trans
    (integral_congr_ae (qq.mono fun ζ h => by simp only [h]))
  have nq : ∫⁻ ζ, ‖q ζ‖ₑ ^ (2 : ℝ) ∂m = hnorm 2 f ^ (2 : ℝ) := by
    rw [← nq₀, eLpNorm_congr_ae qq, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top hq.aestronglyMeasurable, ← ENNReal.rpow_mul]
    simp
  have le : ∀ z ∈ D, ‖f z‖ₑ ≤ ∫⁻ η, ENNReal.ofReal (P z η) * ‖q η‖ₑ ∂m := fun z hz => by
    rw [eq z hz, PI]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun η => ?_)
    rw [eNorm_smul, Real.eNorm_of_nonneg (P_pos hz η).le]
  have mM : Measurable (M q) := measurable_of_Ioi fun t => (open_M q t).measurableSet
  have sqr : ∫⁻ ζ, (37 * M q ζ) ^ (2 : ℝ) ∂m ≤ 37 ^ 2 * K * hnorm 2 f ^ (2 : ℝ) := by
    rw [← nq, mul_assoc]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [lintegral_const_mul _ (mM.pow_const _)]
    gcongr
    · norm_cast
    · exact hK q mq
  have fin : 37 ^ 2 * K * hnorm 2 f ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.2.ne).ne
  have := cake (μ := μ.restrict D) (ν := m) (F := f) (G := fun ζ => 37 * M q ζ)
    (K := ENNReal.ofReal (2 * π) * C) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    (hf.1.continuousOn.aemeasurable openD.measurableSet) (mM.const_mul _)
    (ne_top_of_le_ne_top fin sqr) fun s => by
      rw [Measure.restrict_apply' openD.measurableSet]
      refine le_trans (measure_mono ?_) (step4 H mq le s)
      exact fun z hz => ⟨hz.2, hz.1⟩
  refine this.trans ?_
  calc _ ≤ ENNReal.ofReal (2 * π) * C * (37 ^ 2 * K * hnorm 2 f ^ (2 : ℝ)) := by gcongr
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]; ring

/-- ana.hardy.carleson.proof. For a finite measure on the disc (a finite measure on `ℂ` of which
only the part on `D` is used) the conditions (1), (2) and (3) are equivalent. -/
theorem carleson (μ : Measure ℂ) [IsFiniteMeasure μ] :
    List.TFAE [
      ∃ C : ℝ≥0, ∀ ζ : Circle, ∀ h ∈ Ioc (0 : ℝ) 2, μ {z ∈ D | ‖z - ζ‖ < h} ≤ C * ENNReal.ofReal h,
      ∀ p : ℝ, 0 < p → ∃ C : ℝ≥0, ∀ f, MemH (ENNReal.ofReal p) f →
        ∫⁻ z in D, ‖f z‖ₑ ^ p ∂μ ≤ C * hnorm (ENNReal.ofReal p) f ^ p,
      ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ≥0, ∀ f, MemH (ENNReal.ofReal p) f →
        ∫⁻ z in D, ‖f z‖ₑ ^ p ∂μ ≤ C * hnorm (ENNReal.ofReal p) f ^ p] := by
  tfae_have 1 → 2 := fun ⟨_, H⟩ p hp =>
    let ⟨C, hC⟩ := step5 H
    ⟨C, step2 μ hC hp⟩
  tfae_have 2 → 3 := fun H => ⟨1, one_pos, H 1 one_pos⟩
  tfae_have 3 → 1 := fun ⟨_, hp, _, H⟩ => step1 μ hp H
  tfae_finish

end
end Arche.Lessons.HardySpaces.Carleson
