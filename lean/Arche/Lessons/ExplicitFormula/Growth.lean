import Mathlib
import Arche.Lessons.GammaFunction.Bernoulli
import Arche.Lessons.AnalyticPrimes.ZetaStrip

/-! nt.explicit.continuation.proof, Step 2: integrations by parts with periodic Bernoulli
functions continue the zeta function and bound its size. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Growth

/-- The periodic function `b_k(x) = B_k({x})`. -/
def b (k : ℕ) (x : ℝ) : ℝ := bernoulliFun k (Int.fract x)

/-- `F_k(s) = ∫_1^∞ b_k(x) x^{-s-k} dx`. -/
def F (k : ℕ) (s : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (b k x : ℂ) * (x : ℂ) ^ (-s - k)

lemma bBound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |b k x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 (by simp)),
    fun x => hM _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩

lemma bMeas (k : ℕ) : Measurable (b k) :=
  (continuous_bernoulliFun k).measurable.comp measurable_fract

lemma norms {k : ℕ} {M : ℝ} (hM : ∀ x, |b k x| ≤ M) {s : ℂ} {x : ℝ} (hx : 1 < x) :
    ‖(b k x : ℂ) * (x : ℂ) ^ (-s - k)‖ ≤ M * x ^ (-s.re - k) := by
  rw [norm_mul, norm_real, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, natCast_re]
  exact mul_le_mul_of_nonneg_right (hM x) (by positivity)

/-- `F_k(s)` converges for `Re s > 1-k`. -/
lemma conv (k : ℕ) {s : ℂ} (hs : 1 - k < s.re) :
    IntegrableOn (fun x : ℝ => (b k x : ℂ) * (x : ℂ) ^ (-s - k)) (Ioi 1) := by
  obtain ⟨M, _, hM⟩ := bBound k
  refine ((integrableOn_Ioi_rpow_of_lt (show -s.re - k < -1 by linarith) one_pos).const_mul
    M).mono' ?_ ?_
  · have := bMeas k
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using norms hM hx

/-- `F_k` is holomorphic for `Re s > 1-k`, as a Mellin transform. -/
lemma holo (k : ℕ) {s : ℂ} (hs : 1 - k < s.re) : DifferentiableAt ℂ (F k) s := by
  obtain ⟨M, _, hM⟩ := bBound k
  let g : ℝ → ℂ := (Ioi 1).indicator fun x => (b k x : ℂ)
  have e (s : ℂ) : F k s = mellin g (1 - s - k) := by
    have : (fun x : ℝ => (x : ℂ) ^ (1 - s - k - 1) • g x) =
        (Ioi 1).indicator fun x => (b k x : ℂ) * (x : ℂ) ^ (-s - k) := by
      ext x
      by_cases h : x ∈ Ioi (1 : ℝ)
      · simp only [g, indicator_of_mem h, smul_eq_mul]
        rw [mul_comm]; congr 2; ring
      · simp [g, indicator_of_notMem h]
    rw [mellin, this, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), F]
  have gb (x : ℝ) : ‖g x‖ ≤ M := by
    by_cases h : x ∈ Ioi (1 : ℝ)
    · simpa [g, indicator_of_mem h] using hM x
    · simpa [g, indicator_of_notMem h] using (abs_nonneg _).trans (hM 0)
  have gm : Measurable g := (measurable_ofReal.comp (bMeas k)).indicator measurableSet_Ioi
  have loc : LocallyIntegrableOn g (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (locallyIntegrable_const M).mono gm.aestronglyMeasurable (.of_forall fun x => ?_)
    exact (gb x).trans (le_abs_self M)
  have d : DifferentiableAt ℂ (mellin g) (1 - s - k) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (1 - s - k).re - 1) loc ?_
      (by simp; linarith) ?_ (by linarith)
    · exact Asymptotics.IsBigO.of_bound M (.of_forall fun x => by simpa using gb x)
    · refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with x hx
      have hx' : x ∉ Ioi (1 : ℝ) := fun h => lt_asymm (show x < 1 from hx) h
      simp [g, indicator_of_notMem hx']
  rw [show F k = fun s => mellin g (1 - s - k) from funext e]
  exact DifferentiableAt.comp (f := fun s : ℂ => 1 - s - k) s d (by fun_prop)

/-- Integration by parts on one interval between integers. -/
lemma piece (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (s : ℂ) :
    (∫ x in (n : ℝ)..(n + 1 : ℕ), (((k : ℂ) + 1) * ((b k x : ℂ) * (x : ℂ) ^ (-s - k)) -
      (s + k) * ((b (k + 1) x : ℂ) * (x : ℂ) ^ (-s - (k + 1 : ℕ))))) =
      (bernoulli (k + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-s - k) - (n : ℂ) ^ (-s - k)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have le : (n : ℝ) ≤ (n + 1 : ℕ) := by push_cast; linarith
  let v := fun x : ℝ => ((bernoulliFun (k + 1) (x - n) : ℝ) : ℂ) * (x : ℂ) ^ (-s - k)
  let v' := fun x : ℝ => ((((k : ℝ) + 1) * bernoulliFun k (x - n) : ℝ) : ℂ) * (x : ℂ) ^ (-s - k) +
    ((bernoulliFun (k + 1) (x - n) : ℝ) : ℂ) * ((-s - k) * (x : ℂ) ^ (-s - k - 1))
  have sl {x : ℝ} (hx : x ∈ uIcc (n : ℝ) (n + 1 : ℕ)) : (x : ℂ) ∈ slitPlane := by
    rw [uIcc_of_le le] at hx
    exact ofReal_mem_slitPlane.mpr (by linarith [hx.1])
  have dv : ∀ x ∈ uIcc (n : ℝ) (n + 1 : ℕ), HasDerivAt v (v' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => bernoulliFun (k + 1) (x - n))
        (((k : ℝ) + 1) * bernoulliFun k (x - n)) x := by
      have := (GammaFunction.Bernoulli.derivative k (x - n)).comp x
        ((hasDerivAt_id x).sub_const (n : ℝ))
      rwa [mul_one] at this
    have h2 : HasDerivAt (fun z : ℂ => z ^ (-s - k)) ((-s - k) * (x : ℂ) ^ (-s - k - 1)) x := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := -s - k) (sl hx)
    exact h1.ofReal_comp.mul h2.comp_ofReal
  have cv : ContinuousOn v' (uIcc (n : ℝ) (n + 1 : ℕ)) := by
    have c1 (j : ℕ) : Continuous fun x : ℝ => ((bernoulliFun j (x - n) : ℝ) : ℂ) :=
      continuous_ofReal.comp ((continuous_bernoulliFun j).comp (continuous_sub_right _))
    have c2 (a : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ a) (uIcc (n : ℝ) (n + 1 : ℕ)) :=
      fun x hx => (ContinuousAt.comp (f := ofReal) (continuousAt_cpow_const (sl hx))
        continuous_ofReal.continuousAt).continuousWithinAt
    refine (ContinuousOn.mul ?_ (c2 _)).add ((c1 _).continuousOn.mul
      (continuousOn_const.mul (c2 _)))
    simp only [ofReal_mul]
    exact (continuous_const.mul (c1 k)).continuousOn
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt dv cv.intervalIntegrable
  have e1 : bernoulliFun (k + 1) ((n + 1 : ℕ) - n) = bernoulli (k + 1) := by
    have := GammaFunction.Bernoulli.symmetry (k + 1) 0
    rw [show (((n + 1 : ℕ) : ℝ) - n) = 1 by push_cast; ring]
    have h := GammaFunction.Bernoulli.difference k 0
    rw [zero_pow (by omega), mul_zero, zero_add, sub_eq_zero] at h
    rw [h, bernoulliFun_eval_zero]
  rw [mul_sub]
  have I' : (∫ x in (n : ℝ)..(n + 1 : ℕ), v' x) = (bernoulli (k + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-s - k) - (bernoulli (k + 1) : ℂ) * (n : ℂ) ^ (-s - k) := by
    rw [I]
    simp only [v]
    rw [e1, sub_self, bernoulliFun_eval_zero]
    push_cast; rfl
  rw [← I', intervalIntegral.integral_of_le le, intervalIntegral.integral_of_le le,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  have fr : Int.fract x = x - n := by
    rw [Int.fract, show ⌊x⌋ = (n : ℤ) from Int.floor_eq_iff.mpr (by push_cast at hx ⊢; exact hx)]
    simp
  simp only [b, fr, v']
  push_cast
  rw [show -s - ((k : ℂ) + 1) = -s - k - 1 by ring]
  ring

/-- Integration by parts: `F_k = -B_{k+1}/(k+1) + (s+k)/(k+1) F_{k+1}`. -/
lemma parts (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 1 - k < s.re) :
    F k s = -(bernoulli (k + 1) : ℂ) / (k + 1) + (s + k) / (k + 1) * F (k + 1) s := by
  have c1 := conv k hs
  have c2 := conv (k + 1) (s := s) (by push_cast; linarith)
  let u := fun x : ℝ => ((k : ℂ) + 1) * ((b k x : ℂ) * (x : ℂ) ^ (-s - k)) -
      (s + k) * ((b (k + 1) x : ℂ) * (x : ℂ) ^ (-s - (k + 1 : ℕ)))
  have cu : IntegrableOn u (Ioi 1) := (c1.const_mul _).sub (c2.const_mul _)
  have fin (N : ℕ) : (∫ x in (1 : ℝ)..(N + 1 : ℕ), u x) =
      (bernoulli (k + 1) : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s - k) - 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have ii (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) : IntervalIntegrable u volume (a : ℝ) c := by
        have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
        have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
        rw [intervalIntegrable_iff]
        refine cu.mono_set fun x hx => ?_
        exact lt_of_le_of_lt (le_min ha' hc') hx.1
      have := intervalIntegral.integral_add_adjacent_intervals
        (by simpa using ii 1 (N + 1) le_rfl (by omega)) (ii (N + 1) (N + 1 + 1) (by omega) (by omega))
      rw [← this, ih, piece k (N + 1) hk (by omega) s]
      ring
  have T1 := intervalIntegral_tendsto_integral_Ioi 1 cu
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have T2 : Tendsto (fun N : ℕ => (bernoulli (k + 1) : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s - k) - 1))
      atTop (𝓝 ((bernoulli (k + 1) : ℂ) * (0 - 1))) := by
    refine ((Tendsto.sub_const ?_ 1).const_mul _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t := (tendsto_rpow_neg_atTop (show 0 < s.re + k by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine t.congr fun N => ?_
    simp only [Function.comp_apply]
    rw [norm_natCast_cpow_of_pos (by omega)]
    congr 1; simp; ring
  have E := tendsto_nhds_unique (T1.congr fun N => fin N) T2
  have E' : (∫ x in Ioi (1 : ℝ), u x) = ((k : ℂ) + 1) * F k s - (s + k) * F (k + 1) s := by
    unfold u F
    rw [integral_sub (c1.const_mul _) (c2.const_mul _), integral_const_mul, integral_const_mul]
  rw [E'] at E
  have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  field_simp
  linear_combination E

/-- The coefficients after the steps `1,…,k` (index `k` means the equation with `F_{k+1}`). -/
def P : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, s => P k s + (∏ j ∈ Finset.range k, (s + (j + 1)) / (j + 1 + 1)) *
      (-(bernoulli (k + 1 + 1) : ℂ) / ((k : ℂ) + 1 + 1))
def Q (k : ℕ) (s : ℂ) : ℂ := ∏ j ∈ Finset.range k, (s + (j + 1)) / (j + 1 + 1)

/-- `F_1` after `k` integrations by parts. -/
def E (k : ℕ) (s : ℂ) : ℂ := P k s + Q k s * F (k + 1) s

lemma pDiff (k : ℕ) : Differentiable ℂ (P k) := by
  induction k with
  | zero => exact differentiable_const 0
  | succ k ih =>
    change Differentiable ℂ fun s => P k s + _ * _
    exact ih.add ((Differentiable.fun_finsetProd fun j _ => by fun_prop).mul_const _)

lemma qDiff (k : ℕ) : Differentiable ℂ (Q k) :=
  Differentiable.fun_finsetProd fun j _ => by fun_prop

lemma stepE (k : ℕ) {s : ℂ} (hs : -(k : ℝ) < s.re) : E k s = E (k + 1) s := by
  have h := parts (k + 1) (by omega) (s := s) (by push_cast; linarith)
  have q : Q (k + 1) s = Q k s * ((s + (k + 1)) / (k + 1 + 1)) := Finset.prod_range_succ _ _
  have p : P (k + 1) s = P k s + Q k s * (-(bernoulli (k + 1 + 1) : ℂ) / ((k : ℂ) + 1 + 1)) := rfl
  rw [E, E, h, q, p]
  push_cast
  ring

lemma sameE {k m : ℕ} (h : k ≤ m) {s : ℂ} (hs : -(k : ℝ) < s.re) : E k s = E m s := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    refine ih.trans (stepE m ?_)
    have : (k : ℝ) ≤ m := by exact_mod_cast hm
    linarith

lemma eDiff (k : ℕ) {s : ℂ} (hs : -(k : ℝ) < s.re) : DifferentiableAt ℂ (E k) s :=
  (pDiff k s).add ((qDiff k s).mul (holo (k + 1) (by push_cast; linarith)))

/-- The continuation of `F_1`: use as many integrations as `s` needs. -/
def Phi (s : ℂ) : ℂ := E (⌈-s.re⌉₊ + 1) s

lemma phiEq (k : ℕ) {s : ℂ} (hs : -(k : ℝ) < s.re) : Phi s = E k s := by
  have h : -((⌈-s.re⌉₊ + 1 : ℕ) : ℝ) < s.re := by
    have := Nat.le_ceil (-s.re)
    push_cast; linarith
  rcases le_total k (⌈-s.re⌉₊ + 1) with a | a
  · exact (sameE a hs).symm
  · exact sameE a h

lemma phiDiff : Differentiable ℂ Phi := by
  intro s
  obtain ⟨k, hk⟩ := exists_nat_gt (-s.re)
  have o : {z : ℂ | -(k : ℝ) < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show -(k : ℝ) < s.re by linarith)
  refine (eDiff k (show -(k : ℝ) < s.re by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [o] with z hz using phiEq k hz

/-- The continuation of the zeta function. -/
def Z (s : ℂ) : ℂ := s / (s - 1) - 1/2 - s * Phi s

lemma zDiff {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Z s := by
  have := sub_ne_zero.mpr hs
  have := phiDiff s
  unfold Z
  fun_prop (disch := assumption)

/-- The formula of nt.analytic.zeta-strip, with `{x} = b_1(x) + 1/2`. -/
lemma start {s : ℂ} (hs : 1 < s.re) : riemannZeta s = Z s := by
  rw [AnalyticPrimes.ZetaStrip.formula hs, Z, phiEq 0 (by simp; linarith)]
  have c := conv 1 (s := s) (by simp; linarith)
  have p : IntegrableOn (fun x : ℝ => (1/2 : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos).const_mul _
  have J : AnalyticPrimes.ZetaStrip.J s = F 1 s + 1 / (2 * s) := by
    have e : AnalyticPrimes.ZetaStrip.K s = fun x : ℝ =>
        (b 1 x : ℂ) * (x : ℂ) ^ (-s - (1 : ℕ)) + (1/2 : ℂ) * (x : ℂ) ^ (-s - 1) := by
      ext x
      simp only [AnalyticPrimes.ZetaStrip.K, b, bernoulliFun_one]
      push_cast; ring
    rw [AnalyticPrimes.ZetaStrip.J, e, integral_add c p, integral_const_mul,
      integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
    have : s ≠ 0 := by rintro rfl; simp at hs; linarith
    simp only [F, ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [J, show E 0 s = F 1 s by simp [E, P, Q]]
  field_simp
  ring

lemma conn : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp [rank_real_complex]) 1).isPreconnected

/-- Mathlib's zeta function is this continuation. -/
lemma zetaEq {s : ℂ} (hs : s ≠ 1) : riemannZeta s = Z s := by
  have o : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt) o).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (fun z hz => (zDiff hz).differentiableWithinAt) o) conn
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz using start hz

/-- The pole at `1` is simple, with the residue `1`. -/
lemma pole : Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  have c : Tendsto (fun s => s + (s - 1) * (-(1/2) - s * Phi s)) (𝓝 1)
      (𝓝 (1 + (1 - 1) * (-(1/2) - 1 * Phi 1))) := by
    have := phiDiff.continuous
    exact Continuous.tendsto (by fun_prop) 1
  rw [sub_self, zero_mul, add_zero] at c
  refine (c.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := sub_ne_zero.mpr (show s ≠ 1 from hs)
  rw [zetaEq hs, Z]
  field_simp
  ring

/-- Part (d): use the equations for `k = 1,…,5`. -/
lemma growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -4 ≤ s.re → s.re ≤ 8 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ 6 := by
  let S : Set ℂ := {s | -4 ≤ s.re ∧ s.re ≤ 8 ∧ 1 ≤ |s.im|}
  have lin (s : ℂ) (hs : s ∈ S) (j : ℕ) : ‖s + j‖ ≤ (9 + j) * |s.im| := by
    obtain ⟨h1, h2, h3⟩ := hs
    have := norm_le_abs_re_add_abs_im (s + j)
    have a : |s.re + j| ≤ 8 + j := by
      rw [abs_le]; have : (0 : ℝ) ≤ j := j.cast_nonneg
      constructor <;> linarith
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith
  have qb (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ‖Q k s‖ ≤ C * |s.im| ^ k := by
    induction k with
    | zero => exact ⟨1, zero_le_one, fun s _ => by simp [Q]⟩
    | succ k ih =>
      obtain ⟨C, C0, hC⟩ := ih
      refine ⟨C * (9 + (k + 1 : ℕ)), by positivity, fun s hs => ?_⟩
      have q : Q (k + 1) s = Q k s * ((s + (k + 1)) / (k + 1 + 1)) := Finset.prod_range_succ _ _
      have l := lin s hs (k + 1)
      have d : ‖(s + (k + 1)) / ((k : ℂ) + 1 + 1)‖ ≤ (9 + (k + 1 : ℕ)) * |s.im| := by
        rw [norm_div]
        have : ‖(k : ℂ) + 1 + 1‖ = (k : ℝ) + 1 + 1 := by
          exact_mod_cast Complex.norm_natCast (k + 1 + 1)
        rw [this]
        refine (div_le_self (norm_nonneg _) (by linarith [k.cast_nonneg (α := ℝ)])).trans ?_
        push_cast at l ⊢; exact l
      rw [q, norm_mul]
      calc _ ≤ C * |s.im| ^ k * ((9 + (k + 1 : ℕ)) * |s.im|) := by gcongr; exact hC s hs
        _ = _ := by ring
  have pb (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ‖P k s‖ ≤ C * |s.im| ^ k := by
    induction k with
    | zero => exact ⟨0, le_rfl, fun s _ => by simp [P]⟩
    | succ k ih =>
      obtain ⟨C, C0, hC⟩ := ih
      obtain ⟨D, D0, hD⟩ := qb k
      let B := ‖-(bernoulli (k + 1 + 1) : ℂ) / ((k : ℂ) + 1 + 1)‖
      refine ⟨C + D * B, by positivity, fun s hs => ?_⟩
      have p : P (k + 1) s = P k s + Q k s *
        (-(bernoulli (k + 1 + 1) : ℂ) / ((k : ℂ) + 1 + 1)) := rfl
      have m : |s.im| ^ k ≤ |s.im| ^ (k + 1) := pow_le_pow_right₀ hs.2.2 (by omega)
      rw [p]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      calc _ ≤ C * |s.im| ^ k + D * |s.im| ^ k * B := by gcongr; exacts [hC s hs, hD s hs]
        _ = (C + D * B) * |s.im| ^ k := by ring
        _ ≤ _ := by gcongr
  obtain ⟨M, M0, hM⟩ := bBound 6
  have fb (s : ℂ) (hs : s ∈ S) : ‖F 6 s‖ ≤ M := by
    refine (norm_integral_le_of_norm_le (g := fun x : ℝ => M * x ^ (-2 : ℝ))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul M) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      refine (norms hM hx).trans (mul_le_mul_of_nonneg_left ?_ M0)
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) ?_
      have := hs.1
      push_cast; linarith
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
      norm_num
  obtain ⟨C, C0, hC⟩ := pb 5
  obtain ⟨D, D0, hD⟩ := qb 5
  refine ⟨9 + 1/2 + 9 * (C + D * M), by positivity, fun s h1 h2 h3 => ?_⟩
  have hs : s ∈ S := ⟨h1, h2, h3⟩
  have s1 : s ≠ 1 := by rintro rfl; norm_num at h3
  have l := lin s hs 0
  simp only [Nat.cast_zero, add_zero] at l
  have p1 : |s.im| ≤ |s.im| ^ 6 := le_self_pow₀ h3 (by norm_num)
  have p0 : 1 ≤ |s.im| ^ 6 := one_le_pow₀ h3
  have q : ‖s / (s - 1)‖ ≤ 9 * |s.im| := by
    rw [norm_div]
    have : |s.im| ≤ ‖s - 1‖ := by simpa using abs_im_le_norm (s - 1)
    exact (div_le_self (norm_nonneg _) (h3.trans this)).trans l
  have e : ‖Phi s‖ ≤ (C + D * M) * |s.im| ^ 5 := by
    rw [phiEq 5 (by push_cast; linarith), E]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ C * |s.im| ^ 5 + D * |s.im| ^ 5 * M := by
          gcongr; exacts [hC s hs, hD s hs, fb s hs]
      _ = _ := by ring
  rw [zetaEq s1, Z]
  calc _ ≤ ‖s / (s - 1)‖ + ‖(1/2 : ℂ)‖ + ‖s * Phi s‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 9 * |s.im| + 1/2 + 9 * |s.im| * ((C + D * M) * |s.im| ^ 5) := by
        rw [norm_mul]; gcongr; norm_num
    _ = 9 * |s.im| + 1/2 + 9 * (C + D * M) * |s.im| ^ 6 := by ring
    _ ≤ 9 * |s.im| ^ 6 + 1/2 * |s.im| ^ 6 + 9 * (C + D * M) * |s.im| ^ 6 := by gcongr; linarith
    _ = _ := by ring

end Arche.Lessons.ExplicitFormula.Growth
