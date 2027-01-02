import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Flat

open Filter Topology Set
open scoped ContDiff

lemma geom (C : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (fun n : ℤ => C * r^n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro ((summable_geometric_of_lt_one hr.le hr').mul_left C)
    ((summable_geometric_of_lt_one hr.le hr').mul_left C)

def laurent (a : ℤ → ℂ) (z : ℂ) := ∑' n : ℤ, a n * z^n

lemma extension {a : ℤ → ℂ} {q C : ℝ} (hq : 0 < q) (hq' : q < 1)
    (bound : ∀ n : ℤ, ‖a n‖ ≤ C * q ^ n.natAbs) {z : ℂ} (hz : ‖z‖ = 1) :
    AnalyticAt ℂ (laurent a) z := by
  obtain ⟨r, hr, hr'⟩ := exists_between hq'
  let U := {w : ℂ | q * ‖w‖ < r} ∩ {w : ℂ | q < r * ‖w‖}
  have ho : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))
  have mem : z ∈ U := by simp [U,hz,hr]
  have nz (w : ℂ) (hw : w ∈ U) : w ≠ 0 := by
    intro e
    simpa [e,not_lt.mpr hq.le] using hw.2
  have cpos : 0 ≤ C := by simpa using (norm_nonneg _).trans (bound 0)
  apply DifferentiableOn.analyticAt _ (ho.mem_nhds mem)
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n : ℤ => fun w : ℂ => a n * w ^ n) (geom C (hq.trans hr) hr') ?_ ho ?_
  · intro n w hw
    exact (differentiableAt_const _ |>.mul (differentiableAt_id.zpow (Or.inl (nz w hw)))).differentiableWithinAt
  intro n w hw
  rw [norm_mul, norm_zpow]
  refine (mul_le_mul_of_nonneg_right (bound n) (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cpos
  induction n using Int.negInduction with
  | nat n =>
    simp only [Int.natAbs_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hw.1.le _
  | neg n =>
    simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_inv_le_iff₀ (norm_pos_iff.mpr (nz w hw))).mpr hw.2.le) _


theorem unique (f : C(AddCircle (1:ℝ), ℂ)) {q C : ℝ} (hq : 0 < q) (hq' : q < 1)
    (bound : ∀ n : ℤ, ‖AddCircle.fourierCoeff f n‖ ≤ C * q ^ n.natAbs)
    {a b : ℝ} (hab : a < b) (vanish : ∀ x ∈ Ioo a b, f x = 0) : f = 0 := by
  let c := AddCircle.fourierCoeff f
  have sm : Summable c := Summable.of_norm_bounded (geom C hq hq') bound
  let e (z : ℂ) := Complex.exp (2 * Real.pi * Complex.I * z)
  have link : (fun x : ℝ => f x) = (laurent c ∘ e) ∘ Complex.ofRealCLM := by
    funext x
    rw [← (AddCircle.hasSum_fourier_series_apply_of_summable sm (x : AddCircle (1:ℝ))).tsum_eq]
    change _ = ∑' n : ℤ, c n * e x ^ n
    apply tsum_congr
    intro n
    unfold e
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one, ← Complex.exp_intCast_mul]
    congr 2
    ring
  have an : AnalyticOnNhd ℝ (fun x : ℝ => f x) univ := by
    rw [link]
    intro x _
    have ne : ‖e x‖ = 1 := by
      convert Complex.norm_exp_ofReal_mul_I (2*Real.pi*x) using 3
      push_cast
      ring
    have ae : AnalyticAt ℂ e x := by
      have hh : Differentiable ℂ e := by unfold e; fun_prop
      exact hh.analyticAt _
    have h : AnalyticAt ℝ (laurent c ∘ e) (Complex.ofRealCLM x) :=
      ((extension hq hq' bound ne).comp ae).restrictScalars
    exact h.comp (Complex.ofRealCLM.analyticAt x)
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  have ev : (fun y : ℝ => f y) =ᶠ[𝓝 x] (fun _ => 0) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) vanish
  have eq := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ _) ev
  ext y
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact eq (mem_univ u)

def seed (x : ℝ) := expNegInvGlue (x / Real.log 2) * expNegInvGlue ((1/2 - x) / Real.log 2)

def bump (x : ℝ) := seed (Int.fract x)

lemma per : Function.Periodic bump 1 := fun x => by simp [bump]

lemma seed_zero (x : ℝ) (hx : x ≤ 0 ∨ 1/2 ≤ x) : seed x = 0 := by
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rcases hx with hx|hx
  · rw [seed, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hp.le), zero_mul]
  · rw [seed, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le),
      mul_zero]

lemma local_seed {x : ℝ} (lo : -(1/2) < x) (hi : x < 1) : bump x = seed x := by
  unfold bump
  by_cases hx : 0 ≤ x
  · rw [Int.fract_eq_self.mpr ⟨hx,hi⟩]
  have e : Int.fract x = x + 1 := by
    rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  rw [e, seed_zero _ (Or.inr (by linarith)), seed_zero _ (Or.inl (by linarith))]

lemma smooth : ContDiff ℝ ∞ bump := by
  have c : ContDiff ℝ ∞ seed :=
    (expNegInvGlue.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x / Real.log 2))).mul
      (expNegInvGlue.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (1/2-x) / Real.log 2)))
  rw [contDiff_iff_contDiffAt]
  intro x
  have h : bump =ᶠ[𝓝 x] fun y => seed (y - ⌊x⌋) := by
    have cont : Continuous (fun y : ℝ => y - ⌊x⌋) := by fun_prop
    have h0 : x - ⌊x⌋ ∈ Ioo (-(1/2)) (1:ℝ) :=
      ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
    filter_upwards [cont.continuousAt (isOpen_Ioo.mem_nhds h0)] with y hy
    rw [← local_seed hy.1 hy.2]
    simp [bump]
  exact (c.comp (by fun_prop : ContDiff ℝ ∞ (fun y => y - (⌊x⌋:ℝ)))).contDiffAt.congr_of_eventuallyEq h

theorem certificate :
    (∀ (f : C(AddCircle (1:ℝ), ℂ)) (q C : ℝ), 0 < q → q < 1 →
      (∀ n : ℤ, ‖AddCircle.fourierCoeff f n‖ ≤ C * q ^ n.natAbs) →
      ∀ a b : ℝ, a < b → (∀ x ∈ Ioo a b, f x = 0) → f = 0) ∧
    Function.Periodic bump 1 ∧ ContDiff ℝ ∞ bump ∧
    (∀ x ∈ Ioo (0:ℝ) (1/2), bump x = (2:ℝ)^(-1/x) * (2:ℝ)^(-1/(1/2 - x))) ∧
    (∀ x ∈ Icc (1/2:ℝ) 1, bump x = 0) := by
  refine ⟨fun f _ _ h h' hb _ _ he => unique f h h' hb he, per, smooth, ?_, ?_⟩
  · intro x hx
    have hg (y : ℝ) (hy : 0 < y) : expNegInvGlue (y / Real.log 2) = (2:ℝ)^(-1/y) := by
      have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
      rw [expNegInvGlue, ite_eq_right (not_le.mpr (div_pos hy hp)), Real.rpow_def_of_pos (by norm_num)]
      congr 1
      field_simp
    rw [local_seed (by linarith [hx.1]) (by linarith [hx.2]), seed, hg x hx.1,
      hg _ (sub_pos.mpr hx.2)]
  · rintro x ⟨h,h'⟩
    rcases h'.eq_or_lt with rfl|hh
    · norm_num [bump, seed_zero 0 (Or.inl le_rfl)]
    rw [local_seed (by linarith) hh, seed_zero _ (Or.inr h)]

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Flat
