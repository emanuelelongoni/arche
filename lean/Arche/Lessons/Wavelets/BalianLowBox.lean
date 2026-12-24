import Arche.Lessons.FourierSeries.Parseval
import Arche.Lessons.Wavelets.Uncertainty

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.BalianLowBox

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.Uncertainty

/-- The shifted waves `g_{m,n}(x) = e^{2πimx} g(x-n)`, for `p = (m,n)`. -/
def gab (g : ℝ → ℂ) (p : ℤ × ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * π * I * p.1 * x) * g (x - p.2)

lemma osc_norm (m : ℤ) (x : ℝ) : ‖Complex.exp (2 * π * I * m * x)‖ = 1 := by
  simpa using wave_unit m x

lemma osc_cont (m : ℤ) : Continuous fun x : ℝ => Complex.exp (2 * π * I * m * x) := by fun_prop

lemma gab_memLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) (p : ℤ × ℤ) : MemLp (gab g p) 2 volume :=
  unit_mul (osc_cont p.1) (osc_norm p.1)
    (hg.comp_measurePreserving (measurePreserving_sub_right volume (p.2 : ℝ)))

/-- The family in `L²(ℝ)`. -/
def vec {g : ℝ → ℂ} (hg : MemLp g 2 volume) (p : ℤ × ℤ) : L2 := (gab_memLp hg p).toLp _

lemma inner_vec {g : ℝ → ℂ} (hg : MemLp g 2 volume) (p : ℤ × ℤ) (u : L2) :
    inner ℂ (vec hg p) u = ∫ x, u x * conj (gab g p x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(gab_memLp hg p).coeFn_toLp] with x h
  rw [show vec hg p x = _ from h, RCLike.inner_apply]

/-- The function that is one on `[0,1)`. -/
def window : ℝ → ℂ := (Ico (0:ℝ) 1).indicator fun _ => 1

lemma window2 : MemLp window 2 volume :=
  memLp_indicator_const (μ := volume) 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ)
    (Or.inr (by simp))

lemma window_shift (n : ℤ) (x : ℝ) : window (x - n) = (Ico (n:ℝ) (n+1)).indicator (fun _ => 1) x := by
  simp only [window, indicator, mem_Ico, sub_nonneg, sub_lt_iff_lt_add']

/-- A product with `g_{m,n}` is an integral over `[n,n+1)`. -/
lemma inner_window (m n : ℤ) (u : ℝ → ℂ) :
    (∫ x, u x * conj (gab window (m,n) x)) =
      ∫ x in (n:ℝ)..n+1, u x * Complex.exp (2 * π * I * (-m : ℤ) * x) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico]
  congr 1; funext x
  rw [gab, window_shift]
  by_cases h : x ∈ Ico (n:ℝ) (n+1)
  · rw [indicator_of_mem h, indicator_of_mem h, mul_one, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    push_cast; ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

/-- For fixed `n` the functions are orthonormal; for different `n` the supports are disjoint. -/
lemma window_orth : Orthonormal ℂ (vec window2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨m, n⟩ ⟨m', n'⟩
  have e : inner ℂ (vec window2 (m,n)) (vec window2 (m',n')) =
      ∫ x, gab window (m',n') x * conj (gab window (m,n) x) := by
    rw [inner_vec]
    apply integral_congr_ae
    filter_upwards [(gab_memLp window2 (m',n')).coeFn_toLp] with x h
    rw [show vec window2 (m',n') x = _ from h]
  rw [e]
  by_cases hn : n = n'
  · subst hn
    rw [inner_window]
    have c : (∫ x in (n:ℝ)..n+1, gab window (m',n) x * Complex.exp (2 * π * I * (-m : ℤ) * x)) =
        ∫ x in (n:ℝ)..n+1, Complex.exp (2 * π * I * ((m' - m : ℤ) : ℝ) * x) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      simp only [gab, window_shift, indicator_of_mem hx, mul_one]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [c]
    by_cases hm : m = m'
    · subst hm; simp
    · have z : ((m' - m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hm)
      have h := wave_integral n (n+1) _ z
      have per (j : ℤ) : Complex.exp (2 * π * I * (j : ℝ) * ((m' - m : ℤ) : ℝ)) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨j * (m' - m), by push_cast; ring⟩
      have p1 := per (n+1)
      push_cast at p1
      have p0 := per n
      push_cast at p0 h
      rw [p1, p0, sub_self] at h
      have z' : (2 * π * I * ((m':ℂ) - m)) ≠ 0 := by
        have : ((m':ℂ) - m) ≠ 0 := by exact_mod_cast z
        simp [this, Real.pi_ne_zero]
      push_cast
      rw [(mul_eq_zero.mp h).resolve_right z', ite_eq_right (by simp [hm])]
  · rw [ite_eq_right (by simp [hn])]
    have zero (x : ℝ) : gab window (m',n') x * conj (gab window (m,n) x) = 0 := by
      simp only [gab, window_shift]
      by_cases h : x ∈ Ico (n:ℝ) (n+1)
      · have h' : x ∉ Ico (n':ℝ) (n'+1) := by
          rintro ⟨a, b⟩
          apply hn
          have h1 : n < n' + 1 := by exact_mod_cast h.1.trans_lt b
          have h2 : n' < n + 1 := by exact_mod_cast a.trans_lt h.2
          omega
        rw [indicator_of_notMem h']; simp
      · rw [indicator_of_notMem h]; simp
    simp [zero]

open FourierSeries.Bessel in
/-- On the circle: combinations of waves come near to each continuous function, and these are
dense, so a function perpendicular to all waves is zero. -/
lemma circle_total (w : Lp ℂ 2 μ) (h : ∀ m : ℤ, inner ℂ (L (e m)) w = 0) : w = 0 := by
  have hL (f : F) : inner ℂ (L f) w = 0 := by
    have hp (N : ℕ) : inner ℂ (L (poly (FourierSeries.Fejer.band N) (a f))) w = 0 := by
      simp only [poly, map_sum, map_smul, sum_inner, inner_smul_left, h, mul_zero,
        Finset.sum_const_zero]
    have t : Tendsto (fun N => L (poly (FourierSeries.Fejer.band N) (a f))) atTop (𝓝 (L f)) := by
      have c := (FourierSeries.Parseval.byBest f f).2.2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine c.congr fun N => ?_
      rw [FourierSeries.Parseval.err, map_sub, norm_sub_rev]
    have t' := t.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w))
    simp only [hp] at t'
    exact tendsto_nhds_unique t' tendsto_const_nhds |>.symm ▸ rfl
  have d : DenseRange L := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  have : inner ℂ w w = 0 :=
    d.induction_on (p := fun v => inner ℂ v w = 0) w
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hL
  exact inner_self_eq_zero.mp this

/-- A function that is perpendicular to the waves on one interval vanishes there. -/
lemma interval_total {u : ℝ → ℂ} (hu : MemLp u 2 volume) (n : ℤ)
    (h : ∀ m : ℤ, (∫ x in (n:ℝ)..n+1, u x * Complex.exp (2 * π * I * (-m : ℤ) * x)) = 0) :
    ∀ᵐ x, x ∈ Ioc (n:ℝ) (n+1) → u x = 0 := by
  have hl : MemLp u 2 (volume.restrict (Ioc (n:ℝ) (n+1))) := hu.restrict _
  have h2 := hl.memLp_liftIoc.haarAddCircle
  have z : h2.toLp _ = 0 := by
    refine circle_total _ fun m => ?_
    rw [L2.inner_def]
    trans ∫ y, AddCircle.fourier (-m) y * AddCircle.liftIoc 1 (n:ℝ) u y
        ∂(AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))
    · apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        AddCircle.haarAddCircle (AddCircle.fourier (T := 1) m)] with y h3 h4
      rw [h3, RCLike.inner_apply, show FourierSeries.Bessel.L (FourierSeries.Bessel.e m) y = _ from h4,
        AddCircle.fourier_neg, mul_comm]
    · rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.intervalIntegral_preimage 1 (n:ℝ),
        ← h m]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [uIoc_of_le (by linarith)] at hx
      rw [AddCircle.liftIoc_coe_apply hx, AddCircle.fourier_coe_apply, mul_comm]
      congr 2; push_cast; ring
  have z' : AddCircle.liftIoc 1 (n:ℝ) u =ᵐ[(volume : Measure (AddCircle (1:ℝ)))] 0 := by
    have e := h2.coeFn_toLp
    rw [z] at e
    have e' := e.symm.trans (Lp.coeFn_zero ℂ 2 _)
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure e' _
  have pull := (AddCircle.measurePreserving_mk (1:ℝ) (n:ℝ)).quasiMeasurePreserving.ae z'
  rw [ae_restrict_iff' measurableSet_Ioc] at pull
  filter_upwards [pull] with x hx hm
  have := hx hm
  rwa [AddCircle.liftIoc_coe_apply hm] at this

lemma window_total : ⊤ ≤ (Submodule.span ℂ (Set.range (vec window2))).topologicalClosure := by
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  have perp (p : ℤ × ℤ) : inner ℂ (vec window2 p) u = 0 :=
    (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span (mem_range_self p))
  have each (n : ℤ) := interval_total (Lp.memLp u) n fun m => by
    rw [← inner_window, ← inner_vec window2]; exact perp (m,n)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr each, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h h0
  rw [h0]
  refine h (⌈x⌉ - 1) ⟨?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one x]
  · push_cast; linarith [Int.le_ceil x]

/-- ana.wavelets.balian-low.proof, step 1. -/
theorem box : Orthonormal ℂ (vec window2) ∧
    ⊤ ≤ (Submodule.span ℂ (Set.range (vec window2))).topologicalClosure :=
  ⟨window_orth, window_total⟩

end
end Arche.Lessons.Wavelets.BalianLowBox
