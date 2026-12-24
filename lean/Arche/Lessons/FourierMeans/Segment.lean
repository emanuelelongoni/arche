import Arche.Lessons.FourierMeans.Shared

/-!
# No restriction to a straight segment: stretch the function across the line
-/

open MeasureTheory Filter Topology Complex
open scoped SchwartzMap FourierTransform Real ENNReal

namespace Arche.Lessons.FourierMeans.Segment
noncomputable section

/-- `f_ε(x₁, x₂) = g(x₁) · ε g(ε x₂)` with `g(x) = e^(-π x²)`. -/
def test (ε : ℝ) : Plane → ℂ := tensor bell fun t => (ε : ℂ) * bell (ε * t)

lemma test_schwartz {ε : ℝ} (hε : 0 < ε) : ∃ f : 𝓢(Plane, ℂ), ⇑f = test ε := by
  obtain ⟨u, hu⟩ := exists_bell (z := 1) (by simp) 0 1
  obtain ⟨v, hv⟩ := exists_bell (z := ((ε ^ 2 : ℝ) : ℂ)) (by rw [ofReal_re]; positivity) 0 ε
  obtain ⟨f, hf⟩ := exists_tensor u v
  refine ⟨f, hf.trans ?_⟩
  rw [test, show (u : ℝ → ℂ) = bell by funext x; simp [hu, bell],
    show (v : ℝ → ℂ) = fun t => (ε : ℂ) * bell (ε * t) by
      funext x; simp only [hv, bell]; push_cast; ring_nf; simp]

/-- The transform is `ĝ(ξ₁) ĝ(ξ₂ / ε)`. -/
lemma transform {ε : ℝ} (hε : 0 < ε) (ξ : Plane) :
    𝓕 (test ε) ξ = bell (ξ 0) * bell (ξ 1 / ε) := by
  rw [test, fourier_tensor, fourier_stretch _ hε, fourier_bell]

/-- On the segment the transform is `e^(-π s²)` for every `ε`. -/
lemma on_segment {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 𝓕 (test ε) !₂[s, 0] = bell s := by
  rw [transform hε]; simp [bell]

lemma lower {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-2 * π) ≤ ∫ s in (0 : ℝ)..1, ‖𝓕 (test ε) !₂[s, 0]‖ ^ 2 := by
  simp_rw [on_segment hε, norm_bell]
  have h : ∫ _s in (0 : ℝ)..1, Real.exp (-2 * π) ≤ ∫ s in (0 : ℝ)..1, Real.exp (-π * s ^ 2) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
    push_cast
    nlinarith [Real.pi_pos]
  simpa using h

/-- `‖f_ε‖_p = ‖g‖_p · ε^(1-1/p) ‖g‖_p` for `1 < p < ∞`. -/
lemma norm_eq {ε p : ℝ} (hε : 0 < ε) (hp : 1 < p) :
    (∫ x, ‖test ε x‖ ^ p) ^ (1 / p) =
      (∫ s, ‖bell s‖ ^ p) ^ (1 / p) * (ε ^ (1 - 1 / p) * (∫ s, ‖bell s‖ ^ p) ^ (1 / p)) := by
  have h0 : 0 ≤ ∫ s, ‖bell s‖ ^ p := by positivity
  rw [test, integral_norm_tensor, integral_stretch _ hε, Real.mul_rpow h0 (by positivity),
    Real.mul_rpow (by positivity) h0, ← Real.rpow_mul hε.le]
  congr 3
  field_simp

/-- The norm tends to zero, for every exponent `p > 1`, the exponent `∞` included. -/
lemma norm_tendsto {p : ℝ≥0∞} (hp : 1 < p) :
    Tendsto (fun ε => (eLpNorm (test ε) p volume).toReal) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_ne p ∞ with rfl | ht
  · refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    obtain ⟨f, hf⟩ := test_schwartz hε
    rw [eLpNorm_exponent_top (hf ▸ f.continuous.aestronglyMeasurable)]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ?_)
    have h1 (t : ℝ) : ‖bell t‖ ≤ 1 := by
      rw [norm_bell]; exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])
    rw [test, tensor, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    calc _ ≤ 1 * (ε * 1) := by gcongr <;> exact h1 _
      _ = ε := by ring
  · have hq : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) ht).mpr hp
    set q := p.toReal
    let G := (∫ s, ‖bell s‖ ^ q) ^ (1 / q)
    have hr : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one (by linarith)]; exact hq
    have lim : Tendsto (fun ε : ℝ => G * (ε ^ (1 - 1 / q) * G)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hr.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const G |>.const_mul G
      rwa [Real.zero_rpow hr.ne', zero_mul, mul_zero] at this
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨f, hf⟩ := test_schwartz hε
    rw [← norm_eq hε hq, ← hf, MemLp.eLpNorm_eq_integral_rpow_norm (zero_lt_one.trans hp).ne' ht
      (f.memLp p (zero_lt_one.trans hp).ne' volume), ENNReal.toReal_ofReal (by positivity), one_div]

/-- ana.restriction.false-segment.witness. For no `p > 1` and no `C` is the mean square of the
transform over the segment bounded by the norm of the function. -/
theorem no_restriction : ¬ ∃ p : ℝ≥0∞, 1 < p ∧ ∃ C : ℝ, ∀ f : 𝓢(Plane, ℂ),
    (∫ s in (0 : ℝ)..1, ‖𝓕 (f : Plane → ℂ) !₂[s, 0]‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      C * (eLpNorm f p volume).toReal := by
  rintro ⟨p, hp, C, h⟩
  have lim : Tendsto (fun ε => C * (eLpNorm (test ε) p volume).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using (norm_tendsto hp).const_mul C
  have low : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-2 * π) ^ (1 / 2 : ℝ) ≤
      C * (eLpNorm (test ε) p volume).toReal := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨f, hf⟩ := test_schwartz hε
    have := h f
    rw [hf] at this
    exact (Real.rpow_le_rpow (Real.exp_pos _).le (lower hε) (by norm_num)).trans this
  exact (ge_of_tendsto lim low).not_gt (by positivity)

end
end Arche.Lessons.FourierMeans.Segment
