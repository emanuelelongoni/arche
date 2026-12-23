import Arche.Lessons.SobolevSpaces.SobolevLines

/-!
A bounded sequence in `W^{1,p}_0(U)` without a subsequence that converges in `L^{p*}(U)`.
-/

namespace Arche.Lessons.SobolevSpaces.Bubbles
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Shared
open scoped ENNReal ContDiff Gradient

variable {n : ℕ} {U : Set (E n)}

/-- `f_j(x) = j^{n/p - 1} f(j(x - a))`. -/
noncomputable def shrink (p : ℝ) (f : E n → ℝ) (a : E n) (j : ℕ) (x : E n) : ℝ :=
  (j : ℝ) ^ (n / p - 1) * f ((j : ℝ) • (x - a))

/-- `f_j` is `0` outside of the ball with radius `r / j` around `a`. -/
lemma shrink_eq_zero {p r : ℝ} {f : E n → ℝ} (hf : IsTest (Metric.ball 0 r) f) (a : E n) {j : ℕ}
    (hj : 1 ≤ j) {x : E n} (hx : r / j ≤ ‖x - a‖) : shrink p f a j x = 0 := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  suffices h : f ((j : ℝ) • (x - a)) = 0 by rw [shrink, h, mul_zero]
  apply image_eq_zero_of_notMem_tsupport
  intro k
  have := mem_ball_zero_iff.mp (hf.supp k)
  rw [norm_smul, Real.norm_of_nonneg j0.le] at this
  rw [div_le_iff₀ j0] at hx
  linarith

lemma shrink_test {p r : ℝ} {f : E n → ℝ} (hf : IsTest (Metric.ball 0 r) f) {a : E n}
    (h : Metric.ball a r ⊆ U) {j : ℕ} (hj : 1 ≤ j) : IsTest U (shrink p f a j) := by
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have j0 : (0 : ℝ) < j := by linarith
  let K := (fun y : E n => a + (j : ℝ)⁻¹ • y) '' tsupport f
  have hK : IsCompact K := hf.compact.isCompact.image (by fun_prop)
  have sK : tsupport (shrink p f a j) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    refine ⟨(j : ℝ) • (x - a), ?_, ?_⟩
    · by_contra k
      exact hx (by simp [shrink, image_eq_zero_of_notMem_tsupport k])
    · simp [smul_smul, inv_mul_cancel₀ j0.ne']
  refine ⟨contDiff_const.mul (hf.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun x : E n => (j : ℝ) • (x - a))),
    hK.of_isClosed_subset (isClosed_tsupport _) sK, sK.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  apply h
  have := mem_ball_zero_iff.mp (hf.supp hy)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_of_nonneg j0.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ j1)).trans_lt this

/-- Step 1. The substitution `y = j(x - a)`. -/
lemma norms {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {f : E n → ℝ} (hf : IsTest univ f) (a : E n)
    {j : ℕ} (hj : 1 ≤ j) :
    eLpNorm (shrink p f a j) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (1 / j) * eLpNorm f (ENNReal.ofReal p) volume ∧
    eLpNorm (∇ (shrink p f a j)) (ENNReal.ofReal p) volume =
      eLpNorm (∇ f) (ENNReal.ofReal p) volume ∧
    eLpNorm (shrink p f a j) (ENNReal.ofReal (n * p / (n - p))) volume =
      eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have d0 : (0 : ℝ) < n - p := by linarith
  have s (q : ℝ) (hq : 0 < q) : eLpNorm (shrink p f a j) (ENNReal.ofReal q) volume =
      ENNReal.ofReal ((j : ℝ) ^ (n / p - 1 - n / q)) * eLpNorm f (ENNReal.ofReal q) volume := by
    have e : shrink p f a j = ((j : ℝ) ^ (n / p - 1)) • fun x => f ((j : ℝ) • (x - a)) := rfl
    rw [e, eLpNorm_const_smul, eLpNorm_rescale hf.smooth.continuous j0, ENNReal.toReal_ofReal hq.le,
      Real.eNorm_of_nonneg (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add j0]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [s p p0]
    congr 2
    rw [show (n : ℝ) / p - 1 - n / p = -1 by ring, Real.rpow_neg_one, one_div]
  · have e : ∇ (shrink p f a j) =
        ((j : ℝ) ^ (n / p - 1) * j) • fun x => ∇ f ((j : ℝ) • (x - a)) := by
      ext1 x
      exact grad_rescale (hf.smooth.differentiable (by simp)) _ _ a x
    rw [e, eLpNorm_const_smul, eLpNorm_rescale (continuous_grad (hf.smooth.of_le (by simp))) j0,
      ENNReal.toReal_ofReal p0.le, Real.eNorm_of_nonneg (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have : (j : ℝ) ^ ((n : ℝ) / p - 1) * j * (j : ℝ) ^ (-((n : ℝ) / p)) = 1 := by
      nth_rw 2 [← Real.rpow_one (j : ℝ)]
      rw [← Real.rpow_add j0, ← Real.rpow_add j0]
      ring_nf; simp
    rw [this]; simp
  · rw [s _ (by positivity)]
    have : (n : ℝ) / p - 1 - n / (n * p / (n - p)) = 0 := by field_simp; ring
    rw [this]; simp

/-- x.ana.sobolev.bubbles.solution. For `1 ≤ p < n` and every open nonempty `U` (bounded or not)
there is a sequence of test functions in `U` that is bounded in `W^{1,p}_0(U)`, has no subsequence
that converges in `L^{p*}(U)`, and tends to `0` in `L^p(U)`. -/
theorem bubbles {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ f : ℕ → E n → ℝ,
      (∀ j, HasGrad0 U (ENNReal.ofReal p) (f j) (∇ (f j))) ∧
      (∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ j, sobNorm U (ENNReal.ofReal p) (f j) (∇ (f j)) ≤ K) ∧
      (∀ σ : ℕ → ℕ, StrictMono σ → ¬ ∃ g : E n → ℝ,
        Tendsto (fun j => eLpNorm (f (σ j) - g) (ENNReal.ofReal (n * p / (n - p)))
          (volume.restrict U)) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (f j) (ENNReal.ofReal p) (volume.restrict U)) atTop (𝓝 0) := by
  have n0 : (0 : ℝ) < n := by linarith
  have d0 : (0 : ℝ) < n - p := by linarith
  obtain ⟨a, ha⟩ := ne
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨f, tf, nf⟩ := SobolevLines.exists_test (n := n) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr r0)
  have tf' : IsTest univ f := tf.mono (subset_univ _)
  let F (j : ℕ) := shrink p f a (j + 1)
  have tF (j) : IsTest U (F j) := shrink_test tf hr (by simp)
  have N (j : ℕ) := norms p1 pn tf' a (j := j + 1) (by simp)
  have res {q : ℝ≥0∞} (j) : eLpNorm (F j) q (volume.restrict U) = eLpNorm (F j) q volume :=
    eLpNorm_restrict_eq_of_support_subset (tF j).smooth.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans (tF j).supp)
  refine ⟨F, fun j => ⟨(tF j).hasGrad, fun _ => F j, fun _ => tF j, ?_⟩, ?_, ?_, ?_⟩
  · simp [SobTendsto, sobNorm]
  · refine ⟨eLpNorm f (ENNReal.ofReal p) volume + eLpNorm (∇ f) (ENNReal.ofReal p) volume,
      ENNReal.add_ne_top.mpr ⟨(tf.memLp volume).eLpNorm_ne_top,
        (tf.grad_memLp volume).eLpNorm_ne_top⟩, fun j => add_le_add ?_ ?_⟩
    · rw [res, (N j).1]
      refine mul_le_of_le_one_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_one (by positivity)]
      push_cast; linarith [j.cast_nonneg (α := ℝ)]
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (N j).2.1.le
  · -- Step 2
    rintro σ hσ ⟨g, hg⟩
    have q0 : ENNReal.ofReal (n * p / (n - p)) ≠ 0 := by
      have : 0 < n * p / (n - p) := by positivity
      simpa using this
    have gz : g =ᵐ[volume.restrict U] 0 := by
      obtain ⟨ν, hν, lν⟩ := (tendstoInMeasure_of_tendsto_eLpNorm q0 hg).exists_seq_tendsto_ae
      have : Nontrivial (E n) := by
        have : 0 < n := by exact_mod_cast n0
        have : Nonempty (Fin n) := ⟨⟨0, this⟩⟩
        infer_instance
      have na : ∀ᵐ x ∂(volume.restrict U), x ≠ a :=
        ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [lν, na] with x hx xa
      refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
      have pos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr xa)
      have big : Tendsto (fun i => ((σ (ν i) + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat 1).comp (hσ.comp hν).tendsto_atTop)
      filter_upwards [big.eventually_ge_atTop (r / ‖x - a‖)] with i hi
      refine (shrink_eq_zero tf a (by simp) ?_).symm
      rw [div_le_iff₀ (by positivity)]
      rwa [div_le_iff₀ pos, mul_comm] at hi
    have c (j) : eLpNorm (F (σ j) - g) (ENNReal.ofReal (n * p / (n - p))) (volume.restrict U) =
        eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume := by
      rw [← (N (σ j)).2.2, ← res]
      exact eLpNorm_congr_ae (by filter_upwards [gz] with x hx; simp [hx])
    simp only [c, tendsto_const_nhds_iff] at hg
    exact SobolevLines.norm_pos tf.smooth.continuous nf q0 hg
  · have l : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j + 1 : ℕ) : ℝ)) *
        eLpNorm f (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [ENNReal.ofReal_zero] at this
      have := ENNReal.Tendsto.mul_const this (.inr (tf.memLp (p := ENNReal.ofReal p) volume).eLpNorm_ne_top)
      simpa using this
    exact l.congr fun j => by rw [res]; exact (N j).1.symm

end Arche.Lessons.SobolevSpaces.Bubbles
