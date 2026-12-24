import Arche.Lessons.ProbDonsker.Shared

/-! The first time at which a Brownian path is in a closed set, and `prob.brownian.exit`,
which the proof of the embedding cites. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Exit
open Shared

/-- The first time at which the path is in `K`; it is `∞` if there is none. -/
def hit (K : Set ℝ) (w : Traj) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : w t ∈ K), (t : ℝ≥0∞)

variable {K : Set ℝ}

lemma hit_le {w : Traj} {t : ℝ≥0} (h : w t ∈ K) : hit K w ≤ t := iInf₂_le t h

lemma lt_hit (hK : IsClosed K) (w : Traj) (t : ℝ≥0) :
    (t : ℝ≥0∞) < hit K w ↔ ∀ s ≤ t, w s ∉ K := by
  refine ⟨fun h s hs hw => ?_, fun h => ?_⟩
  · exact absurd (h.trans_le (hit_le hw)) (not_lt.2 (by exact_mod_cast hs))
  · have hn : ∀ᶠ s in 𝓝 t, w s ∉ K := (hK.isOpen_compl.preimage w.continuous).mem_nhds (h t le_rfl)
    obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds hn ⟨t + 1, by simp⟩
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hu) (le_iInf₂ fun s hs => ?_)
    rw [ENNReal.coe_le_coe]
    by_contra hsu
    rcases le_total s t with h1 | h1
    · exact h s h1 hs
    · exact hu' ⟨h1, not_le.1 hsu⟩ hs

lemma hit_mem (hK : IsClosed K) {w : Traj} (h : hit K w < ∞) : w (hit K w).toNNReal ∈ K := by
  by_contra hc
  have e : ((hit K w).toNNReal : ℝ≥0∞) = hit K w := ENNReal.coe_toNNReal h.ne
  refine absurd ((lt_hit hK w (hit K w).toNNReal).2 fun s hs hw => ?_) (by rw [e]; exact lt_irrefl _)
  rcases hs.lt_or_eq with h1 | h1
  · have := hit_le hw
    rw [← e, ENNReal.coe_le_coe] at this
    exact absurd h1 (not_lt.2 this)
  · exact hc (h1 ▸ hw)

lemma known_hit (hK : IsClosed K) : Known (hit K) (hit K) := by
  intro t w w' h hw
  have e : ((hit K w).toNNReal : ℝ≥0∞) = hit K w := ENNReal.coe_toNNReal (h.trans_le le_top).ne
  have hle : (hit K w).toNNReal ≤ t := by rw [← ENNReal.coe_le_coe, e]; exact h.le
  have h1 : hit K w' ≤ hit K w := by
    conv_rhs => rw [← e]
    refine hit_le ?_
    rw [← hw _ hle]
    exact hit_mem hK (h.trans_le le_top)
  refine le_antisymm h1 ?_
  have h2 : hit K w' < ∞ := h1.trans_lt (h.trans_le le_top)
  have e' : ((hit K w').toNNReal : ℝ≥0∞) = hit K w' := ENNReal.coe_toNNReal h2.ne
  rw [← e']
  refine hit_le ?_
  rw [hw _ (by rw [← ENNReal.coe_le_coe, e']; exact h1.trans h.le)]
  exact hit_mem hK h2

lemma known_eval {T : Traj → ℝ≥0∞} (hT : Known T T) :
    Known T (fun w => w (T w).toNNReal) := by
  intro t w w' h hw
  simp only [hT t w w' h hw]
  refine (hw _ ?_).symm
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (h.trans_le le_top).ne]
  exact h.le

lemma known_min {T : Traj → ℝ≥0∞} (hT : Known T T) (N : ℝ≥0) :
    Known (fun w => min (T w) N) (fun w => min (T w) N) := by
  intro t w w' h hw
  rcases lt_or_ge (T w) t with h1 | h1
  · simp only [hT t w w' h1 hw]
  · have h2 : (N : ℝ≥0∞) < t := by
      rcases min_lt_iff.1 h with h3 | h3
      · exact absurd h3 (not_lt.2 h1)
      · exact h3
    have h3 : (t : ℝ≥0∞) ≤ T w' := by
      by_contra hc
      have := hT t w' w (not_le.1 hc) fun s hs => (hw s hs).symm
      exact absurd h1 (not_le.2 (by rw [this]; exact not_le.1 hc))
    simp only [min_eq_right (h2.le.trans h1), min_eq_right (h2.le.trans h3)]

lemma measurable_eval : Measurable (fun p : ℝ≥0 × Traj => p.2 p.1) := by
  have : Continuous (fun p : ℝ≥0 × Traj => p.2 p.1) := by fun_prop
  exact this.measurable

lemma measurable_at {T : Traj → ℝ≥0∞} (hT : Measurable T) :
    Measurable (fun w : Traj => w (T w).toNNReal) :=
  measurable_eval.comp (hT.ennreal_toNNReal.prodMk measurable_id)

/-- The complement of the interval between `q.1` and `q.2`. -/
def out (q : ℝ × ℝ) : Set ℝ := {x | x ≤ q.1 ∨ q.2 ≤ x}

lemma isClosed_out (q : ℝ × ℝ) : IsClosed (out q) :=
  (isClosed_le continuous_id continuous_const).union (isClosed_le continuous_const continuous_id)

lemma measurable_hit_out : Measurable (fun p : (ℝ × ℝ) × Traj => hit (out p.1) p.2) := by
  refine measurable_of_Ioi fun a => ?_
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    refine IsOpen.measurableSet (isOpen_iff_eventually.2 fun p hp => ?_)
    have hp' := (lt_hit (isClosed_out _) _ _).1 hp
    have : ∀ s ∈ Icc 0 t, ∀ᶠ z : ((ℝ × ℝ) × Traj) × ℝ≥0 in 𝓝 (p, s), z.1.2 z.2 ∉ out z.1.1 := by
      intro s hs
      have h1 : Continuous (fun z : ((ℝ × ℝ) × Traj) × ℝ≥0 => z.1.2 z.2) := by fun_prop
      have h2 := hp' s hs.2
      simp only [out, mem_ofPred_eq, not_or, not_le] at h2 ⊢
      have h3 : Continuous (fun z : ((ℝ × ℝ) × Traj) × ℝ≥0 => z.1.1.1) := by fun_prop
      have h4 : Continuous (fun z : ((ℝ × ℝ) × Traj) × ℝ≥0 => z.1.1.2) := by fun_prop
      exact ((h3.tendsto (p, s)).eventually_lt (h1.tendsto (p, s)) h2.1).and
        ((h1.tendsto (p, s)).eventually_lt (h4.tendsto (p, s)) h2.2)
    filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (z : (ℝ × ℝ) × Traj) (s : ℝ≥0) => z.2 s ∉ out z.1) this] with z hz
    exact (lt_hit (isClosed_out _) _ _).2 fun s hs => hz s ⟨zero_le, hs⟩

lemma measurable_hit (hK : IsClosed K) : Measurable (hit K) := by
  refine measurable_of_Ioi fun a => ?_
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    have : hit K ⁻¹' Ioi (t : ℝ≥0∞) = {w : Traj | MapsTo w (Icc 0 t) Kᶜ} := by
      ext w
      exact (lt_hit hK w t).trans ⟨fun h s hs => h s hs.2, fun h s hs => h ⟨zero_le, hs⟩⟩
    rw [this]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hK.isOpen_compl).measurableSet

lemma integral_sq_wiener (t : ℝ≥0) : ∫ w : Traj, w t ^ 2 ∂wiener = t := by
  have h := brownian_wiener.hasLaw_eval t
  have h1 := h.variance_eq
  rw [variance_id_gaussianReal, variance_of_integral_eq_zero h.aemeasurable
    (brownian_wiener.integral_eval t)] at h1
  exact h1

lemma memLp_wiener (t : ℝ≥0) : MemLp (fun w : Traj => w t) 2 wiener :=
  (brownian_wiener.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- Mean and second moment of `B` at a bounded time that depends only on the past. -/
lemma wald {T : Traj → ℝ≥0∞} (hT : Measurable T) (hT' : Known T T) {N : ℝ≥0}
    (hN : ∀ w, T w ≤ N) {C : ℝ} (hC : ∀ᵐ w ∂wiener, |w (T w).toNNReal| ≤ C) :
    ∫ w, w (T w).toNNReal ∂wiener = 0 ∧
    ∫ w, w (T w).toNNReal ^ 2 ∂wiener = ∫ w, ((T w).toNNReal : ℝ) ∂wiener := by
  have hf : ∀ w, T w < ∞ := fun w => (hN w).trans_lt ENNReal.coe_lt_top
  have hN' : ∀ w, (T w).toNNReal ≤ N := fun w => by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hf w).ne]; exact hN w
  let Z : Traj → ℝ≥0 × ℝ := fun w => ((T w).toNNReal, w (T w).toNNReal)
  have hZ : Measurable Z := hT.ennreal_toNNReal.prodMk (measurable_at hT)
  have hZ' : Known T Z := fun t w w' h hw => by
    have h1 := hT' t w w' h hw
    have h2 := known_eval hT' t w w' h hw
    simp only [Z, h1]
    rw [Prod.mk.injEq]
    exact ⟨rfl, by simpa [h1] using h2⟩
  have hM := strong_markov hT hT' (ae_of_all _ hf) hZ hZ'
  have hpm : Measurable (fun w => (Z w, shift (T w).toNNReal w)) :=
    hZ.prodMk (measurable_shift.comp (hT.ennreal_toNNReal.prodMk measurable_id))
  let R : (ℝ≥0 × ℝ) × Traj → ℝ := fun p => p.2 (N - p.1.1)
  have hR : Measurable R := measurable_eval.comp
    ((measurable_const.sub measurable_fst.fst).prodMk measurable_snd)
  have hR2 : Integrable (fun p => R p ^ 2) ((wiener.map Z).prod wiener) := by
    rw [integrable_prod_iff (hR.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => (memLp_wiener (N - z.1)).integrable_sq, ?_⟩
    have e : (fun x : ℝ≥0 × ℝ => ∫ y : Traj, ‖R (x, y) ^ 2‖ ∂wiener)
        = fun x => ((N - x.1 : ℝ≥0) : ℝ) := by
      ext x
      simp only [norm_pow, Real.norm_eq_abs, sq_abs, R]
      exact integral_sq_wiener _
    rw [e]
    refine Integrable.of_bound (C := N) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast tsub_le_self
  have hRL : MemLp R 2 ((wiener.map Z).prod wiener) :=
    (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).2 hR2
  have hRi : Integrable R ((wiener.map Z).prod wiener) := hRL.integrable one_le_two
  have hZb : ∀ᵐ p ∂(wiener.map Z).prod wiener, ‖p.1.2‖ ≤ C := by
    have : ∀ᵐ z ∂(wiener.map Z), ‖z.2‖ ≤ C :=
      (ae_map_iff hZ.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 hC
    exact Measure.quasiMeasurePreserving_fst.ae this
  have hRZ : Integrable (fun p => p.1.2 * R p) ((wiener.map Z).prod wiener) :=
    hRi.bdd_mul (by fun_prop) hZb
  have hZi : Integrable (fun w => w (T w).toNNReal) wiener :=
    Integrable.of_bound (measurable_at hT).aestronglyMeasurable C hC
  have hZi2 : Integrable (fun w => w (T w).toNNReal ^ 2) wiener :=
    Integrable.of_bound ((measurable_at hT).pow_const 2).aestronglyMeasurable (C ^ 2) (by
      filter_upwards [hC] with w hw
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2)
  -- the three integrals of the part after `T`
  have back : ∀ {f : (ℝ≥0 × ℝ) × Traj → ℝ}, Measurable f →
      Integrable f ((wiener.map Z).prod wiener) →
      Integrable (fun w => f (Z w, shift (T w).toNNReal w)) wiener ∧
      ∫ w, f (Z w, shift (T w).toNNReal w) ∂wiener
        = ∫ w, ∫ y, f (Z w, y) ∂wiener ∂wiener := by
    intro f hf hfi
    rw [← hM] at hfi
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable hpm.aemeasurable).1 hfi, ?_⟩
    rw [← integral_map (f := f) hpm.aemeasurable hf.aestronglyMeasurable, hM,
      integral_prod _ (hM ▸ hfi)]
    have hg : StronglyMeasurable (Function.uncurry fun (x : ℝ≥0 × ℝ) (y : Traj) => f (x, y)) :=
      hf.stronglyMeasurable
    exact integral_map hZ.aemeasurable hg.integral_prod_right.aestronglyMeasurable
  have split : ∀ w : Traj, w N = w (T w).toNNReal + R (Z w, shift (T w).toNNReal w) := by
    intro w
    simp only [R, Z, shift_apply, add_tsub_cancel_of_le (hN' w)]
    ring
  obtain ⟨i1, j1⟩ := back hR hRi
  obtain ⟨i2, j2⟩ := back (hR.pow_const 2) hR2
  obtain ⟨i3, j3⟩ := back (f := fun p => p.1.2 * R p) (measurable_fst.snd.mul hR) hRZ
  have k1 : ∀ w, ∫ y, R (Z w, y) ∂wiener = 0 := fun w =>
    brownian_wiener.integral_eval (N - (T w).toNNReal)
  have k2 : ∀ w, ∫ y, R (Z w, y) ^ 2 ∂wiener = N - ((T w).toNNReal : ℝ) := fun w => by
    rw [← NNReal.coe_sub (hN' w)]; exact integral_sq_wiener (N - (T w).toNNReal)
  have hTi : Integrable (fun w => ((T w).toNNReal : ℝ)) wiener :=
    Integrable.of_bound hT.ennreal_toNNReal.coe_nnreal_real.aestronglyMeasurable N (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]; exact_mod_cast hN' w)
  simp only [k1, integral_zero] at j1
  simp only [k2, integral_sub (integrable_const _) hTi, integral_const, probReal_univ,
    one_smul] at j2
  simp only [integral_const_mul, k1, mul_zero, integral_zero] at j3
  constructor
  · have h := brownian_wiener.integral_eval N
    simp_rw [split] at h
    rwa [integral_add hZi i1, j1, add_zero] at h
  · have h := integral_sq_wiener N
    have e : ∀ w : Traj, w N ^ 2 = w (T w).toNNReal ^ 2
        + 2 * ((Z w).2 * R (Z w, shift (T w).toNNReal w))
        + R (Z w, shift (T w).toNNReal w) ^ 2 := by
      intro w; rw [split w]; ring
    have i3' : Integrable (fun w => 2 * ((Z w).2 * R (Z w, shift (T w).toNNReal w))) wiener :=
      i3.const_mul 2
    have i4 : Integrable (fun w : Traj => w (T w).toNNReal ^ 2
        + 2 * ((Z w).2 * R (Z w, shift (T w).toNNReal w))) wiener := hZi2.add i3'
    simp_rw [e] at h
    rw [integral_add i4 i2, integral_add hZi2 i3', integral_const_mul, j3, j2] at h
    linarith

/-- The first time at which the path is outside the interval between `u` and `v`. -/
def tau (q : ℝ × ℝ) : Traj → ℝ≥0∞ := hit (out q)

lemma measurable_tau (q : ℝ × ℝ) : Measurable (tau q) := measurable_hit (isClosed_out q)
lemma known_tau (q : ℝ × ℝ) : Known (tau q) (tau q) := known_hit (isClosed_out q)

/-- Up to the exit the path is in the closed interval. -/
lemma mem_Icc_tau {q : ℝ × ℝ} (h1 : q.1 ≤ 0) (h2 : 0 ≤ q.2) {w : Traj} (h0 : w 0 = 0) {t : ℝ≥0}
    (ht : t ≤ tau q w) : w t ∈ Icc q.1 q.2 := by
  rcases eq_or_ne t 0 with rfl | hne
  · rw [h0]; exact ⟨h1, h2⟩
  have hc : IsClosed (w ⁻¹' Icc q.1 q.2) := isClosed_Icc.preimage w.continuous
  have hs : Iio t ⊆ w ⁻¹' Icc q.1 q.2 := by
    intro s hs
    have : w s ∉ out q := fun h => by
      have := ht.trans (hit_le h)
      exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hs)
    simp only [out, mem_ofPred_eq, not_or, not_le] at this
    exact ⟨this.1.le, this.2.le⟩
  have := hc.closure_subset_iff.2 hs
  rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hne⟩] at this
  exact this self_mem_Iic

/-- At the exit the path is at one of the two ends: `tau` is the first time at which it is there. -/
lemma at_tau {q : ℝ × ℝ} (h1 : q.1 ≤ 0) (h2 : 0 ≤ q.2) {w : Traj} (h0 : w 0 = 0)
    (hf : tau q w < ∞) : w (tau q w).toNNReal = q.1 ∨ w (tau q w).toNNReal = q.2 := by
  have h3 := mem_Icc_tau h1 h2 h0 (t := (tau q w).toNNReal) (ENNReal.coe_toNNReal hf.ne).le
  rcases hit_mem (isClosed_out q) hf with h | h
  · exact Or.inl (le_antisymm h h3.1)
  · exact Or.inr (le_antisymm h3.2 h)

/-- `prob.brownian.exit`: the exit time is finite, `P(B_τ = v) = -u/(v-u)` and `E(τ) = -uv`. -/
theorem exit_law {q : ℝ × ℝ} (h1 : q.1 ≤ 0) (h2 : 0 < q.2) :
    (∀ᵐ w ∂wiener, tau q w < ∞) ∧
    wiener.real {w | w (tau q w).toNNReal = q.2} = -q.1 / (q.2 - q.1) ∧
    ∫⁻ w, tau q w ∂wiener = ENNReal.ofReal (-q.1 * q.2) := by
  set C := max (-q.1) q.2 with hCdef
  have hC0 : 0 ≤ C := h2.le.trans (le_max_right _ _)
  have habs : ∀ x ∈ Icc q.1 q.2, |x| ≤ C := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1, le_max_left (-q.1) q.2], hx.2.trans (le_max_right _ _)⟩
  let T : ℕ → Traj → ℝ≥0∞ := fun n w => min (tau q w) ((n : ℝ≥0) : ℝ≥0∞)
  have hTm : ∀ n, Measurable (T n) := fun n => (measurable_tau q).min measurable_const
  have hb : ∀ n, ∀ᵐ w ∂wiener, |w (T n w).toNNReal| ≤ C := by
    intro n
    filter_upwards [ae_zero] with w hw
    refine habs _ (mem_Icc_tau h1 h2.le hw ?_)
    exact ENNReal.coe_toNNReal_le_self.trans (min_le_left _ _)
  have hW := fun n : ℕ => wald (hTm n) (known_min (known_tau q) n) (N := n)
    (fun w => min_le_right _ _) (hb n)
  have hle : ∀ n, ∫⁻ w, T n w ∂wiener ≤ ENNReal.ofReal (C ^ 2) := by
    intro n
    have hfin : ∀ w, T n w ≠ ∞ := fun w =>
      ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
    have e : ∫⁻ w, T n w ∂wiener = ENNReal.ofReal (∫ w, ((T n w).toNNReal : ℝ) ∂wiener) := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (hfin w)]
      · refine Integrable.of_bound (C := n) ?_ (ae_of_all _ fun w => ?_)
        · exact (hTm n).ennreal_toNNReal.coe_nnreal_real.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          have : (T n w).toNNReal ≤ (n : ℝ≥0) := by
            rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin w)]; exact min_le_right _ _
          exact_mod_cast this
      · exact ae_of_all _ fun w => by positivity
    rw [e, ← (hW n).2]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∫ w, w (T n w).toNNReal ^ 2 ∂wiener ≤ ∫ _w : Traj, C ^ 2 ∂wiener := by
      refine integral_mono_ae ?_ (integrable_const _) ?_
      · refine Integrable.of_bound ((measurable_at (hTm n)).pow_const 2).aestronglyMeasurable
          (C ^ 2) ?_
        filter_upwards [hb n] with w hw
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2
      · filter_upwards [hb n] with w hw
        exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hw 2)
    simpa using this
  have hlimT : ∀ w, Tendsto (fun n => T n w) atTop (𝓝 (tau q w)) := by
    intro w
    have : Tendsto (fun n : ℕ => ((n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ∞) := by
      simpa using ENNReal.tendsto_nat_nhds_top
    simpa [T] using (tendsto_const_nhds (x := tau q w)).min this
  have hint : ∫⁻ w, tau q w ∂wiener ≤ ENNReal.ofReal (C ^ 2) := by
    calc ∫⁻ w, tau q w ∂wiener = ∫⁻ w, liminf (fun n => T n w) atTop ∂wiener :=
          lintegral_congr fun w => (hlimT w).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ w, T n w ∂wiener) atTop := lintegral_liminf_le hTm
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
          obtain ⟨n, hn⟩ := hb'.exists
          exact hn.trans (hle n)
  have hfin : ∀ᵐ w ∂wiener, tau q w < ∞ :=
    ae_lt_top (measurable_tau q) (hint.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hfin, ?_⟩
  -- for almost every path the bounded times are equal to `τ` from some `n` on
  have hev : ∀ᵐ w ∂wiener, ∀ᶠ n in atTop, T n w = tau q w := by
    filter_upwards [hfin] with w hw
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hw.ne
    filter_upwards [eventually_ge_atTop m] with n hn
    refine min_eq_left (hm.le.trans ?_)
    have : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
    simpa using this
  have hti : Integrable (fun w => ((tau q w).toNNReal : ℝ)) wiener :=
    integrable_toReal_of_lintegral_ne_top (measurable_tau q).aemeasurable
      (hint.trans_lt ENNReal.ofReal_lt_top).ne
  have a1 : ∫ w, w (tau q w).toNNReal ∂wiener = 0 := by
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (measurable_at (hTm n)).aestronglyMeasurable) (integrable_const _) hb ?_) ?_
    · filter_upwards [hev] with w hw
      exact tendsto_const_nhds.congr' (by filter_upwards [hw] with n hn; rw [hn])
    · simp_rw [fun n => (hW n).1]; exact tendsto_const_nhds
  have a2 : ∫ w, w (tau q w).toNNReal ^ 2 ∂wiener = ∫ w, ((tau q w).toNNReal : ℝ) ∂wiener := by
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
      (F := fun n w => w (T n w).toNNReal ^ 2)
      (fun n => ((measurable_at (hTm n)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_) ?_
    · filter_upwards [hb n] with w hw
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2
    · filter_upwards [hev] with w hw
      exact tendsto_const_nhds.congr' (by filter_upwards [hw] with n hn; rw [hn])
    · simp_rw [fun n => (hW n).2]
      refine tendsto_integral_of_dominated_convergence (fun w => ((tau q w).toNNReal : ℝ))
        (fun n => (hTm n).ennreal_toNNReal.coe_nnreal_real.aestronglyMeasurable) hti
        (fun n => ?_) ?_
      · filter_upwards [hfin] with w hw
        rw [Real.norm_of_nonneg (by positivity)]
        exact_mod_cast ENNReal.toNNReal_mono hw.ne (min_le_left _ _)
      · filter_upwards [hev] with w hw
        exact tendsto_const_nhds.congr' (by filter_upwards [hw] with n hn; rw [hn])
  set A : Set Traj := {w | w (tau q w).toNNReal = q.2} with hA
  have hAm : MeasurableSet A := measurable_at (measurable_tau q) (measurableSet_singleton q.2)
  have hval : ∀ᵐ w ∂wiener, w (tau q w).toNNReal
      = q.1 + A.indicator (fun _ => q.2 - q.1) w := by
    filter_upwards [hfin, ae_zero] with w hw h0
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]; have : w (tau q w).toNNReal = q.2 := h
      rw [this]; ring
    · rw [indicator_of_notMem h, add_zero]
      exact (at_tau h1 h2.le h0 hw).resolve_right h
  have hsum : ∀ c d : ℝ, ∫ w, (c + A.indicator (fun _ => d) w) ∂wiener
      = c + wiener.real A * d := by
    intro c d
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hAm),
      integral_indicator_const _ hAm]
    simp
  have hpos : 0 < q.2 - q.1 := by linarith
  have hp : wiener.real A = -q.1 / (q.2 - q.1) := by
    rw [integral_congr_ae hval, hsum] at a1
    rw [eq_div_iff hpos.ne']; linarith
  refine ⟨hp, ?_⟩
  have hsq : ∫ w, w (tau q w).toNNReal ^ 2 ∂wiener = -q.1 * q.2 := by
    have : ∀ᵐ w ∂wiener, w (tau q w).toNNReal ^ 2
        = q.1 ^ 2 + A.indicator (fun _ => q.2 ^ 2 - q.1 ^ 2) w := by
      filter_upwards [hval] with w hw
      rw [hw]
      by_cases h : w ∈ A
      · simp only [indicator_of_mem h]; ring
      · simp only [indicator_of_notMem h]; ring
    rw [integral_congr_ae this, hsum, hp]
    field_simp
    ring
  rw [← hsq, a2, ofReal_integral_eq_lintegral_ofReal hti (ae_of_all _ fun w => by positivity)]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with w hw
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hw.ne]

end Arche.Lessons.ProbDonsker.Exit
