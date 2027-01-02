import Mathlib

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Measurable

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

lemma sums {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x + g x) := by
  apply measurable_of_Ioi
  intro t
  have eq : (fun x => f x + g x) ⁻¹' Ioi t =
      ⋃ q : ℚ, {x | (q:ℝ) < f x} ∩ {x | t - q < g x} := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨q,a,b⟩ := exists_rat_btwn (show t - g x < f x by linarith)
      exact ⟨q,b,by linarith⟩
    · rintro ⟨q,a,b⟩
      linarith
  rw [eq]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_lt measurable_const hf).inter (measurableSet_lt measurable_const hg)

lemma arithmetic (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Measurable (f+g) ∧ Measurable (f*g) ∧ Measurable (fun x => max (f x) (g x)) ∧
      Measurable (φ ∘ f) := by
  refine ⟨sums hf hg, ?_, ?_, hφ.measurable.comp hf⟩
  · have eq : f*g = fun x => (1/4:ℝ) * ((f x+g x)^2 - (f x + -g x)^2) := by
      funext x
      rw [Pi.mul_apply]
      ring
    rw [eq]
    have h : Measurable (fun x => (f x+g x)^2 - (f x + -g x)^2) :=
      ((sums hf hg).pow_const 2).sub ((sums hf hg.neg).pow_const 2)
    exact h.const_mul (1/4:ℝ)
  · apply measurable_of_Ioi
    intro t
    have eq : (fun x => max (f x) (g x)) ⁻¹' Ioi t = f ⁻¹' Ioi t ∪ g ⁻¹' Ioi t := by
      ext; simp [lt_max_iff]
    rw [eq]
    exact (hf measurableSet_Ioi).union (hg measurableSet_Ioi)

lemma limits (f : ℕ → X → EReal) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ⨆ n, f n x) ∧ Measurable (fun x => ⨅ n, f n x) ∧
    Measurable (fun x => limsup (fun n => f n x) atTop) ∧
    Measurable (fun x => liminf (fun n => f n x) atTop) ∧
    MeasurableSet {x | ∃ l : EReal, Tendsto (fun n => f n x) atTop (𝓝 l)} := by
  let L (x : X) := liminf (fun n => f n x) atTop
  let U (x : X) := limsup (fun n => f n x) atTop
  have ml : Measurable L := by
    simp only [L, liminf_eq_iSup_iInf_of_nat']
    exact Measurable.iSup fun n => Measurable.iInf fun i => hf (i+n)
  have mu : Measurable U := by
    simp only [U, limsup_eq_iInf_iSup_of_nat']
    exact Measurable.iInf fun n => Measurable.iSup fun i => hf (i+n)
  refine ⟨Measurable.iSup hf, Measurable.iInf hf, mu, ml, ?_⟩
  apply MeasurableSet.of_compl
  have eq : {x | ∃ l : EReal, Tendsto (fun n => f n x) atTop (𝓝 l)}ᶜ =
      ⋃ q : ℚ, {x | L x < (q:ℝ)} ∩ {x | ((q:ℝ) : EReal) < U x} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      ← EReal.lt_iff_exists_rat_btwn]
    constructor
    · intro h
      apply lt_of_le_of_ne (show L x ≤ U x from liminf_le_limsup)
      exact fun he => h ⟨U x, tendsto_of_liminf_eq_limsup he rfl⟩
    · rintro h ⟨a,ha⟩
      exact h.ne (ha.liminf_eq.trans ha.limsup_eq.symm)
  rw [eq]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_lt ml measurable_const).inter (measurableSet_lt measurable_const mu)

noncomputable section

def cap (n : ℕ) (u : ℝ≥0∞) := (min u n).toReal

def grid (n : ℕ) (u : ℝ≥0∞) := ⌊(2:ℝ)^n * cap n u⌋₊

def floorStep (n : ℕ) (u : ℝ≥0∞) : ℝ := grid n u / (2:ℝ)^n

lemma cap_le (n : ℕ) (u : ℝ≥0∞) : cap n u ≤ n := by
  simpa only [cap, ENNReal.toReal_natCast] using
    (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right u n))

def steps (f : X → ℝ≥0∞) (hf : Measurable f) (n : ℕ) : SimpleFunc X ℝ≥0∞ where
  toFun x := ENNReal.ofReal (floorStep n (f x))
  measurableSet_fiber' y := by
    have hc : Measurable (fun x => cap n (f x)) := (hf.min measurable_const).ennreal_toReal
    have hg : Measurable (fun x => grid n (f x)) := (hc.const_mul ((2:ℝ)^n)).nat_floor
    have h : Measurable (fun x => (grid n (f x) : ℝ)) :=
      (measurable_of_countable (f := fun m : ℕ => (m:ℝ))).comp hg
    exact (h.div_const ((2:ℝ)^n)).ennreal_ofReal (measurableSet_singleton y)
  finite_range' := by
    let B := ⌊(2:ℝ)^n * n⌋₊
    refine ((finite_Iic B).image (fun k : ℕ => ENNReal.ofReal (k / (2:ℝ)^n))).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨grid n (f x), Nat.floor_mono (mul_le_mul_of_nonneg_left (cap_le n _) (by positivity)), rfl⟩

lemma grid_mono (n : ℕ) (u : ℝ≥0∞) : 2 * grid n u ≤ grid (n+1) u := by
  have hc : cap n u ≤ cap (n+1) u := by
    apply ENNReal.toReal_mono (ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top _)))
    gcongr
    omega
  have a : (grid n u : ℝ) ≤ 2^n * cap n u :=
    Nat.floor_le (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  apply Nat.le_floor
  push_cast
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [mul_assoc]; gcongr)

lemma step_mono (f : X → ℝ≥0∞) (hf : Measurable f) : Monotone (steps f hf) := by
  apply monotone_nat_of_le_succ
  intro n x
  apply ENNReal.ofReal_le_ofReal
  unfold floorStep
  rw [pow_succ', div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast grid_mono n (f x)) (by positivity)

lemma error (n : ℕ) (u : ℝ≥0∞) (hu : u ≤ n) :
    dist u.toReal (floorStep n u) < ((2:ℝ)⁻¹)^n := by
  have e : cap n u = u.toReal := by rw [cap, min_eq_left hu]
  rw [Real.dist_eq, floorStep, grid, e, inv_pow]
  have h := Nat.floor_le (show 0 ≤ (2:ℝ)^n * u.toReal by positivity)
  have he := Nat.lt_floor_add_one ((2:ℝ)^n * u.toReal)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ ((2:ℝ)^n)])))]
  field_simp
  rw [mul_comm ((2:ℝ)^n)] at he
  linarith

lemma approx_limit (u : ℝ≥0∞) :
    Tendsto (fun n => ENNReal.ofReal (floorStep n u)) atTop (𝓝 u) := by
  by_cases hu : u = ∞
  · subst u
    apply ENNReal.tendsto_nat_nhds_top.congr'
    exact Eventually.of_forall fun n => by
      have e : grid n ∞ = 2^n * n := by
        rw [grid,cap,min_eq_right le_top,ENNReal.toReal_natCast,
          show (2:ℝ)^n * n = ((2^n * n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      simp [floorStep,e,mul_div_cancel_left₀]
  obtain ⟨N,hN⟩ := exists_nat_gt u.toReal
  have hn : u ≤ N := by
    simpa [ENNReal.ofReal_toReal hu] using ENNReal.ofReal_le_ofReal hN.le
  have h : Tendsto (fun n => floorStep n u) atTop (𝓝 u.toReal) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop N, (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).eventually (gt_mem_nhds hε)] with n a b
    rw [dist_comm]
    exact (error n u (hn.trans (Nat.cast_le.mpr a))).trans b
  simpa only [ENNReal.ofReal_toReal hu] using ENNReal.tendsto_ofReal h

lemma approximation (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∃ s : ℕ → SimpleFunc X ℝ≥0∞, Monotone s ∧ (∀ n x, s n x ≠ ∞) ∧
      (∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x))) ∧
      ((∃ B : ℕ, ∀ x, f x ≤ B) →
        TendstoUniformly (fun n x => (s n x).toReal) (fun x => (f x).toReal) atTop) := by
  refine ⟨steps f hf, step_mono f hf, fun _ _ => ENNReal.ofReal_ne_top,
    fun x => approx_limit (f x), ?_⟩
  rintro ⟨B,hB⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop B, (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).eventually (gt_mem_nhds hε)] with n a b x
  change dist (f x).toReal (ENNReal.ofReal (floorStep n (f x))).toReal < ε
  rw [ENNReal.toReal_ofReal (by unfold floorStep; positivity)]
  exact (error n (f x) ((hB x).trans (Nat.cast_le.mpr a))).trans b

theorem measurable :
    (∀ f g : X → ℝ, Measurable f → Measurable g → ∀ φ : ℝ → ℝ, Continuous φ →
      Measurable (f+g) ∧ Measurable (f*g) ∧ Measurable (fun x => max (f x) (g x)) ∧
        Measurable (φ ∘ f)) ∧
    (∀ f : ℕ → X → EReal, (∀ i, Measurable (f i)) →
      Measurable (fun x => ⨆ n, f n x) ∧ Measurable (fun x => ⨅ n, f n x) ∧
      Measurable (fun x => limsup (fun n => f n x) atTop) ∧
      Measurable (fun x => liminf (fun n => f n x) atTop) ∧
      MeasurableSet {x | ∃ l : EReal, Tendsto (fun n => f n x) atTop (𝓝 l)}) ∧
    (∀ f : X → ℝ≥0∞, Measurable f →
      ∃ s : ℕ → SimpleFunc X ℝ≥0∞, Monotone s ∧ (∀ n x, s n x ≠ ∞) ∧
        (∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x))) ∧
        ((∃ B : ℕ, ∀ x, f x ≤ B) →
          TendstoUniformly (fun n x => (s n x).toReal) (fun x => (f x).toReal) atTop)) :=
  ⟨arithmetic, limits, approximation⟩

end
end Arche.Lessons.Astra.AnaIntegrateAnalysis1.Measurable
