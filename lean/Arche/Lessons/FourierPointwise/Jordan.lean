import Arche.Lessons.FourierPointwise.Dini

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.Jordan
open Shared Kernel

/-! Step 2: a small increasing function against the kernel. -/

/-- The bracket `[g(t) > u]` times the kernel. -/
def cut (g : ℝ → ℝ) (N : ℕ) (t u : ℝ) : ℝ := if u < g t then D N t else 0

/-- The set where `g > u` is an interval that ends at `δ`, so the inner integral is a difference
of two numbers in `[0,1]`. -/
lemma inner {g : ℝ → ℝ} (hg : Monotone g) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/2) (N : ℕ) (u : ℝ) :
    |∫ t in Ioc 0 δ, cut g N t u| ≤ 1 := by
  have key : ∃ c, 0 ≤ c ∧ c ≤ δ ∧ (∫ t in Ioc 0 δ, cut g N t u) = ∫ t in c..δ, D N t := by
    let T := {t | t ∈ Ioc 0 δ ∧ u < g t}
    rcases T.eq_empty_or_nonempty with e | ne
    · refine ⟨δ, h0.le, le_rfl, ?_⟩
      rw [intervalIntegral.integral_same]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ite_eq_right fun h => ?_
      exact (e ▸ (show t ∈ T from ⟨ht, h⟩) : t ∈ (∅ : Set ℝ))
    · have bdd : BddBelow T := ⟨0, fun t ht => ht.1.1.le⟩
      obtain ⟨t₀, ht₀⟩ := ne
      have c0 : 0 ≤ sInf T := le_csInf ⟨t₀, ht₀⟩ fun t ht => ht.1.1.le
      have c1 : sInf T ≤ δ := (csInf_le bdd ht₀).trans ht₀.1.2
      refine ⟨sInf T, c0, c1, ?_⟩
      rw [intervalIntegral.integral_of_le c1, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (sInf T))] with t ht
      have ht : t ≠ sInf T := ht
      by_cases a : t ∈ Ioc 0 δ
      · rw [indicator_of_mem a]
        by_cases b : u < g t
        · have : sInf T < t := lt_of_le_of_ne (csInf_le bdd ⟨a, b⟩) ht.symm
          rw [indicator_of_mem (show t ∈ Ioc (sInf T) δ from ⟨this, a.2⟩), cut, ite_eq_left b]
        · have : t ∉ Ioc (sInf T) δ := fun h => by
            obtain ⟨y, hy, hyt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ h.1
            exact b (hy.2.trans_le (hg hyt.le))
          rw [indicator_of_notMem this, cut, ite_eq_right b]
      · rw [indicator_of_notMem a, indicator_of_notMem fun h : t ∈ Ioc (sInf T) δ => a ⟨c0.trans_lt h.1, h.2⟩]
  obtain ⟨c, h2, h3, e⟩ := key
  have split := intervalIntegral.integral_add_adjacent_intervals
    ((D_cont N).intervalIntegrable (μ := volume) 0 c) ((D_cont N).intervalIntegrable c δ)
  have a := between N h0.le h1
  have b := between N h2 (h3.trans h1)
  have f := first_le N
  unfold P at a b f
  rw [e, abs_le]
  constructor <;> linarith

lemma outer (g : ℝ → ℝ) (N : ℕ) {ε t : ℝ} (h0 : 0 ≤ g t) (h1 : g t ≤ ε) :
    (∫ u in Ioc 0 ε, cut g N t u) = g t * D N t := by
  have e : (fun u => cut g N t u) = (Iio (g t)).indicator fun _ => D N t := by
    funext u; simp [cut, indicator]
  have s : Ioc 0 ε ∩ Iio (g t) = Ioo 0 (g t) := by
    ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans h1⟩, h.2⟩⟩
  rw [e, setIntegral_indicator measurableSet_Iio, s, setIntegral_const, Real.volume_real_Ioo_of_le h0]
  simp

lemma stepsGlobal {g : ℝ → ℝ} (hg : Monotone g) {δ ε : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/2) (he : 0 ≤ ε)
    (range : ∀ t ∈ Ioc 0 δ, 0 ≤ g t ∧ g t ≤ ε) (N : ℕ) : |∫ t in (0:ℝ)..δ, g t * D N t| ≤ ε := by
  have meas : Measurable (Function.uncurry (cut g N)) :=
    Measurable.ite (measurableSet_lt measurable_snd (hg.measurable.comp measurable_fst))
      ((D_cont N).measurable.comp measurable_fst) measurable_const
  have int : Integrable (Function.uncurry (cut g N))
      ((volume.restrict (Ioc 0 δ)).prod (volume.restrict (Ioc 0 ε))) := by
    refine Integrable.of_bound meas.aestronglyMeasurable (2 * N + 1) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, cut]
    split_ifs
    · exact D_le N _
    · simp; positivity
  have swap : (∫ t in (0:ℝ)..δ, g t * D N t) = ∫ u in Ioc 0 ε, ∫ t in Ioc 0 δ, cut g N t u := by
    rw [← integral_integral_swap int, intervalIntegral.integral_of_le h0.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      (outer g N (range t ht).1 (range t ht).2).symm
  rw [swap, ← intervalIntegral.integral_of_le he]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (C := 1)
    (f := fun u => ∫ t in Ioc 0 δ, cut g N t u) fun u _ => inner hg h0 h1 N u
  simpa [abs_of_nonneg he] using this

/-- Extend an increasing function on `(0, δ]` to the line. -/
lemma extend {g : ℝ → ℝ} {δ ε : ℝ} (hg : MonotoneOn g (Ioc 0 δ))
    (range : ∀ t ∈ Ioc 0 δ, 0 ≤ g t ∧ g t ≤ ε) (he : 0 ≤ ε) :
    ∃ G : ℝ → ℝ, Monotone G ∧ EqOn G g (Ioc 0 δ) := by
  refine ⟨fun t => if t ≤ 0 then 0 else if t ≤ δ then g t else ε, fun s t h => ?_, fun t ht => ?_⟩
  · simp only
    split_ifs with a b c d e
    all_goals first
      | exact le_rfl
      | exact he
      | (exfalso; linarith)
      | exact (range _ ⟨by linarith, by assumption⟩).1
      | exact (range _ ⟨by linarith, by assumption⟩).2
      | exact hg ⟨by linarith, by assumption⟩ ⟨by linarith, by assumption⟩ h
  · simp only
    rw [ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2]

lemma steps {g : ℝ → ℝ} {δ ε : ℝ} (hg : MonotoneOn g (Ioc 0 δ)) (h0 : 0 < δ) (h1 : δ ≤ 1/2)
    (range : ∀ t ∈ Ioc 0 δ, 0 ≤ g t ∧ g t ≤ ε) :
    IntervalIntegrable g volume 0 δ ∧ ∀ N, |∫ t in (0:ℝ)..δ, g t * D N t| ≤ ε := by
  have he : 0 ≤ ε := (range δ ⟨h0, le_rfl⟩).1.trans (range δ ⟨h0, le_rfl⟩).2
  obtain ⟨G, mono, eq⟩ := extend hg range he
  constructor
  · exact (mono.intervalIntegrable (μ := volume)).congr (by rw [uIoc_of_le h0.le]; exact eq)
  · intro N
    have := stepsGlobal mono h0 h1 he (fun t ht => by rw [eq ht]; exact range t ht) N
    have same : (∫ t in (0:ℝ)..δ, G t * D N t) = ∫ t in (0:ℝ)..δ, g t * D N t := by
      rw [intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h0.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [eq ht]
    rwa [same] at this

/-! Combinations of such functions. -/

/-- Integrals against all the kernels over short intervals are uniformly small. -/
def Small (φ : ℝ → ℂ) : Prop :=
  (∀ᶠ δ in 𝓝[>] (0:ℝ), IntervalIntegrable φ volume 0 δ) ∧
    ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ N, ‖∫ t in (0:ℝ)..δ, φ t * D N t‖ ≤ ε

/-- An increasing function with values `≥ 0` that tends to zero. -/
lemma small {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hg : MonotoneOn g (Ioc 0 r)) (h0 : ∀ t ∈ Ioc 0 r, 0 ≤ g t)
    (lim : Tendsto g (𝓝[>] 0) (𝓝 0)) : Small fun t => (g t : ℂ) := by
  have all : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), IntervalIntegrable g volume 0 δ ∧
      ∀ N, |∫ t in (0:ℝ)..δ, g t * D N t| ≤ ε := by
    intro ε he
    filter_upwards [lim.eventually (gt_mem_nhds he), Ioc_mem_nhdsGT hr,
      Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with δ h1 h2 h3
    refine steps (hg.mono (Ioc_subset_Ioc_right h2.2)) h2.1 h3.2 fun t ht => ?_
    have ht' : t ∈ Ioc 0 r := ⟨ht.1, ht.2.trans h2.2⟩
    exact ⟨h0 t ht', (hg ht' h2 ht.2).trans h1.le⟩
  refine ⟨(all 1 one_pos).mono fun δ h => ⟨h.1.1.ofReal, h.1.2.ofReal⟩, fun ε he => (all ε he).mono fun δ h N => ?_⟩
  have := h.2 N
  simp only [← Complex.ofReal_mul]
  rwa [intervalIntegral.integral_ofReal, Complex.norm_real]

lemma Small.add {φ ψ : ℝ → ℂ} (h : Small φ) (k : Small ψ) : Small fun t => φ t + ψ t := by
  refine ⟨by filter_upwards [h.1, k.1] with δ a b using a.add b, fun ε he => ?_⟩
  filter_upwards [h.1, k.1, h.2 (ε/2) (half_pos he), k.2 (ε/2) (half_pos he)] with δ a b c d N
  simp only [add_mul]
  rw [intervalIntegral.integral_add (a.mul_continuousOn (by fun_prop)) (b.mul_continuousOn (by fun_prop))]
  linarith [norm_add_le (∫ t in (0:ℝ)..δ, φ t * D N t) (∫ t in (0:ℝ)..δ, ψ t * D N t), c N, d N]

/-- The coefficients are `±1` and `±i`. -/
lemma Small.unit {φ : ℝ → ℂ} (h : Small φ) {c : ℂ} (hc : ‖c‖ = 1) : Small fun t => c * φ t := by
  refine ⟨h.1.mono fun δ a => a.const_mul c, fun ε he => (h.2 ε he).mono fun δ a N => ?_⟩
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul, norm_mul, hc, one_mul]
  exact a N

/-! Step 1: bounded variation and increasing functions. -/

/-- The variation up to `y`, and its difference with the function. -/
lemma split {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hu : BoundedVariationOn u (Icc a b)) :
    ∃ v₁ v₂ : ℝ → ℝ, MonotoneOn v₁ (Icc a b) ∧ MonotoneOn v₂ (Icc a b) ∧ ∀ y, u y = v₁ y - v₂ y :=
  ⟨variationOnFromTo u (Icc a b) a, variationOnFromTo u (Icc a b) a - u,
    variationOnFromTo.monotoneOn hu.locallyBoundedVariationOn ⟨le_rfl, hab⟩,
    variationOnFromTo.sub_self_monotoneOn hu.locallyBoundedVariationOn ⟨le_rfl, hab⟩,
    fun y => by simp⟩

/-- Limits from both sides, and the two brackets, for an increasing function. -/
lemma brackets {v : ℝ → ℝ} {x r : ℝ} (hr : 0 < r) (hv : MonotoneOn v (Icc (x - r) (x + r))) :
    ∃ p m : ℝ, Tendsto v (𝓝[>] x) (𝓝 p) ∧ Tendsto v (𝓝[<] x) (𝓝 m) ∧
      Small fun t => ((v (x + t) + v (x - t) - p - m : ℝ) : ℂ) := by
  have hx : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have right := (hv.mono (show Ioo x (x+r) ⊆ Icc (x-r) (x+r) from fun y hy =>
    ⟨by linarith [hy.1], hy.2.le⟩)).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr (by linarith))
    ⟨v x, by rintro _ ⟨y, hy, rfl⟩; exact hv hx ⟨by linarith [hy.1], hy.2.le⟩ hy.1.le⟩
  have left := (hv.mono (show Ioo (x-r) x ⊆ Icc (x-r) (x+r) from fun y hy =>
    ⟨hy.1.le, by linarith [hy.2]⟩)).tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr (by linarith))
    ⟨v x, by rintro _ ⟨y, hy, rfl⟩; exact hv ⟨hy.1.le, by linarith [hy.2]⟩ hx hy.2.le⟩
  set p := sInf (v '' Ioo x (x+r))
  set m := sSup (v '' Ioo (x-r) x)
  refine ⟨p, m, right, left, ?_⟩
  have g1 : Small fun t => ((v (x + t) - p : ℝ) : ℂ) := by
    refine small hr (fun s hs t ht h => ?_) (fun t ht => ?_) ?_
    · exact sub_le_sub_right (hv ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)) _
    · rw [sub_nonneg]
      refine le_of_tendsto right ?_
      filter_upwards [Ioc_mem_nhdsGT (show x < x + t by linarith [ht.1])] with y hy
      exact hv ⟨by linarith [hy.1], by linarith [hy.2, ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hy.2
    · have := right.comp (show Tendsto (fun t => x + t) (𝓝[>] 0) (𝓝[>] x) by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ => x + t).tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : 0 < t := ht
        simpa using this)
      simpa using this.sub_const p
  have g2 : Small fun t => ((m - v (x - t) : ℝ) : ℂ) := by
    refine small hr (fun s hs t ht h => ?_) (fun t ht => ?_) ?_
    · exact sub_le_sub_left (hv ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)) _
    · rw [sub_nonneg]
      refine ge_of_tendsto left ?_
      filter_upwards [Ico_mem_nhdsLT (show x - t < x by linarith [ht.1])] with y hy
      exact hv ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hy.1, ht.2], by linarith [hy.2]⟩ hy.1
    · have := left.comp (show Tendsto (fun t => x - t) (𝓝[>] 0) (𝓝[<] x) by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ => x - t).tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : 0 < t := ht
        simpa using this)
      simpa using this.const_sub m
  convert g1.add (g2.unit (c := -1) (by simp)) using 2 with t
  push_cast; ring

/-- A real function of bounded variation: four increasing functions of `t`. -/
lemma realPart {u : ℝ → ℝ} {x r : ℝ} (hr : 0 < r) (hu : BoundedVariationOn u (Icc (x - r) (x + r))) :
    ∃ p m : ℝ, Tendsto u (𝓝[>] x) (𝓝 p) ∧ Tendsto u (𝓝[<] x) (𝓝 m) ∧
      Small fun t => ((u (x + t) + u (x - t) - p - m : ℝ) : ℂ) := by
  obtain ⟨v₁, v₂, h₁, h₂, e⟩ := split (by linarith) hu
  obtain ⟨p₁, m₁, a₁, b₁, c₁⟩ := brackets hr h₁
  obtain ⟨p₂, m₂, a₂, b₂, c₂⟩ := brackets hr h₂
  have e' : u = fun y => v₁ y - v₂ y := funext e
  refine ⟨p₁ - p₂, m₁ - m₂, e' ▸ a₁.sub a₂, e' ▸ b₁.sub b₂, ?_⟩
  convert c₁.add (c₂.unit (c := -1) (by simp)) using 2 with t
  rw [e (x+t), e (x-t)]; push_cast; ring

/-! Step 3: the theorem. -/

/-- ana.fourier-pointwise.jordan.proof. Bounded variation near `x` gives the one-sided limits and
the convergence of the partial sums to their mean. -/
theorem jordan {f : ℝ → ℂ} (hf : Per f) {x r : ℝ} (hr : 0 < r)
    (hv : BoundedVariationOn f (Icc (x - r) (x + r))) :
    ∃ p m : ℂ, Tendsto f (𝓝[>] x) (𝓝 p) ∧ Tendsto f (𝓝[<] x) (𝓝 m) ∧
      Tendsto (fun N => S f N x) atTop (𝓝 ((p + m) / 2)) ∧
      (ContinuousAt f x → Tendsto (fun N => S f N x) atTop (𝓝 (f x))) := by
  obtain ⟨p₁, m₁, a₁, b₁, c₁⟩ := realPart hr
    ((Complex.reCLM.lipschitzWith).comp_boundedVariationOn hv)
  obtain ⟨p₂, m₂, a₂, b₂, c₂⟩ := realPart hr
    ((Complex.imCLM.lipschitzWith).comp_boundedVariationOn hv)
  let p : ℂ := p₁ + p₂ * Complex.I
  let m : ℂ := m₁ + m₂ * Complex.I
  have join {l : Filter ℝ} {q₁ q₂ : ℝ} (h₁ : Tendsto (Complex.reCLM ∘ f) l (𝓝 q₁))
      (h₂ : Tendsto (Complex.imCLM ∘ f) l (𝓝 q₂)) : Tendsto f l (𝓝 (q₁ + q₂ * Complex.I)) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp h₁).add
      (((Complex.continuous_ofReal.tendsto _).comp h₂).mul_const Complex.I)
    refine this.congr fun t => ?_
    simp [Complex.re_add_im]
  have right : Tendsto f (𝓝[>] x) (𝓝 p) := join a₁ a₂
  have left : Tendsto f (𝓝[<] x) (𝓝 m) := join b₁ b₂
  let s := (p + m) / 2
  have tiny : Small (phi f x s) := by
    convert c₁.add (c₂.unit (c := Complex.I) (by simp)) using 2 with t
    apply Complex.ext <;> simp [phi, s, p, m] <;> ring
  have main : Tendsto (fun N => S f N x) atTop (𝓝 s) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨δ, h1, h2⟩ := ((tiny.2 (ε/2) (half_pos he)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).exists
    have hi : IntegrableOn (fun t => phi f x s t / (Real.sin (π * t) : ℂ)) (Ioc δ (1/2)) := by
      refine ((hf.phi_int x s δ (1/2)).1.norm.div_const (2*δ)).mono' (Dini.quotient_meas hf x s _ _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have t0 := h2.1.trans ht.1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sin_pos t0 ht.2)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith [h2.1])
        (by linarith [two_t_le t0.le ht.2, ht.1])
    have far := Dini.sineLimit h2.1.le h2.2 hi
    filter_upwards [Metric.tendsto_nhds.mp far (ε/2) (half_pos he)] with N hN
    rw [dist_zero_right] at hN
    have i (a b : ℝ) : IntervalIntegrable (fun t => phi f x s t * D N t) volume a b :=
      (hf.phi_int x s a b).mul_continuousOn (by fun_prop)
    rw [dist_eq_norm, Dini.difference hf, ← intervalIntegral.integral_add_adjacent_intervals (i 0 δ) (i δ _)]
    linarith [norm_add_le (∫ t in (0:ℝ)..δ, phi f x s t * D N t) (∫ t in δ..(1/2), phi f x s t * D N t), h1 N]
  refine ⟨p, m, right, left, main, fun hc => ?_⟩
  have e1 := tendsto_nhds_unique right (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have e2 := tendsto_nhds_unique left (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have : s = f x := by simp only [s, e1, e2]; ring
  rwa [this] at main

end Arche.Lessons.FourierPointwise.Jordan
