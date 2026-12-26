import Mathlib
import Arche.Lessons.Ergodic.Ergodic

/-!
Steps 1 and 2 of `ana.orbit-means.two-copies.proof`: if `T × T` is ergodic, the overlaps are close
to the products on average, and then a square integrable function that `T` turns is constant.

The inner product of Mathlib is linear in the second place, so `⟨f, g⟩` of the text is `⟪g, f⟫`.
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.TwoCopiesForward
open Arche.Lessons.Ergodic.Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- (b) The overlaps `μ(T⁻ⁱ(A) ∩ B)` differ little from `μ(A) μ(B)` on average. -/
def Weak (T : X → X) (μ : Measure X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
      |μ.real (T^[i] ⁻¹' A ∩ B) - μ.real A * μ.real B|) / n) atTop (𝓝 0)

/-- (c) A measurable `f : X → ℂ` with `∫ |f|² < ∞` and `f ∘ T = l f` almost everywhere for a number
`l` with `|l| = 1` is constant almost everywhere. -/
def Turn (T : X → X) (μ : Measure X) : Prop :=
  ∀ (f : X → ℂ) (l : ℂ), Measurable f → MemLp f 2 μ → ‖l‖ = 1 →
    (∀ᵐ x ∂μ, f (T x) = l * f x) → ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c

/-- Step 1, the inequality of Cauchy and Schwarz: if the squares of `b i` tend to `0` on average,
so do the `|b i|`. -/
lemma cauchySchwarz {b : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, b i ^ 2) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, |b i|) / n) atTop (𝓝 0) := by
  have s := h.sqrt
  rw [Real.sqrt_zero] at s
  refine squeeze_zero (fun n => by positivity) (fun n => Real.le_sqrt_of_sq_le ?_) s
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  have c := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => |b i|)
  simp only [Finset.card_range, sq_abs] at c
  rw [div_pow, div_le_div_iff₀ (by positivity) p]
  nlinarith

/-- Step 1: (a) implies (b). -/
theorem step1 [IsProbabilityMeasure μ] (ht : MeasurePreserving T μ μ)
    (h : Sets (Prod.map T T) (μ.prod μ)) : Weak T μ := by
  intro A B ha hb
  have hm : Means (Prod.map T T) (μ.prod μ) :=
    (equivalence (ht.prod ht)).2.mp ((equivalence (ht.prod ht)).1.mp h)
  have rects (i : ℕ) (C D C' D' : Set X) :
      (μ.prod μ).real ((Prod.map T T)^[i] ⁻¹' (C ×ˢ D) ∩ C' ×ˢ D') =
        μ.real (T^[i] ⁻¹' C ∩ C') * μ.real (T^[i] ⁻¹' D ∩ D') := by
    rw [Prod.map_iterate, preimage_prod_map_prod, prod_inter_prod, measureReal_prod_prod]
  set a : ℕ → ℝ := fun i => μ.real (T^[i] ⁻¹' A ∩ B) with ea
  set p := μ.real A * μ.real B with ep
  have first : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, a i) / n) atTop (𝓝 p) := by
    have := hm (A ×ˢ univ) (B ×ˢ univ) (ha.prod .univ) (hb.prod .univ)
    simpa only [rects, measureReal_prod_prod, preimage_univ, inter_univ, probReal_univ,
      mul_one] using this
  have second : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, a i ^ 2) / n) atTop (𝓝 (p ^ 2)) := by
    have := hm (A ×ˢ A) (B ×ˢ B) (ha.prod ha) (hb.prod hb)
    simp only [rects, measureReal_prod_prod] at this
    convert this using 2
    · simp only [ea, sq]
    · rw [ep]; ring
  refine cauchySchwarz (b := fun i => a i - p) ?_
  have t := (second.sub (first.const_mul (2 * p))).add_const (p ^ 2)
  rw [show p ^ 2 - 2 * p * p + p ^ 2 = 0 by ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have q : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∑ i ∈ Finset.range n, (a i - p) ^ 2 =
      ∑ i ∈ Finset.range n, a i ^ 2 - 2 * p * ∑ i ∈ Finset.range n, a i + n * p ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_range n,
      ← Finset.sum_const, Finset.card_range, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp

/-! ### Step 2 -/

/-- The operators `f ↦ f ∘ Tⁱ` of `L²`. -/
abbrev U (ht : MeasurePreserving T μ μ) (i : ℕ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (T^[i]) (ht.iterate i)

lemma U_apply (ht : MeasurePreserving T μ μ) (i : ℕ) (f : Lp ℂ 2 μ) :
    U ht i f =ᵐ[μ] fun x => f (T^[i] x) :=
  Lp.coeFn_compMeasurePreserving f (ht.iterate i)

variable [IsProbabilityMeasure μ]

/-- The function `1`. -/
def one (μ : Measure X) [IsProbabilityMeasure μ] : Lp ℂ 2 μ := Lp.const 2 μ 1

lemma one_apply : one μ =ᵐ[μ] fun _ => (1 : ℂ) := Lp.coeFn_const _ _ _

lemma norm_one : ‖one μ‖ = 1 := by
  simp [one, Lp.norm_const']

/-- `⟨f, 1⟩ = ∫ f`. -/
lemma inner_one (f : Lp ℂ 2 μ) : ⟪one μ, f⟫_ℂ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [one_apply (μ := μ)] with x hx
  rw [hx]
  simp

/-- `⟨Uⁱf, g⟩ - ∫ f · ∫ \overline g`. -/
def gap (ht : MeasurePreserving T μ μ) (i : ℕ) (f g : Lp ℂ 2 μ) : ℂ :=
  ⟪g, U ht i f⟫_ℂ - ⟪one μ, f⟫_ℂ * ⟪g, one μ⟫_ℂ

lemma gap_add_left (ht : MeasurePreserving T μ μ) (i : ℕ) (f f' g : Lp ℂ 2 μ) :
    gap ht i (f + f') g = gap ht i f g + gap ht i f' g := by
  simp only [gap, map_add, inner_add_right]
  ring

lemma gap_add_right (ht : MeasurePreserving T μ μ) (i : ℕ) (f g g' : Lp ℂ 2 μ) :
    gap ht i f (g + g') = gap ht i f g + gap ht i f g' := by
  simp only [gap, inner_add_left]
  ring

/-- A member of the sum is at most `2 ‖f‖ ‖g‖`. -/
lemma gap_bound (ht : MeasurePreserving T μ μ) (i : ℕ) (f g : Lp ℂ 2 μ) :
    ‖gap ht i f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) g (U ht i f)
  have b := norm_inner_le_norm (𝕜 := ℂ) (one μ) f
  have c := norm_inner_le_norm (𝕜 := ℂ) g (one μ)
  rw [LinearIsometry.norm_map] at a
  rw [norm_one, one_mul] at b
  rw [norm_one, mul_one] at c
  have d := mul_le_mul b c (norm_nonneg _) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith

/-- The averages of the absolute values tend to `0`. -/
def Null (q : ℕ → ℂ) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ‖q i‖) / n) atTop (𝓝 0)

lemma Null.add {q r : ℕ → ℂ} (hq : Null q) (hr : Null r) : Null fun i => q i + r i := by
  have t := Tendsto.add hq hr
  rw [add_zero] at t
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) t
  rw [← add_div, ← Finset.sum_add_distrib]
  gcongr
  exact norm_add_le _ _

/-- A change by at most `ε` in every member changes the averages by at most `ε`. -/
lemma Null.near {q : ℕ → ℂ} (h : ∀ ε : ℝ, 0 < ε → ∃ r, Null r ∧ ∀ i, ‖q i - r i‖ ≤ ε) :
    Null q := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr, b⟩ := h (ε / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hr (ε / 2) (by positivity), eventually_gt_atTop 0]
    with n hn pos
  have p : (0 : ℝ) < n := by exact_mod_cast pos
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hn ⊢
  have le : ∑ i ∈ Finset.range n, ‖q i‖ ≤ ∑ i ∈ Finset.range n, (‖r i‖ + ε / 2) :=
    Finset.sum_le_sum fun i _ => by linarith [norm_le_insert' (q i) (r i), b i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at le
  rw [div_lt_iff₀ p] at hn ⊢
  linarith

/-- If `f` changes by a function of length `ε`, each member changes by at most `2 ε ‖g‖`. -/
lemma closedLeft (ht : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    IsClosed {f : Lp ℂ 2 μ | Null fun i => gap ht i f g} := by
  refine isClosed_of_closure_subset fun f hf => Null.near fun ε hε => ?_
  obtain ⟨f', h', d⟩ := Metric.mem_closure_iff.mp hf (ε / (2 * ‖g‖ + 1)) (by positivity)
  refine ⟨_, h', fun i => ?_⟩
  have e : gap ht i f g - gap ht i f' g = gap ht i (f - f') g := by
    rw [sub_eq_iff_eq_add, ← gap_add_left, sub_add_cancel]
  rw [e]
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at d
  have := gap_bound ht i (f - f') g
  nlinarith [norm_nonneg (f - f')]

lemma closedRight (ht : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) :
    IsClosed {g : Lp ℂ 2 μ | Null fun i => gap ht i f g} := by
  refine isClosed_of_closure_subset fun g hg => Null.near fun ε hε => ?_
  obtain ⟨g', h', d⟩ := Metric.mem_closure_iff.mp hg (ε / (2 * ‖f‖ + 1)) (by positivity)
  refine ⟨_, h', fun i => ?_⟩
  have e : gap ht i f g - gap ht i f g' = gap ht i f (g - g') := by
    rw [sub_eq_iff_eq_add, ← gap_add_right, sub_add_cancel]
  rw [e]
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at d
  have := gap_bound ht i f (g - g')
  nlinarith [norm_nonneg (g - g')]

omit [IsProbabilityMeasure μ] in
lemma integral_piece {A : Set X} (ha : MeasurableSet A) (c : ℂ) :
    ∫ x, A.indicator (fun _ => c) x ∂μ = μ.real A * c := by
  rw [integral_indicator_const _ ha, Complex.real_smul]

/-- The case of two functions with one value on a set and `0` outside. -/
lemma pieces (ht : MeasurePreserving T μ μ) (h : Weak T μ) {A B : Set X} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (c d : ℂ) :
    Null fun i => gap ht i (indicatorConstLp 2 ha (measure_ne_top μ A) c)
      (indicatorConstLp 2 hb (measure_ne_top μ B) d) := by
  have t := (h A B ha hb).const_mul (‖c‖ * ‖d‖)
  rw [mul_zero] at t
  refine t.congr fun n => ?_
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have ca := indicatorConstLp_coeFn (p := 2) (hs := ha) (hμs := measure_ne_top μ A) (c := c)
  have cb := indicatorConstLp_coeFn (p := 2) (hs := hb) (hμs := measure_ne_top μ B) (c := d)
  have e1 : ⟪indicatorConstLp 2 hb (measure_ne_top μ B) d,
      U ht i (indicatorConstLp 2 ha (measure_ne_top μ A) c)⟫_ℂ =
        μ.real (T^[i] ⁻¹' A ∩ B) * (c * conj d) := by
    rw [L2.inner_def, ← integral_piece ((ha.preimage (ht.iterate i).measurable).inter hb)]
    refine integral_congr_ae ?_
    filter_upwards [U_apply ht i (indicatorConstLp 2 ha (measure_ne_top μ A) c), cb,
      (ht.iterate i).quasiMeasurePreserving.ae ca] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply]
    by_cases hx : T^[i] x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy]
  have e2 : ⟪one μ, indicatorConstLp 2 ha (measure_ne_top μ A) c⟫_ℂ = μ.real A * c := by
    rw [inner_one, ← integral_piece ha]
    exact integral_congr_ae ca
  have e3 : ⟪indicatorConstLp 2 hb (measure_ne_top μ B) d, one μ⟫_ℂ = μ.real B * conj d := by
    rw [← inner_conj_symm, inner_one, integral_congr_ae cb, integral_piece hb, map_mul,
      Complex.conj_ofReal]
  have e4 : gap ht i (indicatorConstLp 2 ha (measure_ne_top μ A) c)
      (indicatorConstLp 2 hb (measure_ne_top μ B) d) =
        ((μ.real (T^[i] ⁻¹' A ∩ B) - μ.real A * μ.real B : ℝ) : ℂ) * (c * conj d) := by
    rw [gap, e1, e2, e3]
    push_cast
    ring
  beta_reduce
  rw [e4, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- By linearity and density the averages tend to `0` for all `f`, `g` in `L²`. -/
lemma allPairs (ht : MeasurePreserving T μ μ) (h : Weak T μ) (f g : Lp ℂ 2 μ) :
    Null fun i => gap ht i f g := by
  refine Lp.induction (by simp) (motive := fun f => Null fun i => gap ht i f g) ?_ ?_
    (closedLeft ht g) f
  · intro c A ha _
    refine Lp.induction (by simp) (motive := fun g => Null fun i => gap ht i _ g) ?_ ?_
      (closedRight ht _) g
    · intro d B hb _
      exact pieces ht h ha hb c d
    · intro u v hu hv _ nu nv
      simp only [gap_add_right]
      exact nu.add nv
  · intro u v hu hv _ nu nv
    simp only [gap_add_left]
    exact nu.add nv

/-- Averages of a constant sequence. -/
lemma Null.const {q : ℕ → ℂ} {r : ℝ} (h : Null q) (e : ∀ i, ‖q i‖ = r) : r = 0 := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Step 2: (b) implies (c). -/
theorem step2 (ht : MeasurePreserving T μ μ) (h : Weak T μ) : Turn T μ := by
  intro f₀ l _ m hl inv
  let f : Lp ℂ 2 μ := m.toLp
  have ef : f =ᵐ[μ] f₀ := m.coeFn_toLp
  have turn (i : ℕ) : U ht i f = l ^ i • f := by
    refine Lp.ext ?_
    have pt : ∀ᵐ x ∂μ, f₀ (T^[i] x) = l ^ i * f₀ x := by
      induction i with
      | zero => simp
      | succ i ih =>
        filter_upwards [ih, (ht.iterate i).quasiMeasurePreserving.ae inv] with x h1 h2
        rw [iterate_succ_apply', h2, h1, pow_succ]
        ring
    filter_upwards [U_apply ht i f, (ht.iterate i).quasiMeasurePreserving.ae ef, ef,
      Lp.coeFn_smul (l ^ i) f, pt] with x h1 h2 h3 h4 h5
    rw [h1, h2, h4, Pi.smul_apply, h3, h5, smul_eq_mul]
  have null := allPairs ht h f f
  by_cases ne : l = 1
  · -- `‖f‖² = |∫ f|²`, so `f` has the distance `0` from its integral.
    set c := ⟪one μ, f⟫_ℂ with ec
    have z := null.const (r := ‖⟪f, f⟫_ℂ - c * ⟪f, one μ⟫_ℂ‖) fun i => by
      rw [gap, turn, ne, one_pow, one_smul]
    have eq := sub_eq_zero.mp (norm_eq_zero.mp z)
    have zero : f - c • one μ = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have o : ⟪one μ, one μ⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_one]
        simp
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, o, ← ec, eq]
      ring
    refine ⟨c, ?_⟩
    have g := sub_eq_zero.mp zero
    filter_upwards [ef, Lp.coeFn_smul c (one μ), one_apply (μ := μ)] with x h1 h2 h3
    rw [← h1, g, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  · -- `∫ f = 0`, so `‖f‖² = 0`.
    have i0 : ∫ x, f₀ x ∂μ = 0 := by
      have a : ∫ x, f₀ (T x) ∂μ = ∫ x, f₀ x ∂μ := by
        have := integral_map (μ := μ) ht.measurable.aemeasurable (f := f₀)
          (by rw [ht.map_eq]; exact m.aestronglyMeasurable)
        rw [ht.map_eq] at this
        exact this.symm
      rw [integral_congr_ae inv, integral_const_mul] at a
      have b : (l - 1) * ∫ x, f₀ x ∂μ = 0 := by linear_combination a
      exact (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr ne)
    have z := null.const (r := ‖f‖ ^ 2) fun i => by
      rw [gap, turn, inner_one, integral_congr_ae ef, i0, zero_mul, sub_zero, inner_smul_right,
        norm_mul, norm_pow, hl, one_pow, one_mul, inner_self_eq_norm_sq_to_K]
      simp
    have f0 : f = 0 := by simpa using z
    refine ⟨0, ?_⟩
    filter_upwards [ef, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
    rw [← h1, f0, h2]
    rfl

end Arche.Lessons.Next.N14Ergodic.TwoCopiesForward
