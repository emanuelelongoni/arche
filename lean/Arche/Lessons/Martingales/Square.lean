import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic
import Arche.Lessons.Martingales.Doob

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace Arche.Lessons.Martingales.Square
open Conditional Doob

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ M} {N : ℕ → Ω → ℝ}

/-- A step of a martingale is orthogonal to the bounded variables that are known before. -/
lemma orthBounded (h : Martingale N F μ) {m n : ℕ} (hmn : m ≤ n) {Z : Ω → ℝ}
    (hz : StronglyMeasurable[F m] Z) {c : ℝ} (hc : ∀ ω, |Z ω| ≤ c) :
    ∫ ω, (N n ω - N m ω) * Z ω ∂μ = 0 := by
  have hZ := (hz.mono (F.le m)).aestronglyMeasurable (μ := μ)
  have hi := (h.integrable n).bdd_mul hZ (ae_of_all _ hc)
  have hi' := (h.integrable m).bdd_mul hZ (ae_of_all _ hc)
  have pull := (conditional (F.le m) (h.integrable n)).2.2.1.2.1 Z hz ⟨c, hc⟩
  have e : ∫ ω, Z ω * N n ω ∂μ = ∫ ω, Z ω * N m ω ∂μ := by
    have a := (isCond (F.le m) hi).eq Set.univ MeasurableSet.univ
    simp only [setIntegral_univ] at a
    rw [← a]
    apply integral_congr_ae
    filter_upwards [pull, h.condExp_ae_eq hmn] with ω h₁ h₂
    rw [h₁, h₂]
  calc _ = ∫ ω, (Z ω * N n ω - Z ω * N m ω) ∂μ := by congr 1; ext ω; ring
    _ = 0 := by rw [integral_sub hi hi', e, sub_self]

/-- It is orthogonal to the square integrable ones too, which are limits of bounded ones. -/
lemma orth (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {m n : ℕ} (hmn : m ≤ n) {Z : Ω → ℝ}
    (hz : StronglyMeasurable[F m] Z) (hZ : MemLp Z 2 μ) :
    ∫ ω, (N n ω - N m ω) * Z ω ∂μ = 0 := by
  let T := fun j : ℕ => {ω | |Z ω| ≤ j}.indicator Z
  have hT (j) : StronglyMeasurable[F m] (T j) :=
    hz.indicator (measurableSet_le (continuous_abs.measurable.comp hz.measurable) measurable_const)
  have hd : MemLp (fun ω => N n ω - N m ω) 2 μ := (h2 n).sub (h2 m)
  have hp : Integrable (fun ω => (N n ω - N m ω) * Z ω) μ := hd.integrable_mul hZ
  have lim := tendsto_integral_of_dominated_convergence
    (F := fun (j : ℕ) ω => (N n ω - N m ω) * T j ω) (f := fun ω => (N n ω - N m ω) * Z ω) (μ := μ)
    (fun ω => |(N n ω - N m ω) * Z ω|)
    (fun j => hd.aestronglyMeasurable.mul ((hT j).mono (F.le m)).aestronglyMeasurable) hp.abs
    (fun j => ae_of_all _ fun ω => by
      by_cases hw : |Z ω| ≤ j <;> simp [T, hw, abs_mul]; positivity)
    (ae_of_all _ fun ω => by
      obtain ⟨J, hJ⟩ := exists_nat_ge |Z ω|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop J] with j hj
      have : |Z ω| ≤ j := hJ.trans (by exact_mod_cast hj)
      simp [T, this])
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun j => ?_)
  refine (orthBounded h hmn (hT j) (c := j) fun ω => ?_).symm
  by_cases hw : |Z ω| ≤ j <;> simp [T, hw]

/-- Step 1. The formula of Pythagoras. -/
lemma pythagoras (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {m n : ℕ} (hmn : m ≤ n) :
    ∫ ω, (N n ω - N m ω)^2 ∂μ = ∫ ω, N n ω ^ 2 ∂μ - ∫ ω, N m ω ^ 2 ∂μ := by
  have hd : MemLp (fun ω => N n ω - N m ω) 2 μ := (h2 n).sub (h2 m)
  have hp : Integrable (fun ω => (N n ω - N m ω) * N m ω) μ := hd.integrable_mul (h2 m)
  have o := orth h h2 hmn (h.stronglyMeasurable m) (h2 m)
  calc _ = ∫ ω, (N n ω ^ 2 - N m ω ^ 2) - 2 * ((N n ω - N m ω) * N m ω) ∂μ := by
        congr 1; ext ω; ring
    _ = _ := by
        have hs : Integrable (fun ω => N n ω ^ 2 - N m ω ^ 2) μ :=
          (h2 n).integrable_sq.sub (h2 m).integrable_sq
        rw [integral_sub hs (hp.const_mul 2),
          integral_sub (h2 n).integrable_sq (h2 m).integrable_sq, integral_const_mul, o]
        ring

omit [IsProbabilityMeasure μ] in
lemma norm_toLp {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hw
  rw [hw]
  simp [sq]

/-- The mean squares increase and are bounded, so they converge. -/
lemma squares (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {c : ℝ}
    (hc : ∀ n, ∫ ω, N n ω ^ 2 ∂μ ≤ c) :
    ∃ a, (∀ n, ∫ ω, N n ω ^ 2 ∂μ ≤ a) ∧ Tendsto (fun n => ∫ ω, N n ω ^ 2 ∂μ) atTop (𝓝 a) := by
  have mono : Monotone fun n => ∫ ω, N n ω ^ 2 ∂μ := fun m n hmn => by
    have := pythagoras h h2 hmn
    have nn : 0 ≤ ∫ ω, (N n ω - N m ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    change ∫ ω, N m ω ^ 2 ∂μ ≤ ∫ ω, N n ω ^ 2 ∂μ
    linarith
  have bdd : BddAbove (Set.range fun n => ∫ ω, N n ω ^ 2 ∂μ) := ⟨c, by rintro _ ⟨n, rfl⟩; exact hc n⟩
  exact ⟨_, fun n => le_ciSup bdd n, tendsto_atTop_ciSup mono bdd⟩

/-- Step 1. The martingale converges in the mean square. -/
lemma meanSquare (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {c : ℝ}
    (hc : ∀ n, ∫ ω, N n ω ^ 2 ∂μ ≤ c) :
    ∃ Y, Measurable Y ∧ MemLp Y 2 μ ∧
      Tendsto (fun n => ∫ ω, (N n ω - Y ω)^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨a, ha, hl⟩ := squares h h2 hc
  let f n := (h2 n).toLp (N n)
  have dist {m n : ℕ} (hmn : m ≤ n) : ‖f n - f m‖^2 ≤ a - ∫ ω, N m ω ^ 2 ∂μ := by
    rw [← MemLp.toLp_sub, norm_toLp]
    simp only [Pi.sub_apply]
    rw [pythagoras h h2 hmn]
    linarith [ha n]
  have hf : CauchySeq f := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := (hl.eventually (lt_mem_nhds (show a - ε^2 < a by nlinarith))).exists
    refine ⟨m, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [dist hn])
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  refine ⟨g, (Lp.stronglyMeasurable g).measurable, Lp.memLp g, ?_⟩
  have := (tendsto_iff_norm_sub_tendsto_zero.mp hg).pow 2
  rw [zero_pow two_ne_zero] at this
  refine this.congr fun n => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (f n) g, (h2 n).coeFn_toLp] with ω h₁ h₂
  rw [h₁, Pi.sub_apply, h₂]
  simp [sq]

/-- The information from the time `m` on. -/
def later (F : Filtration ℕ M) (m : ℕ) : Filtration ℕ M where
  seq k := F (m + k)
  mono' _ _ h := F.mono (Nat.add_le_add_left h m)
  le' k := F.le (m + k)

/-- For fixed `m` the deviations from `N m` form a martingale. -/
lemma deviations (h : Martingale N F μ) (m : ℕ) :
    Martingale (fun k ω => N (m+k) ω - N m ω) (later F m) μ := by
  refine ⟨fun k => (h.stronglyMeasurable (m+k)).sub
    ((h.stronglyMeasurable m).mono (F.mono (Nat.le_add_right m k))), ?_⟩
  intro i j hij
  have e := condExp_sub (h.integrable (m+j)) (h.integrable m) (F (m+i))
  have hm : μ[N m | F (m+i)] = N m := condExp_of_stronglyMeasurable (F.le _)
    ((h.stronglyMeasurable m).mono (F.mono (Nat.le_add_right m i))) (h.integrable m)
  rw [hm] at e
  filter_upwards [e, h.condExp_ae_eq (Nat.add_le_add_left hij m)] with ω h₁ h₂
  exact h₁.trans (by rw [Pi.sub_apply, h₂])

/-- The square of the greatest deviation from `N m` after the time `m`. -/
def dev (N : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (top (fun k ω => |N (m+k) ω - N m ω|) n ω ^ 2)

/-- The square of the greatest distance of two members after the time `m`. -/
def osc (N : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i, ⨆ j, ENNReal.ofReal ((N (m+i) ω - N (m+j) ω)^2)

/-- Step 2. Doob's second inequality and monotone convergence. -/
lemma devBound (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {a : ℝ}
    (ha : ∀ n, ∫ ω, N n ω ^ 2 ∂μ ≤ a) (m : ℕ) :
    ∫⁻ ω, dev N m ω ∂μ ≤ ENNReal.ofReal (4 * (a - ∫ ω, N m ω ^ 2 ∂μ)) := by
  have hr (n) := rising_abs (deviations h m) n
  unfold dev
  rw [lintegral_iSup (fun n => ((hr n).measTop.pow_const 2).ennreal_ofReal)]
  · refine iSup_le fun n => ?_
    have hd : MemLp (fun ω => |N (m+n) ω - N m ω|) 2 μ := ((h2 (m+n)).sub (h2 m)).abs
    obtain ⟨hs, hb⟩ := ((doob (μ := μ) (later F m) n).1 _ (hr n)).2.2 hd
    rw [← ofReal_integral_eq_lintegral_ofReal hs.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine hb.trans ?_
    simp only [sq_abs]
    rw [pythagoras h h2 (Nat.le_add_right m n)]
    linarith [ha (m+n)]
  · intro i j hij ω
    apply ENNReal.ofReal_le_ofReal
    refine pow_le_pow_left₀ ((hr i).top_nonneg ω) ?_ 2
    obtain ⟨k, hk, e⟩ := top_attained (X := fun k ω => |N (m+k) ω - N m ω|) (n := i) ω
    rw [e]
    exact le_top (X := fun k ω => |N (m+k) ω - N m ω|) (hk.trans hij) ω

omit M in
lemma osc_le (m : ℕ) (ω : Ω) : osc N m ω ≤ 4 * dev N m ω := by
  refine iSup_le fun i => iSup_le fun j => ?_
  let D := top (fun k ω => |N (m+k) ω - N m ω|) (max i j) ω
  have h₁ : |N (m+i) ω - N m ω| ≤ D := le_top (X := fun k ω => |N (m+k) ω - N m ω|) (le_max_left i j) ω
  have h₂ : |N (m+j) ω - N m ω| ≤ D := le_top (X := fun k ω => |N (m+k) ω - N m ω|) (le_max_right i j) ω
  have h₃ : |N (m+i) ω - N (m+j) ω| ≤ 2 * D := by
    have := abs_sub_le (N (m+i) ω) (N m ω) (N (m+j) ω)
    rw [abs_sub_comm (N m ω)] at this
    linarith
  have h₄ : (N (m+i) ω - N (m+j) ω)^2 ≤ 4 * D^2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (N (m+i) ω - N (m+j) ω)]
  calc _ ≤ ENNReal.ofReal (4 * D^2) := ENNReal.ofReal_le_ofReal h₄
    _ = 4 * ENNReal.ofReal (D^2) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ _ := by gcongr; exact le_iSup (fun n => ENNReal.ofReal
        (top (fun k ω => |N (m+k) ω - N m ω|) n ω ^ 2)) (max i j)

/-- Step 2. The oscillations tend to zero, so almost every path is a Cauchy sequence. -/
lemma cauchy (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {c : ℝ}
    (hc : ∀ n, ∫ ω, N n ω ^ 2 ∂μ ≤ c) : ∀ᵐ ω ∂μ, CauchySeq fun n => N n ω := by
  obtain ⟨a, ha, hl⟩ := squares h h2 hc
  have hN (n) : Measurable (N n) := ((h.stronglyMeasurable n).mono (F.le n)).measurable
  have mo (m) : Measurable (osc N m) := Measurable.iSup fun i => Measurable.iSup fun j =>
    (((hN (m+i)).sub (hN (m+j))).pow_const 2).ennreal_ofReal
  have b (m) : ∫⁻ ω, ⨅ m, osc N m ω ∂μ ≤ 4 * ENNReal.ofReal (4 * (a - ∫ ω, N m ω ^ 2 ∂μ)) :=
    calc _ ≤ ∫⁻ ω, 4 * dev N m ω ∂μ :=
          lintegral_mono fun ω => (iInf_le _ m).trans (osc_le m ω)
      _ = 4 * ∫⁻ ω, dev N m ω ∂μ := lintegral_const_mul' _ _ (by norm_num)
      _ ≤ _ := by gcongr; exact devBound h h2 ha m
  have lim : Tendsto (fun m => 4 * ENNReal.ofReal (4 * (a - ∫ ω, N m ω ^ 2 ∂μ))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((hl.const_sub a).const_mul 4)
    rw [sub_self, mul_zero, ENNReal.ofReal_zero] at this
    simpa using ENNReal.Tendsto.const_mul this (.inr (by norm_num : (4:ℝ≥0∞) ≠ ∞))
  have z := (lintegral_eq_zero_iff (Measurable.iInf mo)).mp
    (le_antisymm (ge_of_tendsto' lim b) zero_le)
  filter_upwards [z] with ω hw
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hw : ⨅ m, osc N m ω = 0 := hw
  obtain ⟨m, hm⟩ := iInf_lt_iff.mp (hw.trans_lt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)))
  refine ⟨m, fun i hi j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  have l := (le_iSup₂ (f := fun i j => ENNReal.ofReal ((N (m+i) ω - N (m+j) ω)^2)) i j).trans_lt hm
  rw [Real.dist_eq]
  exact abs_lt_of_sq_lt_sq ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp l) hε.le

/-- prob.martingales.square.proof. Orthogonal steps give convergence in the mean square, and
Doob's second inequality bounds the later deviations, which gives convergence almost surely. -/
theorem square (h : Martingale N F μ) (h2 : ∀ n, MemLp (N n) 2 μ) {c : ℝ}
    (hc : ∀ n, ∫ ω, N n ω ^ 2 ∂μ ≤ c) :
    ∃ Y, Measurable Y ∧ MemLp Y 2 μ ∧
      Tendsto (fun n => ∫ ω, (N n ω - Y ω)^2 ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => N n ω) atTop (𝓝 (Y ω)) := by
  obtain ⟨Y, hm, hY, hl⟩ := meanSquare h h2 hc
  refine ⟨Y, hm, hY, hl, ?_⟩
  have hs : Tendsto (fun n => (h2 n).toLp (N n)) atTop (𝓝 (hY.toLp Y)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have := hl.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_toLp]
    rfl
  obtain ⟨s, sm, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  filter_upwards [cauchy h h2 hc, hs, hY.coeFn_toLp, ae_all_iff.mpr fun n => (h2 n).coeFn_toLp]
    with ω h₁ h₂ h₃ h₄
  simp only [h₃, h₄] at h₂
  exact tendsto_nhds_of_cauchySeq_of_subseq h₁ sm.tendsto_atTop h₂

end Arche.Lessons.Martingales.Square
