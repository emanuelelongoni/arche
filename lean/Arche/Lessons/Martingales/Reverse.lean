import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic
import Arche.Lessons.Martingales.Doob

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.Reverse
open Conditional Doob

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → MeasurableSpace Ω} {X : Ω → ℝ}

/-- Among square integrable variables the estimates are orthogonal projections to smaller and
smaller subspaces, so the formula of Pythagoras holds. -/
lemma pythagoras (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : MemLp X 2 μ) {m n : ℕ}
    (hmn : m ≤ n) : ∫ ω, ((μ[X | F m]) ω - (μ[X | F n]) ω)^2 ∂μ =
      ∫ ω, (μ[X | F m]) ω ^ 2 ∂μ - ∫ ω, (μ[X | F n]) ω ^ 2 ∂μ := by
  have hi := hX.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have L (k) : MemLp (μ[X | F k]) 2 μ := ((conditional (le k) hi).2.1 hX).1
  have orth (k) (Z : Ω → ℝ) (hz : StronglyMeasurable[F k] Z) (hZ : MemLp Z 2 μ) :
      ∫ ω, (X ω - (μ[X | F k]) ω) * Z ω ∂μ = 0 := by
    obtain ⟨Y, hY, _, o⟩ := project (le k) hX
    rw [← o Z hz hZ]
    refine integral_congr_ae (((isCond (le k) hi).unique (le k) hi hY).mono fun ω hw => ?_)
    simp only [hw]
  let A := μ[X | F m]
  let B := μ[X | F n]
  have o₁ : ∫ ω, (X ω - A ω) * B ω ∂μ = 0 :=
    orth m B (stronglyMeasurable_condExp.mono (anti hmn)) (L n)
  have o₂ : ∫ ω, (X ω - B ω) * B ω ∂μ = 0 := orth n B stronglyMeasurable_condExp (L n)
  have i₁ : Integrable (fun ω => (X ω - A ω) * B ω) μ := (hX.sub (L m)).integrable_mul (L n)
  have i₂ : Integrable (fun ω => (X ω - B ω) * B ω) μ := (hX.sub (L n)).integrable_mul (L n)
  have i₃ : Integrable (fun ω => A ω ^ 2 - B ω ^ 2) μ :=
    (L m).integrable_sq.sub (L n).integrable_sq
  have i₄ : Integrable (fun ω => 2 * ((X ω - B ω) * B ω) - 2 * ((X ω - A ω) * B ω)) μ :=
    (i₂.const_mul 2).sub (i₁.const_mul 2)
  calc ∫ ω, (A ω - B ω)^2 ∂μ
      = ∫ ω, (A ω ^ 2 - B ω ^ 2) -
          (2 * ((X ω - B ω) * B ω) - 2 * ((X ω - A ω) * B ω)) ∂μ := by congr 1; ext ω; ring
    _ = ∫ ω, A ω ^ 2 ∂μ - ∫ ω, B ω ^ 2 ∂μ := by
        rw [integral_sub i₃ i₄, integral_sub (i₂.const_mul 2) (i₁.const_mul 2),
          integral_const_mul, integral_const_mul, o₁, o₂,
          integral_sub (L m).integrable_sq (L n).integrable_sq]
        ring

/-- The first mean is at most the root of the mean square. -/
lemma mean_le {f : Ω → ℝ} (hf : MemLp f 2 μ) : (∫ ω, |f ω| ∂μ)^2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let a := ∫ ω, |f ω| ∂μ
  have hi := (hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).abs
  have nn : 0 ≤ ∫ ω, (|f ω| - a)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have i : Integrable (fun ω => 2 * a * |f ω| - a^2) μ := (hi.const_mul _).sub (integrable_const _)
  have e : ∫ ω, (|f ω| - a)^2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - a^2 := by
    calc _ = ∫ ω, f ω ^ 2 - (2 * a * |f ω| - a^2) ∂μ := by
          congr 1; ext ω; rw [← sq_abs (f ω)]; ring
      _ = _ := by
          rw [integral_sub hf.integrable_sq i, integral_sub (hi.const_mul _) (integrable_const _),
            integral_const_mul]
          simp only [integral_const, probReal_univ, one_smul]
          change _ - (2 * a * a - a^2) = _
          ring
  linarith

/-- Step 1 for square integrable variables. -/
lemma cauchySquare (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : MemLp X 2 μ) :
    ∀ ε > 0, ∃ K, ∀ j ≥ K, ∀ k ≥ K,
      ∫ ω, |(μ[X | F j]) ω - (μ[X | F k]) ω| ∂μ < ε := by
  have hi := hX.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have L (k) : MemLp (μ[X | F k]) 2 μ := ((conditional (le k) hi).2.1 hX).1
  let s (n : ℕ) := ∫ ω, (μ[X | F n]) ω ^ 2 ∂μ
  have dec : Antitone s := fun m n hmn => by
    have := pythagoras le anti hX hmn
    have nn : 0 ≤ ∫ ω, ((μ[X | F m]) ω - (μ[X | F n]) ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    change ∫ ω, (μ[X | F n]) ω ^ 2 ∂μ ≤ ∫ ω, (μ[X | F m]) ω ^ 2 ∂μ
    linarith
  have bdd : BddBelow (Set.range s) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact integral_nonneg fun _ => sq_nonneg _⟩
  have lim := tendsto_atTop_ciInf dec bdd
  intro ε hε
  obtain ⟨K, hK⟩ := (lim.eventually
    (gt_mem_nhds (show ⨅ n, s n < (⨅ n, s n) + ε^2 by nlinarith))).exists
  have aux {j k : ℕ} (hj : K ≤ j) (hjk : j ≤ k) :
      ∫ ω, |(μ[X | F j]) ω - (μ[X | F k]) ω| ∂μ < ε := by
    have h₁ := mean_le ((L j).sub (L k))
    simp only [Pi.sub_apply] at h₁
    rw [pythagoras le anti hX hjk] at h₁
    have h₂ : s j ≤ s K := dec hj
    have h₃ : ⨅ n, s n ≤ s k := ciInf_le bdd k
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (h₁.trans_lt ?_)
    change s j - s k < ε^2
    linarith
  refine ⟨K, fun j hj k hk => ?_⟩
  rcases le_total j k with h | h
  · exact aux hj h
  · simpa only [abs_sub_comm] using aux hk h

/-- Step 1. The estimates of an integrable variable form a Cauchy sequence in the mean. -/
lemma cauchyMean (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : Integrable X μ) :
    ∀ ε > 0, ∃ K, ∀ j ≥ K, ∀ k ≥ K,
      ∫ ω, |(μ[X | F j]) ω - (μ[X | F k]) ω| ∂μ < ε := by
  intro ε hε
  obtain ⟨T, hT, ht⟩ := cut hX
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/3 by linarith))).exists
  have hTi := (hT i).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  obtain ⟨K, hK⟩ := cauchySquare le anti (hT i) (ε/3) (by linarith)
  have near (n) : ∫ ω, |(μ[T i | F n]) ω - (μ[X | F n]) ω| ∂μ < ε/3 :=
    (((isCond (le n) hTi).diff hTi hX (isCond (le n) hX)).contract (le n) (hTi.sub hX)).trans_lt hi
  refine ⟨K, fun j hj k hk => ?_⟩
  have c {V W : Ω → ℝ} {m m' : MeasurableSpace Ω} :
      Integrable (fun ω => |(μ[V | m]) ω - (μ[W | m']) ω|) μ :=
    (integrable_condExp.sub integrable_condExp).abs
  have h := integral_mono (μ := μ) (c (V := X) (W := X) (m := F j) (m' := F k))
    (((c (V := T i) (W := X) (m := F j) (m' := F j)).add
      (c (V := T i) (W := T i) (m := F j) (m' := F k))).add
      (c (V := T i) (W := X) (m := F k) (m' := F k))) fun ω => by
        simp only [Pi.add_apply]
        have h₁ := abs_sub_le ((μ[X | F j]) ω) ((μ[T i | F j]) ω) ((μ[X | F k]) ω)
        have h₂ := abs_sub_le ((μ[T i | F j]) ω) ((μ[T i | F k]) ω) ((μ[X | F k]) ω)
        rw [abs_sub_comm ((μ[X | F j]) ω) ((μ[T i | F j]) ω)] at h₁
        linarith
  rw [integral_add' (c.add c) c, integral_add' c c] at h
  linarith [near j, near k, hK j hj k hk]

omit [IsProbabilityMeasure μ] in
/-- A sequence that converges in the mean has a subsequence that converges almost surely. -/
lemma subsequence {T : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hi : ∀ n, Integrable (T n) μ) (hY : Integrable Y μ)
    (h : Tendsto (fun n => ∫ ω, |T n ω - Y ω| ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂μ, Tendsto (fun j => T (s j) ω) atTop (𝓝 (Y ω)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_).exists_seq_tendsto_ae
  have := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun n => ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((hi n).sub hY).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm ((hi n).sub hY)]
  rfl

/-- Step 2. The limit in the mean is the estimate given the common information. -/
lemma mean (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : Integrable X μ) :
    Tendsto (fun n => ∫ ω, |(μ[X | F n]) ω - (μ[X | ⨅ n, F n]) ω| ∂μ) atTop (𝓝 0) := by
  have hi (n) : Integrable (μ[X | F n]) μ := integrable_condExp
  obtain ⟨W, _, hW, hl⟩ := complete (m := M) le_rfl
    (fun n => stronglyMeasurable_condExp.mono (le n)) hi (cauchyMean le anti hX)
  obtain ⟨s, hs, ha⟩ := subsequence hi hW hl
  let V := fun ω => limsup (fun j => (μ[X | F (s j)]) ω) atTop
  have e : W =ᵐ[μ] V := ha.mono fun ω hw => hw.limsup_eq.symm
  have hV (k) : Measurable[F k] V := by
    have : V = fun ω => limsup (fun j => (μ[X | F (s (j+k))]) ω) atTop :=
      funext fun ω => (limsup_nat_add (fun j => (μ[X | F (s j)]) ω) k).symm
    rw [this]
    exact Measurable.limsup fun j => stronglyMeasurable_condExp.measurable.mono
      (anti ((Nat.le_add_left k j).trans (hs.id_le _))) le_rfl
  have hV' : Measurable[⨅ n, F n] V := fun A hA =>
    MeasurableSpace.measurableSet_iInf.mpr fun k => hV k hA
  have low : ⨅ n, F n ≤ M := (iInf_le F 0).trans (le 0)
  have c : IsCond (⨅ n, F n) μ X V := by
    refine ⟨hV'.stronglyMeasurable, hW.congr e, fun A hA => ?_⟩
    rw [setIntegral_congr_ae (low _ hA) (e.symm.mono fun ω hw _ => hw)]
    refine tendsto_nhds_unique (means hi hW hl A) (tendsto_const_nhds.congr fun n => ?_)
    exact ((isCond (le n) hX).eq A (iInf_le F n _ hA)).symm
  have f := e.trans (c.unique low hX (isCond low hX))
  refine hl.congr fun n => integral_congr_ae (f.mono fun ω hw => ?_)
  simp only [hw]

/-- The information `F n, F (n-1), …, F 0` in this order. -/
def back (F : ℕ → MeasurableSpace Ω) (le : ∀ n, F n ≤ M) (anti : Antitone F) (n : ℕ) :
    Filtration ℕ M where
  seq j := F (n - j)
  mono' _ _ h := anti (Nat.sub_le_sub_left h n)
  le' j := le (n - j)

/-- Read backwards, the estimates form a martingale. -/
lemma backward (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : Integrable X μ) (n : ℕ) :
    Martingale (fun j => μ[X | F (n - j)]) (back F le anti n) μ := by
  refine ⟨fun j => stronglyMeasurable_condExp, ?_⟩
  intro i j hij
  exact (conditional (le (n-j)) hX).2.2.1.2.2 _ (anti (Nat.sub_le_sub_left hij n))

/-- Step 3. Doob's first inequality for the members from `m` to `n`, and then `n → ∞`. -/
lemma late (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : Integrable X μ) (m : ℕ) {r : ℝ}
    (hr : 0 < r) : μ {ω | ∃ k ≥ m, r ≤ |(μ[X | F k]) ω|} ≤
      ENNReal.ofReal ((∫ ω, |(μ[X | F m]) ω| ∂μ) / r) := by
  let A (i : ℕ) := {ω | ∃ k ≥ m, k ≤ m + i ∧ r ≤ |(μ[X | F k]) ω|}
  have union : {ω | ∃ k ≥ m, r ≤ |(μ[X | F k]) ω|} = ⋃ i, A i := by
    ext ω
    simp only [Set.mem_ofPred, Set.mem_iUnion, A]
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨k, k, hk, by omega, h⟩
    · rintro ⟨_, k, hk, _, h⟩
      exact ⟨k, hk, h⟩
  have mono : Monotone A := fun i j hij ω ⟨k, hk, hi, h⟩ => ⟨k, hk, by omega, h⟩
  rw [union, mono.measure_iUnion]
  refine iSup_le fun i => ?_
  have hm := backward le anti hX (m+i)
  have d := ((doob (μ := μ) (back F le anti (m+i)) i).1 _ (rising_abs hm i)).1 r hr
  have hs : A i ⊆ {ω | r ≤ top (fun j ω => |(μ[X | F (m + i - j)]) ω|) i ω} := by
    rintro ω ⟨k, hk, hi, h⟩
    refine h.trans ?_
    have := le_top (X := fun j ω => |(μ[X | F (m + i - j)]) ω|)
      (show m + i - k ≤ i by omega) ω
    simpa only [show m + i - (m + i - k) = k by omega] using this
  refine (measure_mono hs).trans ?_
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hr, mul_comm]
  simpa only [Nat.add_sub_cancel] using d.1.trans d.2

/-- prob.martingales.reverse.proof. Projections and approximation give a limit in the mean, which
is identified on the common events; Doob's first inequality for the sequence read backwards gives
convergence almost surely. -/
theorem reverse (le : ∀ n, F n ≤ M) (anti : Antitone F) (hX : Integrable X μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => (μ[X | F n]) ω) atTop (𝓝 ((μ[X | ⨅ n, F n]) ω))) ∧
      Tendsto (fun n => ∫ ω, |(μ[X | F n]) ω - (μ[X | ⨅ n, F n]) ω| ∂μ) atTop (𝓝 0) := by
  have hl := mean le anti hX
  refine ⟨?_, hl⟩
  let Y := μ[X | ⨅ n, F n]
  have hY : Integrable Y μ := integrable_condExp
  have hD := hX.sub hY
  -- the deviation from `Y` is the estimate of `X - Y`
  have e (k) : μ[X - Y | F k] =ᵐ[μ] fun ω => (μ[X | F k]) ω - Y ω := by
    have own : IsCond (F k) μ Y Y :=
      ⟨stronglyMeasurable_condExp.mono (iInf_le F k), hY, fun _ _ => rfl⟩
    exact (isCond (le k) hD).unique (le k) hD ((isCond (le k) hX).diff hX hY own)
  have small (r : ℝ) (hr : 0 < r) :
      ∀ᵐ ω ∂μ, ∃ m, ∀ k ≥ m, |(μ[X - Y | F k]) ω| < r := by
    have b (m) : μ {ω | ¬ ∃ m, ∀ k ≥ m, |(μ[X - Y | F k]) ω| < r} ≤
        ENNReal.ofReal ((∫ ω, |(μ[X | F m]) ω - Y ω| ∂μ) / r) := by
      have same : ∫ ω, |(μ[X | F m]) ω - Y ω| ∂μ = ∫ ω, |(μ[X - Y | F m]) ω| ∂μ :=
        integral_congr_ae ((e m).mono fun ω hw => by simp only [hw])
      rw [same]
      refine (measure_mono fun ω hw => ?_).trans (late le anti hD m hr)
      simp only [Set.mem_ofPred, not_exists, not_forall, not_lt] at hw ⊢
      obtain ⟨k, hk, h⟩ := hw m
      exact ⟨k, hk, h⟩
    have lim := ENNReal.tendsto_ofReal (hl.div_const r)
    rw [zero_div, ENNReal.ofReal_zero] at lim
    exact le_antisymm (ge_of_tendsto' lim b) zero_le
  have all := ae_all_iff.mpr fun i : ℕ => small (1 / ((i:ℝ)+1)) (by positivity)
  filter_upwards [all, ae_all_iff.mpr e] with ω h₁ h₂
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h₁ i
  refine ⟨m, fun k hk => ?_⟩
  rw [Real.dist_eq, ← h₂ k]
  exact (hm k hk).trans hi

end Arche.Lessons.Martingales.Reverse
