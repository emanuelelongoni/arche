import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Shared

/-! Step 4. The maximum oscillation at a given mesh, and the two uses of the same finite sum estimate. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Estimates

open Set MeasureTheory Filter Topology Shared
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
lemma modulus [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop (𝓝 0) ∧
      (∀ n, ∃ x y, dist x y ≤ mesh n ∧ ω n = |f x - f y|) ∧
      ∀ n, ∀ x y, dist x y ≤ mesh n → |f x - f y| ≤ ω n := by
  let S (n) := {z : X × X | dist z.1 z.2 ≤ mesh n}
  let g (z : X × X) := |f z.1 - f z.2|
  have hg : Continuous g := ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  have cmp (n) : IsCompact (S n) :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).isCompact
  let a := Classical.arbitrary X
  have ne (n) : (S n).Nonempty := ⟨(a,a),by simp [S,mesh]; positivity⟩
  choose z hz greatest using fun n => (cmp n).exists_isMaxOn (ne n) hg.continuousOn
  refine ⟨fun n => g (z n),?_,fun n => ⟨_,_,hz n,rfl⟩,fun n x y h => greatest n
    (show (x,y) ∈ S n from h)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,u⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  have shrink : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [shrink.eventually (gt_mem_nhds hd)] with n hn
  have d : dist (z n).1 (z n).2 ≤ mesh n := hz n
  simpa only [Real.dist_eq,sub_zero,g,abs_abs] using u (d.trans_lt hn)

/-- Apply this first to the cells with the original law and then to the
intervals with length. The set D only needs to carry the whole measure. -/
lemma sumError {Y ι : Type*} [MeasurableSpace Y] {s : Finset ι}
    {D : Set Y} {a : ι → Set Y} (q : Split s D a) (μ : Measure Y) [IsProbabilityMeasure μ]
    (hd : ∀ᵐ y ∂μ, y ∈ D) {g : Y → ℝ} (hg : Integrable g μ) (v : ι → ℝ)
    {w : ℝ} (close : ∀ i ∈ s, ∀ y ∈ a i, |g y - v i| ≤ w) :
    |(∫ y, g y ∂μ) - ∑ i ∈ s, v i * μ.real (a i)| ≤ w := by
  let term (i : ι) := (a i).indicator (fun _ => v i)
  have int (i) (m : i ∈ s) : Integrable (term i) μ :=
    (integrable_const _).indicator (q.meas _ m)
  have ev (i) (m : i ∈ s) (y) (hy : y ∈ a i) : ∑ j ∈ s, term j y = v i := by
    rw [Finset.sum_eq_single_of_mem i m]
    · exact indicator_of_mem hy _
    · intro j hj ne
      exact indicator_of_notMem (fun h => ne (q.unique _ hj _ m y h hy)) _
  have bound : ∀ᵐ y ∂μ, ‖g y - ∑ i ∈ s, term i y‖ ≤ w := by
    filter_upwards [hd] with y hy
    obtain ⟨i,m,h⟩ := q.cover y hy
    rw [Real.norm_eq_abs,ev i m y h]
    exact close i m y h
  have e : (∫ y, ∑ i ∈ s, term i y ∂μ) = ∑ i ∈ s, v i * μ.real (a i) := by
    rw [integral_finsetSum s int]
    refine Finset.sum_congr rfl fun i m => ?_
    unfold term
    rw [integral_indicator_const _ (q.meas i m),smul_eq_mul,mul_comm]
  rw [← e,← integral_sub hg (integrable_finsetSum s int),← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const bound

/-- Keeping n fixed first gives the stated factor of two. -/
lemma passage (a : ℕ → ℝ) (b : ℝ) (S : ℕ → ℕ → ℝ) (T ω : ℕ → ℝ)
    (w : Tendsto ω atTop (𝓝 0)) (cv : ∀ n, Tendsto (S n) atTop (𝓝 (T n)))
    (ha : ∀ n i, |a i - S n i| ≤ ω n) (hb : ∀ n, |b - T n| ≤ ω n) :
    (∀ n, limsup (fun i => |a i - b|) atTop ≤ 2 * ω n) ∧ Tendsto a atTop (𝓝 b) := by
  let d := fun i => |a i - b|
  let u := fun n i => 2 * ω n + |S n i - T n|
  have up (n) : d ≤ᶠ[atTop] u n := by
    refine Eventually.of_forall fun i => ?_
    unfold d u
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ha n i)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hb n)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (S n i - T n)],
      by linarith [le_abs_self (S n i - T n)]⟩
  have lim (n) : Tendsto (u n) atTop (𝓝 (2 * ω n)) := by
    simpa only [sub_self,abs_zero,add_zero] using
      (((cv n).sub_const (T n)).abs.const_add (2 * ω n))
  have lo : IsBoundedUnder (· ≥ ·) atTop d :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => abs_nonneg _)
  have ls (n) : limsup d atTop ≤ 2 * ω n :=
    (limsup_le_limsup (up n) lo.isCoboundedUnder_le (lim n).isBoundedUnder_le).trans_eq
      (lim n).limsup_eq
  have zero : limsup d atTop ≤ 0 := by
    simpa using ge_of_tendsto' (w.const_mul 2) ls
  refine ⟨ls, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  simpa only [Real.dist_eq,d] using eventually_lt_of_limsup_lt (zero.trans_lt he)
    ((lim 0).isBoundedUnder_le.mono_le (up 0))

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Estimates
