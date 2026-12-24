import Arche.Lessons.Statistics.SharedB
import Arche.Lessons.Statistics.Uniform
import Arche.Lessons.MeasureTheory.StrongLaw

open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Arche.Lessons.Statistics.Glivenko
open SharedB

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

open Classical in
/-- The proportion of the first `n` observations that lie in `A`. -/
def proportion (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) (A : Set S) : ℝ :=
  ((Finset.range n).filter fun i => X i ω ∈ A).card / n

/-- The empirical distribution function. -/
def empirical (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  ((Finset.range n).filter fun i => X i ω ≤ t).card / n

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The law of large numbers for the proportion of observations in one fixed set. -/
lemma single {L : Measure S} [IsProbabilityMeasure L] {X : ℕ → Ω → S} (hX : Sample P L X)
    {A : Set S} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, Tendsto (fun n => proportion X n ω A) atTop (𝓝 (L.real A)) := by
  classical
  let g (x : S) : ℝ := A.indicator (fun _ => 1) x
  have mg : Measurable g := measurable_const.indicator hA
  have b (x : S) : g x = 0 ∨ g x = 1 := by
    by_cases h : x ∈ A <;> simp [g, h]
  have m (i : ℕ) : Measurable fun ω => g (X i ω) := mg.comp (hX.meas i)
  have mean (i : ℕ) : ∫ ω, g (X i ω) ∂P = L.real A := by
    rw [← integral_map (f := g) (hX.meas i).aemeasurable mg.aestronglyMeasurable, hX.law i]
    simp only [g]
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have lp (i : ℕ) : MemLp (fun ω => g (X i ω)) 4 P :=
    MemLp.of_bound (m i).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rcases b (X i ω) with h | h <;> simp [h])
  have four (i : ℕ) : ∫ ω, (fun ω => g (X i ω)) ω ^ 4 ∂P ≤ 1 := by
    calc _ ≤ ∫ _ω, (1 : ℝ) ∂P := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
            (integrable_const _) (Eventually.of_forall fun ω => ?_)
          rcases b (X i ω) with h | h <;> simp [h]
      _ = 1 := by simp
  have s := MeasureTheory.StrongLaw.averages (X := fun i ω => g (X i ω)) (μ := P)
    (hX.indep.comp (fun _ => g) fun _ => mg) m lp mean four
  filter_upwards [s] with ω h
  convert h using 3 with n
  simp [g, Set.indicator_apply, proportion]

/-- The law of a value chosen from the first `n+1` observations with equal chances. -/
def choice (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Measure ℝ :=
  (uniformOn (univ : Set (Fin (n + 1)))).map fun i : Fin (n + 1) => X i ω

omit [MeasurableSpace Ω] in
lemma choice_prob (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : IsProbabilityMeasure (choice X n ω) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

omit [MeasurableSpace Ω] in
lemma choice_real (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {A : Set ℝ} (hA : MeasurableSet A) :
    (choice X n ω).real A = proportion X (n + 1) ω A := by
  classical
  rw [choice, map_measureReal_apply Measurable.of_discrete hA, measureReal_def, uniformOn_univ,
    proportion, ENNReal.toReal_div, Fintype.card_fin]
  congr 1
  rw [Measure.count_apply_finite _ (toFinite _), ENNReal.toReal_natCast, Nat.cast_inj,
    Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if X i ω ∈ A then 1 else 0),
    ← Finset.card_filter]
  congr 1
  ext i
  simp

/-- prob.statistics.glivenko.proof. The strong law at the countably many points of the grids,
for the values and the left values, and then the uniform convergence theorem for each outcome. -/
theorem glivenko {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i t, P.real {ω | X i ω ≤ t} = P.real {ω | X 0 ω ≤ t}) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ t, |empirical X n ω t - P.real {ω' | X 0 ω' ≤ t}|)
      atTop (𝓝 0) := by
  let L := P.map (X 0)
  have pr (i : ℕ) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (m i).aemeasurable).mpr inferInstance
  have F (i : ℕ) (t : ℝ) : cdf (P.map (X i)) t = P.real {ω | X i ω ≤ t} := by
    rw [cdf_eq_real, map_measureReal_apply (m i) measurableSet_Iic]; rfl
  have hX : Sample P L X := ⟨m, ind, fun i => Measure.eq_of_cdf _ _ (by
    ext t; rw [F, F, same])⟩
  -- Step 1.
  have pts : ∀ᵐ ω ∂P, ∀ t ∈ Uniform.points L,
      Tendsto (fun n => proportion X n ω (Iic t)) atTop (𝓝 (L.real (Iic t))) ∧
      Tendsto (fun n => proportion X n ω (Iio t)) atTop (𝓝 (L.real (Iio t))) := by
    rw [ae_ball_iff (Uniform.points_countable L)]
    exact fun t _ => (single hX measurableSet_Iic).and (single hX measurableSet_Iio)
  -- Step 2.
  filter_upwards [pts] with ω h
  rw [← tendsto_add_atTop_iff_nat 1]
  have := choice_prob X (ω := ω)
  have u := Uniform.uniform_of_points L (fun n => choice X n ω) fun t ht => by
    simp only [cdf_eq_real, Uniform.left, choice_real X _ ω measurableSet_Iic,
      choice_real X _ ω measurableSet_Iio]
    exact ⟨(h t ht).1.comp (tendsto_add_atTop_nat 1), (h t ht).2.comp (tendsto_add_atTop_nat 1)⟩
  refine u.congr fun n => ?_
  refine iSup_congr fun t => ?_
  rw [F, cdf_eq_real, choice_real X n ω measurableSet_Iic, proportion, empirical]
  simp only [mem_Iic]

end Arche.Lessons.Statistics.Glivenko
