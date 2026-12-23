import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.RadonNikodym
open _root_.MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private theorem represent (le : ν ≤ μ) :
    ∃ u : X → ℝ, Measurable u ∧ MemLp u 2 μ ∧
      ∀ g : X → ℝ, MemLp g 2 μ → (∫ x, g x ∂ν) = ∫ x, g x * u x ∂μ := by
  let E := Lp ℝ 2 μ
  have int (g : E) := ((Lp.memLp g).integrable (by norm_num)).mono_measure le
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, g x ∂ν
      map_add' := by
        intro g k
        rw [← integral_add (int g) (int k)]
        exact integral_congr_ae (ae_mono le (Lp.coeFn_add g k))
      map_smul' := by
        intro t g
        rw [RingHom.id_apply,← integral_smul]
        exact integral_congr_ae (ae_mono le (Lp.coeFn_smul t g)) }
  let one : E := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  have bound (g : E) : ‖L g‖ ≤ ‖one‖ * ‖g‖ := by
    let a : E := (Lp.memLp g).norm.toLp _
    have na : ‖a‖ = ‖g‖ := by
      unfold a
      rw [Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
      exact (Lp.stronglyMeasurable g).aestronglyMeasurable
    have eq : (∫ x, ‖g x‖ ∂μ) = ⟪one,a⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp,
        (Lp.memLp g).norm.coeFn_toLp] with x hx hy
      change ‖g x‖ = ⟪one x,a x⟫_ℝ
      rw [show one x = 1 from hx,show a x = ‖g x‖ from hy,Real.inner_apply,one_mul]
    refine (norm_integral_le_integral_norm (μ := ν) (⇑g)).trans ?_
    refine (integral_mono_measure le (Eventually.of_forall fun x => norm_nonneg _)
      ((Lp.memLp g).integrable (by norm_num)).norm).trans ?_
    rw [eq,← na]
    exact real_inner_le_norm _ _
  let B := L.mkContinuous ‖one‖ bound
  let u := (InnerProductSpace.toDual ℝ E).symm B
  refine ⟨u,(Lp.stronglyMeasurable u).measurable,Lp.memLp u,fun g hg => ?_⟩
  have e : ⟪u,hg.toLp g⟫_ℝ = B (hg.toLp g) := InnerProductSpace.toDual_symm_apply
  rw [L2.inner_def] at e
  refine (integral_congr_ae (ae_mono le hg.coeFn_toLp.symm)).trans (e.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,mul_comm]

private theorem boundedRep (ac : ν ≪ μ) :
    ∃ u : X → ℝ, Measurable u ∧ (∀ x, u x ∈ Ico (0:ℝ) 1) ∧
      ∀ g : X → ℝ, MemLp g 2 (μ+ν) → (∫ x, g x ∂ν) = ∫ x, g x * u x ∂(μ+ν) := by
  let ρ := μ+ν
  obtain ⟨u,me,lp,rep⟩ := represent (show ν ≤ ρ from Measure.le_add_left le_rfl)
  have int := lp.integrable (by norm_num)
  have sets (A : Set X) (h : MeasurableSet A) : ν.real A = ∫ x in A,u x ∂ρ := by
    have e := rep (A.indicator (fun _ => 1)) ((memLp_const _).indicator h.nullMeasurableSet)
    simp only [integral_indicator h,setIntegral_const,smul_eq_mul,mul_one] at e
    rw [show (fun x => A.indicator (fun _ => (1:ℝ)) x * u x) = A.indicator u by
      ext x; by_cases hx : x ∈ A <;> simp [hx],integral_indicator h] at e
    exact e
  let N := {x | u x < 0}
  have mn : MeasurableSet N := measurableSet_lt me measurable_const
  have null : ρ N = 0 := by
    have nn : 0 ≤ᵐ[ρ.restrict N] fun x => -u x :=
      (ae_restrict_mem mn).mono fun x hx => neg_nonneg.mpr (le_of_lt hx)
    have z := (integral_eq_zero_iff_of_nonneg_ae nn int.restrict.neg).mp (by
      apply le_antisymm _ (integral_nonneg_of_ae nn)
      rw [integral_neg,← sets N mn]
      exact neg_nonpos.mpr measureReal_nonneg)
    have a : ∀ᵐ x ∂ρ, ¬ x ∈ N := by
      filter_upwards [(ae_restrict_iff' mn).mp z] with x hx
      intro h
      exact (neg_pos.mpr (show u x < 0 from h)).ne' (hx h)
    simpa [ae_iff] using a
  let A := {x | 1 ≤ u x}
  have ma : MeasurableSet A := measurableSet_le measurable_const me
  have big : ρ.real A ≤ ν.real A := by
    rw [sets A ma]
    simpa using integral_mono_ae (integrable_const (1:ℝ)) (int.restrict (s := A))
      ((ae_restrict_mem ma).mono fun x hx => show (1:ℝ) ≤ u x from hx)
  have zero : μ A = 0 := by
    simp only [ρ,Measure.real,add_apply,ENNReal.toReal_add (measure_ne_top μ A)
      (measure_ne_top ν A)] at big
    exact (ENNReal.toReal_eq_zero_iff _).mp
      (by linarith [ENNReal.toReal_nonneg (a := μ A)]) |>.resolve_right (measure_ne_top μ A)
  have nullA : ρ A = 0 := by simp [ρ,zero,ac zero]
  let v := (N ∪ A)ᶜ.indicator u
  have eq : v =ᵐ[ρ] u := by
    filter_upwards [ae_iff.mpr (show ρ {x | ¬ x ∈ (N ∪ A)ᶜ} = 0 by
      rw [show {x | ¬ x ∈ (N ∪ A)ᶜ} = N ∪ A by ext; simp only [mem_ofPred_eq,mem_compl_iff,not_not]]
      exact measure_union_null null nullA)] with x hx
    exact indicator_of_mem hx _
  refine ⟨v,me.indicator (mn.union ma).compl,fun x => ?_,fun g hg => (rep g hg).trans ?_⟩
  · by_cases h : x ∈ (N ∪ A)ᶜ
    · rw [show v x = u x from indicator_of_mem h _]
      simpa [N,A,not_or] using h
    · rw [show v x = 0 from indicator_of_notMem h _]; simp
  · exact integral_congr_ae (eq.symm.mono fun x hx => congrArg (g x * ·) hx)


private def S (u : X → ℝ) (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, u x ^ i

private theorem finiteTest (u : X → ℝ) (me : Measurable u) (b : ∀ x, u x ∈ Ico (0:ℝ) 1)
    (rep : ∀ g : X → ℝ, MemLp g 2 (μ+ν) → (∫ x, g x ∂ν) = ∫ x, g x * u x ∂(μ+ν))
    (A : Set X) (ma : MeasurableSet A) (n : ℕ) :
    (∫⁻ x in A, ENNReal.ofReal (S u n x * (1-u x)) ∂ν) =
    ∫⁻ x in A, ENNReal.ofReal (S u n x * u x) ∂μ := by
  have pos (x) : 0 ≤ S u n x := Finset.sum_nonneg fun i _ => pow_nonneg (b x).1 _
  have ms : Measurable (S u n) := by unfold S; fun_prop
  have lp : MemLp (S u n) 2 (μ+ν) := by
    apply MemLp.of_bound ms.aestronglyMeasurable (n:ℝ)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (pos x)]
    exact (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => pow_le_one₀ (b x).1 (b x).2.le (n := i))).trans (by simp)
  have lu : MemLp u 2 (μ+ν) := MemLp.of_bound me.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (b x).1]; exact (b x).2.le)
  obtain ⟨i,j⟩ := integrable_add_measure.mp (lp.integrable_mul lu)
  change Integrable (fun x => S u n x * u x) μ at i
  change Integrable (fun x => S u n x * u x) ν at j
  have k := (integrable_add_measure.mp (lp.integrable (by norm_num))).2
  have e := rep _ (lp.indicator ma.nullMeasurableSet)
  rw [integral_indicator ma,show (fun x => A.indicator (S u n) x * u x) =
    A.indicator (fun x => S u n x * u x) by ext x; by_cases h : x ∈ A <;> simp [h],
    integral_indicator ma,Measure.restrict_add,integral_add_measure i.restrict j.restrict] at e
  have sub : (fun x => S u n x * (1-u x)) = S u n - (fun x => S u n x * u x) := by
    ext x; simp [mul_sub]
  have int : Integrable (fun x => S u n x * (1-u x)) ν := sub.symm ▸ k.sub j
  rw [← ofReal_integral_eq_lintegral_ofReal int.restrict
        (Eventually.of_forall fun x => mul_nonneg (pos x) (sub_nonneg.mpr (b x).2.le)),
      ← ofReal_integral_eq_lintegral_ofReal i.restrict
        (Eventually.of_forall fun x => mul_nonneg (pos x) (b x).1),sub]
  rw [integral_sub' k.restrict j.restrict,e,add_sub_cancel_right]

private theorem limits (u : X → ℝ) (me : Measurable u) (b : ∀ x, u x ∈ Ico (0:ℝ) 1)
    (ρ : Measure X) (w : X → ℝ) (mw : Measurable w) (pw : ∀ x, 0 ≤ w x) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (S u n x * w x) ∂ρ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (w x / (1-u x)) ∂ρ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro n
    unfold S
    fun_prop
  · apply Eventually.of_forall
    intro x
    apply monotone_nat_of_le_succ
    intro n
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (pw x)
    unfold S
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (pow_nonneg (b x).1 _)
  · apply Eventually.of_forall
    intro x
    apply ENNReal.tendsto_ofReal
    rw [div_eq_mul_inv,mul_comm]
    exact (hasSum_geometric_of_lt_one (b x).1 (b x).2).tendsto_sum_nat.mul_const _


def Density (μ ν : Measure X) (h : X → ℝ) :=
  Measurable h ∧ (∀ x, 0 ≤ h x) ∧
  ∀ A, MeasurableSet A → ν A = ∫⁻ x in A, ENNReal.ofReal (h x) ∂μ

omit [IsFiniteMeasure μ] in
private theorem compareDensities {h k : X → ℝ} (a : Density μ ν h) (b : Density μ ν k) :
    h ≤ᵐ[μ] k := by
  let A := {x | k x < h x}
  have ma : MeasurableSet A := measurableSet_lt b.1 a.1
  have int {f : X → ℝ} (d : Density μ ν f) : Integrable f (μ.restrict A) := by
    refine ⟨d.1.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall d.2.1)).mpr ?_⟩
    rw [← d.2.2 A ma]
    exact measure_lt_top _ _
  have eq {f : X → ℝ} (d : Density μ ν f) : (∫ x in A, f x ∂μ) = ν.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall d.2.1)
      d.1.aestronglyMeasurable,← d.2.2 A ma]
    rfl
  have z := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem ma).mono fun x hx => sub_nonneg.mpr (le_of_lt (show k x < h x from hx)))
    ((int a).sub (int b))).mp (by rw [integral_sub (int a) (int b),eq a,eq b,sub_self])
  filter_upwards [(ae_restrict_iff' ma).mp z] with x hx
  exact le_of_not_gt fun gt => (sub_pos.mpr gt).ne' (hx gt)

/-- ana.measure.radon-nikodym.proof. Riesz for the sum measure, geometric tests and uniqueness. -/
theorem density (ac : ν ≪ μ) :
    (∃ h, Density μ ν h) ∧ ∀ h k, Density μ ν h → Density μ ν k → h =ᵐ[μ] k := by
  obtain ⟨u,me,b,rep⟩ := boundedRep ac
  constructor
  · refine ⟨fun x => u x / (1-u x),by fun_prop,
      fun x => div_nonneg (b x).1 (sub_nonneg.mpr (b x).2.le),fun A ma => ?_⟩
    have l := limits u me b (ν.restrict A) (fun x => 1-u x) (by fun_prop)
      (fun x => sub_nonneg.mpr (b x).2.le)
    have r := limits u me b (μ.restrict A) u me fun x => (b x).1
    have e := tendsto_nhds_unique (l.congr' (Eventually.of_forall (finiteTest u me b rep A ma))) r
    have nz (x) := (sub_pos.mpr (b x).2).ne'
    simpa [div_self (nz _),ma] using e
  · intro h k a b'
    filter_upwards [compareDensities a b',compareDensities b' a] with x hx hy
    exact le_antisymm hx hy

end Arche.Lessons.MeasureTheory.RadonNikodym
