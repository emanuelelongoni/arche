import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace Arche.Lessons.Martingales.Conditional

variable {Ω : Type*} {m : MeasurableSpace Ω} [M : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X X' Y Y' Z : Ω → ℝ}

/-- `Y` is a version of the conditional expectation of `X` given `m`: it is integrable, measurable
for `m`, and has the mean of `X` over every event of `m`. -/
structure IsCond (m : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) : Prop where
  meas : StronglyMeasurable[m] Y
  int : Integrable Y μ
  eq : ∀ A, MeasurableSet[m] A → ∫ ω in A, Y ω ∂μ = ∫ ω in A, X ω ∂μ

omit [IsProbabilityMeasure μ] in
lemma IsCond.linear (hX : Integrable X μ) (hX' : Integrable X' μ)
    (h : IsCond m μ X Y) (h' : IsCond m μ X' Y') (a b : ℝ) :
    IsCond m μ (fun ω => a * X ω + b * X' ω) (fun ω => a * Y ω + b * Y' ω) where
  meas := (h.meas.const_mul a).add (h'.meas.const_mul b)
  int := (h.int.const_mul a).add (h'.int.const_mul b)
  eq A hA := by
    rw [integral_add (h.int.const_mul a).integrableOn (h'.int.const_mul b).integrableOn,
      integral_add (hX.const_mul a).integrableOn (hX'.const_mul b).integrableOn]
    simp only [integral_const_mul, h.eq A hA, h'.eq A hA]

omit [IsProbabilityMeasure μ] in
lemma IsCond.diff (hX : Integrable X μ) (hX' : Integrable X' μ)
    (h : IsCond m μ X Y) (h' : IsCond m μ X' Y') :
    IsCond m μ (fun ω => X ω - X' ω) (fun ω => Y ω - Y' ω) := by
  simpa [sub_eq_add_neg] using h.linear hX hX' h' 1 (-1)

omit [IsProbabilityMeasure μ] in
/-- Test the equation on the events `Y > 0` and `Y ≤ 0`. -/
lemma IsCond.contract (hm : m ≤ M) (hX : Integrable X μ) (h : IsCond m μ X Y) :
    ∫ ω, |Y ω| ∂μ ≤ ∫ ω, |X ω| ∂μ := by
  let A := {ω | 0 < Y ω}
  have hA : MeasurableSet[m] A := measurableSet_lt measurable_const h.meas.measurable
  rw [← integral_add_compl (hm _ hA) h.int.abs, ← integral_add_compl (hm _ hA) hX.abs]
  have h₁ : ∫ ω in A, |Y ω| ∂μ = ∫ ω in A, X ω ∂μ := by
    rw [← h.eq A hA]
    exact setIntegral_congr_fun (hm _ hA) fun ω hw => abs_of_pos hw
  have h₂ : ∫ ω in Aᶜ, |Y ω| ∂μ = -∫ ω in Aᶜ, X ω ∂μ := by
    rw [← h.eq _ hA.compl, ← integral_neg]
    exact setIntegral_congr_fun (hm _ hA.compl) fun ω hw => abs_of_nonpos (not_lt.mp hw)
  rw [h₁, h₂, ← integral_neg]
  exact add_le_add
    (integral_mono hX.integrableOn hX.abs.integrableOn fun ω => le_abs_self _)
    (integral_mono hX.neg.integrableOn hX.abs.integrableOn fun ω => neg_le_abs _)

/-- Step 1. The orthogonal projection to the square integrable variables measurable for `m`. -/
lemma project (hm : m ≤ M) (hX : MemLp X 2 μ) :
    ∃ Y, IsCond m μ X Y ∧ MemLp Y 2 μ ∧
      ∀ Z, StronglyMeasurable[m] Z → MemLp Z 2 μ → ∫ ω, (X ω - Y ω) * Z ω ∂μ = 0 := by
  have : Fact (m ≤ M) := ⟨hm⟩
  let K := lpMeas ℝ ℝ m 2 μ
  let f := hX.toLp X
  let p := K.starProjection f
  have hp : AEStronglyMeasurable[m] p μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (K.starProjection_apply_mem f)
  let Y := hp.mk p
  have e : p =ᵐ[μ] Y := hp.ae_eq_mk
  have hY : MemLp Y 2 μ := (memLp_congr_ae e).mp (Lp.memLp p)
  have orth : ∀ Z, StronglyMeasurable[m] Z → MemLp Z 2 μ → ∫ ω, (X ω - Y ω) * Z ω ∂μ = 0 := by
    intro Z hz hZ
    have hk : hZ.toLp Z ∈ K := mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨Z, hz, hZ.coeFn_toLp⟩
    have h := K.starProjection_inner_eq_zero f _ hk
    rw [L2.inner_def] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f p, hX.coeFn_toLp, hZ.coeFn_toLp, e] with ω h₁ h₂ h₃ h₄
    change _ = ⟪(f - p) ω, _⟫_ℝ
    rw [h₁, h₃, Pi.sub_apply, h₂, h₄]
    simp [mul_comm]
  refine ⟨Y, ⟨hp.stronglyMeasurable_mk, hY.integrable (by norm_num), ?_⟩, hY, orth⟩
  intro A hA
  have h := orth (A.indicator fun _ => 1) (stronglyMeasurable_const.indicator hA)
    ((memLp_const (1:ℝ)).indicator (hm _ hA).nullMeasurableSet)
  have he : (fun ω => (X ω - Y ω) * A.indicator (fun _ => (1:ℝ)) ω) =
      A.indicator fun ω => X ω - Y ω := by
    ext ω; by_cases hw : ω ∈ A <;> simp [hw]
  rw [he, integral_indicator (hm _ hA), integral_sub
    (hX.integrable (by norm_num)).integrableOn (hY.integrable (by norm_num)).integrableOn] at h
  linarith

omit [IsProbabilityMeasure μ] in
/-- A sequence that is Cauchy in the mean and measurable for `m` has a limit measurable for `m`. -/
lemma complete (hm : m ≤ M) {T : ℕ → Ω → ℝ} (hs : ∀ n, StronglyMeasurable[m] (T n))
    (hi : ∀ n, Integrable (T n) μ)
    (hc : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∫ ω, |T j ω - T k ω| ∂μ < ε) :
    ∃ Y, StronglyMeasurable[m] Y ∧ Integrable Y μ ∧
      Tendsto (fun n => ∫ ω, |T n ω - Y ω| ∂μ) atTop (𝓝 0) := by
  have ht (n) := (hi n).trim hm (hs n)
  let f (n : ℕ) : Lp ℝ 1 (μ.trim hm) := (ht n).toL1 (T n)
  have hf : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm,
      ← integral_trim hm ((hs j).sub (hs k)).norm]
    exact hN j hj k hk
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  have gs : StronglyMeasurable[m] g := Lp.stronglyMeasurable g
  refine ⟨g, gs, integrable_of_integrable_trim hm (L1.integrable_coeFn g), ?_⟩
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hg
  refine h.congr fun n => ?_
  have hn : f n - g = ((ht n).sub (L1.integrable_coeFn g)).toL1 _ := by
    rw [Integrable.toL1_sub _ _ (ht n) (L1.integrable_coeFn g), Integrable.toL1_coeFn]
  rw [hn, L1.norm_of_fun_eq_integral_norm, ← integral_trim hm ((hs n).sub gs).norm]
  rfl

omit [IsProbabilityMeasure μ] in
/-- Convergence in the mean passes to the means over an event. -/
lemma means {T : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (T n) μ) (hY : Integrable Y μ)
    (h : Tendsto (fun n => ∫ ω, |T n ω - Y ω| ∂μ) atTop (𝓝 0)) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, T n ω ∂μ) atTop (𝓝 (∫ ω in A, Y ω ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [← integral_sub (hi n).integrableOn hY.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral ((hi n).sub hY).abs (ae_of_all _ fun _ => abs_nonneg _))

/-- Cutting an integrable variable at height `n` approximates it in the mean. -/
lemma cut (hX : Integrable X μ) : ∃ T : ℕ → Ω → ℝ, (∀ n, MemLp (T n) 2 μ) ∧
    Tendsto (fun n => ∫ ω, |T n ω - X ω| ∂μ) atTop (𝓝 0) := by
  let W := hX.1.mk X
  have e : X =ᵐ[μ] W := hX.1.ae_eq_mk
  have hW : Measurable W := hX.1.stronglyMeasurable_mk.measurable
  let T := fun n : ℕ => {ω | |W ω| ≤ n}.indicator W
  have hT (n) : Measurable (T n) := hW.indicator (measurableSet_le (continuous_abs.measurable.comp hW) measurable_const)
  refine ⟨T, fun n => ?_, ?_⟩
  · apply MemLp.of_bound (hT n).aestronglyMeasurable (n:ℝ)
    filter_upwards with ω
    by_cases h : |W ω| ≤ n <;> simp [T, h]
  · have := tendsto_integral_of_dominated_convergence (F := fun n ω => |T n ω - X ω|)
      (f := fun _ => (0:ℝ)) (μ := μ) (fun ω => |X ω|)
      (fun n => ((hT n).aestronglyMeasurable.sub hX.1).norm) hX.abs ?_ ?_
    · simpa using this
    · intro n
      filter_upwards [e] with ω h
      by_cases hh : |W ω| ≤ n <;> simp [T, hh, h]
    · filter_upwards [e] with ω h
      obtain ⟨N, hN⟩ := exists_nat_ge |W ω|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have : |W ω| ≤ n := hN.trans (by exact_mod_cast hn)
      simp [T, this, h]

/-- Step 2, existence. Project the cut variables and take the limit in the mean. -/
lemma existence (hm : m ≤ M) (hX : Integrable X μ) : ∃ Y, IsCond m μ X Y := by
  obtain ⟨T, hT, ht⟩ := cut hX
  have hTi (n) := (hT n).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  choose Y hY _ _ using fun n => project hm (hT n)
  obtain ⟨Z, hz, hZ, hl⟩ := complete hm (fun n => (hY n).meas) (fun n => (hY n).int) (by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun j hj k hk => ?_⟩
    have h := ((hY j).diff (hTi j) (hTi k) (hY k)).contract hm ((hTi j).sub (hTi k))
    have h' := integral_mono ((hTi j).sub (hTi k)).abs
      (((hTi j).sub hX).abs.add ((hTi k).sub hX).abs) fun ω => by
        simpa [abs_sub_comm (X ω)] using abs_sub_le (T j ω) (X ω) (T k ω)
    rw [integral_add' ((hTi j).sub hX).abs ((hTi k).sub hX).abs] at h'
    simp only [Pi.sub_apply] at h'
    simp only [Pi.sub_apply] at h
    linarith [hN j hj, hN k hk])
  refine ⟨Z, hz, hZ, fun A hA => ?_⟩
  have h := means (fun n => (hY n).int) hZ hl A
  simp_rw [(hY _).eq A hA] at h
  exact tendsto_nhds_unique h (means hTi hX ht A)

omit [IsProbabilityMeasure μ] in
/-- The means over the event `Y > Y'` show that it is a null event. -/
lemma IsCond.mono (hm : m ≤ M) (hX : Integrable X μ) (hX' : Integrable X' μ)
    (h : IsCond m μ X Y) (h' : IsCond m μ X' Y') (le : X ≤ᵐ[μ] X') : Y ≤ᵐ[μ] Y' := by
  let A := {ω | Y' ω < Y ω}
  have hA : MeasurableSet[m] A :=
    measurableSet_lt h'.meas.measurable h.meas.measurable
  have hi := (h.int.sub h'.int).integrableOn (s := A)
  have hz : ∫ ω in A, (Y - Y') ω ∂μ ≤ 0 := by
    rw [integral_sub' h.int.integrableOn h'.int.integrableOn, h.eq A hA, h'.eq A hA]
    exact sub_nonpos.mpr (setIntegral_mono_ae hX.integrableOn hX'.integrableOn le)
  have pos : 0 ≤ᵐ[μ.restrict A] Y - Y' := by
    filter_upwards [ae_restrict_mem (hm _ hA)] with ω hw
    exact sub_nonneg.mpr (le_of_lt hw)
  have zero := (integral_eq_zero_iff_of_nonneg_ae pos hi).mp
    (le_antisymm hz (integral_nonneg_of_ae pos))
  filter_upwards [(ae_restrict_iff' (hm _ hA)).mp zero] with ω hw
  by_contra hn
  have hl : Y' ω < Y ω := not_le.mp hn
  have := hw hl
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

omit [IsProbabilityMeasure μ] in
/-- Step 2, uniqueness. -/
lemma IsCond.unique (hm : m ≤ M) (hX : Integrable X μ)
    (h : IsCond m μ X Y) (h' : IsCond m μ X Y') : Y =ᵐ[μ] Y' :=
  (h.mono hm hX hX h' .rfl).antisymm (h'.mono hm hX hX h .rfl)

/-- Mathlib's conditional expectation is a version. -/
lemma isCond (hm : m ≤ M) (hX : Integrable X μ) : IsCond m μ X (μ[X | m]) :=
  ⟨stronglyMeasurable_condExp, integrable_condExp, fun _ hA => setIntegral_condExp hm hX hA⟩

omit M in
/-- Step 3. Events of the smaller σ-algebra belong to the larger one. -/
lemma tower {m' m : MeasurableSpace Ω} [M : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm' : m' ≤ m) (hm : m ≤ M) (hX : Integrable X μ) :
    μ[μ[X | m] | m'] =ᵐ[μ] μ[X | m'] := by
  have h := isCond hm hX
  have hh := isCond (μ := μ) (hm'.trans hm) h.int
  exact IsCond.unique (hm'.trans hm) hX
    ⟨hh.meas, hh.int, fun A hA => (hh.eq A hA).trans (h.eq A (hm' _ hA))⟩
    (isCond (hm'.trans hm) hX)

/-- A step function with finitely many values within `1/(n+1)` of a bounded variable `Z`. -/
def grid (Z : Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Icc ⌊-((n+1) * c)⌋ ⌊(n+1) * c⌋,
    (k / (n+1) : ℝ) * {ω | ⌊(n+1) * Z ω⌋ = k}.indicator (fun _ => 1) ω

omit M in
lemma gridNear {c : ℝ} (hc : ∀ ω, |Z ω| ≤ c) (n : ℕ) (ω : Ω) :
    |grid Z c n ω - Z ω| ≤ 1 / (n+1) := by
  have hn : (0:ℝ) < n+1 := by positivity
  have hb := abs_le.mp (hc ω)
  have e : grid Z c n ω = ⌊(n+1) * Z ω⌋ / (n+1) := by
    unfold grid
    rw [sum_eq_single ⌊(n+1) * Z ω⌋]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact (h (mem_Icc.mpr ⟨Int.floor_le_floor (by nlinarith), Int.floor_le_floor (by nlinarith)⟩)).elim
  rw [e, abs_le]
  have h₁ := Int.floor_le ((n+1) * Z ω)
  have h₂ := Int.lt_floor_add_one ((n+1) * Z ω)
  constructor
  · rw [← sub_nonneg]
    have : (⌊(n+1) * Z ω⌋ : ℝ) / (n+1) - Z ω - -(1/(n+1)) =
      (⌊(n+1) * Z ω⌋ + 1 - (n+1) * Z ω) / (n+1) := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) hn.le
  · have : (⌊(n+1) * Z ω⌋ : ℝ) / (n+1) ≤ Z ω := by rw [div_le_iff₀ hn]; linarith
    have : (0:ℝ) ≤ 1/(n+1) := by positivity
    linarith

omit [IsProbabilityMeasure μ] in
/-- Step 3. A bounded known factor: first events, then combinations, then uniform limits. -/
lemma IsCond.pull (hm : m ≤ M) (hX : Integrable X μ) (h : IsCond m μ X Y)
    (hz : StronglyMeasurable[m] Z) {c : ℝ} (hc : ∀ ω, |Z ω| ≤ c) :
    IsCond m μ (fun ω => Z ω * X ω) (fun ω => Z ω * Y ω) := by
  have hZ := (hz.mono hm).aestronglyMeasurable (μ := μ)
  have bd {V : Ω → ℝ} (hV : Integrable V μ) : Integrable (fun ω => Z ω * V ω) μ :=
    hV.bdd_mul hZ (ae_of_all _ hc)
  refine ⟨hz.mul h.meas, bd h.int, fun A hA => ?_⟩
  let B (n : ℕ) (k : ℤ) := {ω | ⌊(n+1) * Z ω⌋ = k}
  have hB (n k) : MeasurableSet[m] (B n k) :=
    (Int.measurable_floor.comp (hz.measurable.const_mul _)) (measurableSet_singleton k)
  have ind {V : Ω → ℝ} (n : ℕ) (k : ℤ) : (fun ω => (B n k).indicator (fun _ => (1:ℝ)) ω * V ω) =
      (B n k).indicator V := by
    ext ω; by_cases hw : ω ∈ B n k <;> simp [hw]
  have sums {V : Ω → ℝ} (hV : Integrable V μ) (n : ℕ) :
      Integrable (fun ω => grid Z c n ω * V ω) μ ∧ ∫ ω in A, grid Z c n ω * V ω ∂μ =
      ∑ k ∈ Icc ⌊-((n+1) * c)⌋ ⌊(n+1) * c⌋, (k / (n+1) : ℝ) * ∫ ω in A ∩ B n k, V ω ∂μ := by
    have hi (k : ℤ) : Integrable (fun ω => (k / (n+1) : ℝ) *
        ((B n k).indicator (fun _ => 1) ω * V ω)) μ := by
      have := (hV.indicator (hm _ (hB n k))).const_mul (k / (n+1) : ℝ)
      rwa [← ind] at this
    simp only [grid, sum_mul, mul_assoc]
    refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
    rw [integral_finsetSum _ fun k _ => (hi k).integrableOn]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    change _ * ∫ ω in A, (B n k).indicator (fun _ => 1) ω * V ω ∂μ = _
    rw [ind, setIntegral_indicator (hm _ (hB n k))]
  have lim {V : Ω → ℝ} (hV : Integrable V μ) : Tendsto (fun n => ∫ ω in A, grid Z c n ω * V ω ∂μ)
      atTop (𝓝 (∫ ω in A, Z ω * V ω ∂μ)) := by
    apply means (fun n => (sums hV n).1) (bd hV)
    have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1) * ∫ ω, |V ω| ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∫ ω, |V ω| ∂μ)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h0
    rw [← integral_const_mul]
    apply integral_mono ((sums hV n).1.sub (bd hV)).abs (hV.abs.const_mul _)
    intro ω
    simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (gridNear hc n ω) (abs_nonneg _)
  refine tendsto_nhds_unique (lim h.int) ((lim hX).congr fun n => ?_)
  rw [(sums h.int n).2, (sums hX n).2]
  exact sum_congr rfl fun k _ => by
    rw [h.eq _ (@MeasurableSet.inter _ m _ _ hA (hB n k))]

/-- A supporting line at each point, with slope between two neighbouring chords. -/
lemma support {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (q : ℝ) :
    ∃ a, (∀ x, φ q + a * (x - q) ≤ φ x) ∧ |a| ≤ |φ (q+1) - φ q| + |φ q - φ (q-1)| := by
  let S := (fun x => (φ x - φ q) / (x - q)) '' Set.Ioi q
  have lo (y : ℝ) (hy : y < q) (x : ℝ) (hx : q < x) :
      (φ q - φ y) / (q - y) ≤ (φ x - φ q) / (x - q) :=
    hφ.slope_mono_adjacent trivial trivial hy hx
  have ne : S.Nonempty := ⟨_, q+1, by simp, rfl⟩
  have bb (y : ℝ) (hy : y < q) : (φ q - φ y) / (q - y) ≤ sInf S := by
    apply le_csInf ne
    rintro _ ⟨x, hx, rfl⟩
    exact lo y hy x hx
  have ab (x : ℝ) (hx : q < x) : sInf S ≤ (φ x - φ q) / (x - q) := by
    refine csInf_le (s := S) ⟨(φ q - φ (q-1)) / (q - (q-1)), ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact lo (q-1) (by linarith) x hx
  refine ⟨sInf S, fun x => ?_, ?_⟩
  · rcases lt_trichotomy x q with h | h | h
    · have := (div_le_iff₀ (by linarith)).mp (bb x h)
      linarith
    · simp [h]
    · have := (le_div_iff₀ (by linarith)).mp (ab x h)
      linarith
  · have h₁ := ab (q+1) (by linarith)
    have h₂ := bb (q-1) (by linarith)
    norm_num at h₁ h₂
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (φ q - φ (q-1)), abs_nonneg (φ (q+1) - φ q)]
    · linarith [le_abs_self (φ (q+1) - φ q), abs_nonneg (φ q - φ (q-1))]

/-- The function is the supremum of its supporting lines at the rational points. -/
lemma envelope {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℚ → ℝ}
    (ha : ∀ q : ℚ, |a q| ≤ |φ (q+1) - φ q| + |φ q - φ (q-1)|) {x t : ℝ}
    (h : ∀ q : ℚ, φ q + a q * (x - q) ≤ t) : φ x ≤ t := by
  have hc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  let g (y : ℝ) := φ y - (|φ (y+1) - φ y| + |φ y - φ (y-1)|) * |x - y|
  have gc : Continuous g := by unfold g; fun_prop
  have all : ∀ y, g y ≤ t := by
    intro y
    refine Rat.denseRange_cast.induction_on (p := fun y => g y ≤ t) y
      (isClosed_le gc continuous_const) fun q => ?_
    have h₁ := neg_abs_le (a q * (x - q))
    rw [abs_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (ha q) (abs_nonneg (x - q))
    unfold g
    linarith [h q]
  simpa [g] using all x

/-- Step 4. Compare with countably many supporting lines at once. -/
lemma IsCond.jensen (hm : m ≤ M) (hX : Integrable X μ) (h : IsCond m μ X Y)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hi : Integrable (fun ω => φ (X ω)) μ)
    (hZ : IsCond m μ (fun ω => φ (X ω)) Z) : ∀ᵐ ω ∂μ, φ (Y ω) ≤ Z ω := by
  choose a ha hb using fun q : ℚ => support hφ q
  have all : ∀ᵐ ω ∂μ, ∀ q : ℚ, φ q + a q * (Y ω - q) ≤ Z ω := by
    apply ae_all_iff.mpr
    intro q
    have one : IsCond m μ (fun _ => (1:ℝ)) (fun _ => 1) :=
      ⟨stronglyMeasurable_const, integrable_const _, fun _ _ => rfl⟩
    have l := h.linear hX (integrable_const 1) one (a q) (φ q - a q * q)
    filter_upwards [l.mono hm ((hX.const_mul _).add ((integrable_const (1:ℝ)).const_mul _)) hi hZ
      (ae_of_all _ fun ω => by simp only [Pi.add_apply]; linarith [ha q (X ω)])] with ω hw
    linarith
  filter_upwards [all] with ω hw
  exact envelope hφ hb hw

/-- prob.martingales.conditional.proof. Orthogonal projection for square integrable variables,
a limit in the mean for the others, then the rules and Jensen's inequality from the
characterisation by means over events. -/
theorem conditional (hm : m ≤ M) (hX : Integrable X μ) :
    -- (a)
    ((∃ Y, IsCond m μ X Y) ∧ (∀ Y Y', IsCond m μ X Y → IsCond m μ X Y' → Y =ᵐ[μ] Y') ∧
      IsCond m μ X (μ[X | m])) ∧
    -- (b)
    (MemLp X 2 μ → MemLp (μ[X | m]) 2 μ ∧
      ∀ Z, StronglyMeasurable[m] Z → MemLp (fun ω => X ω - Z ω) 2 μ →
        ∫ ω, (X ω - (μ[X | m]) ω)^2 ∂μ ≤ ∫ ω, (X ω - Z ω)^2 ∂μ ∧
        (∫ ω, (X ω - Z ω)^2 ∂μ = ∫ ω, (X ω - (μ[X | m]) ω)^2 ∂μ → Z =ᵐ[μ] μ[X | m])) ∧
    -- (c)
    ((∀ X', Integrable X' μ →
        (∀ a b : ℝ, μ[fun ω => a * X ω + b * X' ω | m] =ᵐ[μ]
          fun ω => a * (μ[X | m]) ω + b * (μ[X' | m]) ω) ∧
        (X ≤ᵐ[μ] X' → μ[X | m] ≤ᵐ[μ] μ[X' | m])) ∧
      (∀ Z, StronglyMeasurable[m] Z → (∃ c, ∀ ω, |Z ω| ≤ c) →
        μ[fun ω => Z ω * X ω | m] =ᵐ[μ] fun ω => Z ω * (μ[X | m]) ω) ∧
      (∀ m' : MeasurableSpace Ω, m' ≤ m → μ[μ[X | m] | m'] =ᵐ[μ] μ[X | m'])) ∧
    -- (d)
    ((∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → Integrable (fun ω => φ (X ω)) μ →
        ∀ᵐ ω ∂μ, φ ((μ[X | m]) ω) ≤ (μ[fun ω => φ (X ω) | m]) ω) ∧
      ∫ ω, |(μ[X | m]) ω| ∂μ ≤ ∫ ω, |X ω| ∂μ) := by
  have h := isCond hm hX
  have jen (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) (hi : Integrable (fun ω => φ (X ω)) μ) :=
    h.jensen hm hX hφ hi (isCond hm hi)
  refine ⟨⟨existence hm hX, fun _ _ a b => a.unique hm hX b, h⟩, fun h2 => ?_,
    ⟨fun X' hX' => ⟨fun a b => ?_, h.mono hm hX hX' (isCond hm hX')⟩, ?_, fun m' hm' => ?_⟩, jen, ?_⟩
  · obtain ⟨Y, hY, hY2, orth⟩ := project hm h2
    have e := h.unique hm hX hY
    have he : ∫ ω, (X ω - (μ[X | m]) ω)^2 ∂μ = ∫ ω, (X ω - Y ω)^2 ∂μ :=
      integral_congr_ae (e.mono fun ω hw => by simp only [hw])
    refine ⟨(memLp_congr_ae e).mpr hY2, fun Z hz hd => ?_⟩
    have hZ : MemLp Z 2 μ := (h2.sub hd).ae_eq (ae_of_all _ fun ω => by simp)
    have hW := hY2.sub hZ
    have o := orth (Y - Z) (hY.meas.sub hz) hW
    have pyth : ∫ ω, (X ω - Z ω)^2 ∂μ = ∫ ω, (X ω - Y ω)^2 ∂μ + ∫ ω, (Y ω - Z ω)^2 ∂μ := by
      have i₁ : Integrable (fun ω => (X ω - Y ω)^2) μ := (h2.sub hY2).integrable_sq
      have i₂ : Integrable (fun ω => (Y ω - Z ω)^2) μ := hW.integrable_sq
      have i₃ : Integrable (fun ω => (X ω - Y ω) * (Y - Z) ω) μ := (h2.sub hY2).integrable_mul hW
      calc _ = ∫ ω, ((X ω - Y ω)^2 + (Y ω - Z ω)^2) + 2 * ((X ω - Y ω) * (Y - Z) ω) ∂μ := by
            congr 1; ext ω; simp only [Pi.sub_apply]; ring
        _ = _ := by
            rw [integral_add (i₁.fun_add i₂) (i₃.const_mul 2), integral_add i₁ i₂,
              integral_const_mul, o]
            ring
    have nn : 0 ≤ ∫ ω, (Y ω - Z ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [he, pyth]
    refine ⟨by linarith, fun hq => ?_⟩
    have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hW.integrable_sq).mp
      (by simpa using hq)
    filter_upwards [z, e] with ω h₁ h₂
    rw [h₂]
    have : Y ω - Z ω = 0 := by simpa using h₁
    linarith
  · have hi := (hX.const_mul a).add (hX'.const_mul b)
    exact (isCond hm hi).unique hm hi (h.linear hX hX' (isCond hm hX') a b)
  · rintro Z hz ⟨c, hc⟩
    have hi := hX.bdd_mul (hz.mono hm).aestronglyMeasurable (ae_of_all μ hc)
    exact (isCond hm hi).unique hm hi (h.pull hm hX hz hc)
  · exact tower (M := M) hm' hm hX
  · have a := isCond (μ := μ) hm hX.abs
    calc _ ≤ ∫ ω, (μ[fun ω => |X ω| | m]) ω ∂μ :=
          integral_mono_ae h.int.abs a.int (jen _ ⟨convex_univ, fun x _ y _ a b ha hb _ => by
            simpa [abs_mul, abs_of_nonneg, ha, hb] using abs_add_le (a * x) (b * y)⟩ hX.abs)
      _ = _ := by simpa using a.eq Set.univ MeasurableSet.univ

end Arche.Lessons.Martingales.Conditional
