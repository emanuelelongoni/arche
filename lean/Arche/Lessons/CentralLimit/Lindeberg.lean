import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.CltReplacement

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Arche.Lessons.LimitTheorems
open scoped NNReal
noncomputable section
namespace Arche.Lessons.CentralLimit.Lindeberg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E(X² 1_{|X| > ε})` -/
def large (P : Measure Ω) (ε : ℝ) (X : Ω → ℝ) := ∫ ω, {ω | ε < |X ω|}.indicator (fun ω => X ω^2) ω ∂P

/-- `E(|ζ|³)` for a standard normal variable. -/
def M := ∫ x, |x|^3 ∂gaussianReal 0 1

lemma M_nonneg : 0 ≤ M := integral_nonneg fun _ => by positivity

omit [IsProbabilityMeasure P] in
lemma largeInt {X : Ω → ℝ} (mX : Measurable X) (i2 : Integrable (fun ω => X ω^2) P) (ε : ℝ) :
    Integrable ({ω | ε < |X ω|}.indicator (fun ω => X ω^2)) P :=
  i2.indicator (measurableSet_lt measurable_const (by fun_prop))

omit [IsProbabilityMeasure P] in
lemma large_nonneg (ε : ℝ) (X : Ω → ℝ) : 0 ≤ large P ε X :=
  integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- Step 1 for one summand. -/
lemma noneDominates {X : Ω → ℝ} (mX : Measurable X) (i2 : Integrable (fun ω => X ω^2) P)
    (ε : ℝ) : (∫ ω, X ω^2 ∂P) ≤ ε^2 + large P ε X := by
  have i := largeInt mX i2 ε
  calc _ ≤ ∫ ω, (ε^2 + {ω | ε < |X ω|}.indicator (fun ω => X ω^2) ω) ∂P := by
        refine integral_mono i2 ((integrable_const _).add i) fun ω => ?_
        by_cases h : ε < |X ω|
        · simp [h,sq_nonneg]
        · simp only [Set.indicator,Set.mem_ofPred_eq,h,ite_false,add_zero]
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) 2
    _ = _ := by rw [integral_add (integrable_const _) i]; simp [large]

/-- Step 2: Taylor's formula in the mean, with an independent variable `U`. -/
lemma expand {g : ℝ → ℝ} (hg : Weak.Smooth g) {c : ℝ}
    (h2 : ∀ x, ‖iteratedDeriv 2 g x‖ ≤ c) (h3 : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ c)
    {U X : Ω → ℝ} (mU : Measurable U) (mX : Measurable X) (ind : IndepFun U X P)
    (zero : (∫ ω, X ω ∂P) = 0) (i2 : Integrable (fun ω => X ω^2) P) :
    |(∫ ω, g (U ω + X ω) ∂P) - ((∫ ω, g (U ω) ∂P) +
      (∫ ω, iteratedDeriv 2 g (U ω) ∂P) * (∫ ω, X ω^2 ∂P)/2)| ≤
        c * ∫ ω, min (X ω^2) (|X ω|^3) ∂P := by
  obtain ⟨B,hB⟩ := hg.2 0 (by decide)
  obtain ⟨A,hA⟩ := hg.2 1 (by decide)
  simp only [iteratedDeriv_zero] at hB
  simp only [iteratedDeriv_one] at hA
  have mg := hg.1.continuous
  have md := hg.1.continuous_iteratedDeriv 1 (by norm_num)
  simp only [iteratedDeriv_one] at md
  have me := hg.1.continuous_iteratedDeriv 2 (by norm_num)
  have ix : Integrable X P := ((memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr
    i2).integrable (by norm_num)
  have i0 : Integrable (fun ω => g (U ω)) P :=
    Integrable.of_bound (by fun_prop) B (Eventually.of_forall fun _ => hB _)
  have ig : Integrable (fun ω => g (U ω + X ω)) P :=
    Integrable.of_bound (by fun_prop) B (Eventually.of_forall fun _ => hB _)
  have i1 : Integrable (fun ω => deriv g (U ω) * X ω) P :=
    ix.bdd_mul (by fun_prop) (Eventually.of_forall fun _ => hA _)
  have i3 : Integrable (fun ω => iteratedDeriv 2 g (U ω) * X ω^2/2) P :=
    (i2.bdd_mul (by fun_prop) (Eventually.of_forall fun _ => h2 _)).div_const 2
  have first : (∫ ω, deriv g (U ω)*X ω ∂P) = 0 := by
    have e := (ind.comp md.measurable measurable_id).integral_fun_mul_eq_mul_integral
      (by fun_prop) (by fun_prop)
    simpa [Function.comp_def,zero] using e
  have second : (∫ ω, iteratedDeriv 2 g (U ω)*X ω^2 ∂P) =
      (∫ ω, iteratedDeriv 2 g (U ω) ∂P) * ∫ ω, X ω^2 ∂P :=
    (ind.comp me.measurable (show Measurable (fun x : ℝ => x^2) by fun_prop)
      ).integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  have i4 : Integrable (fun ω => g (U ω) + deriv g (U ω)*X ω) P := i0.add i1
  have i5 : Integrable (fun ω => g (U ω) + deriv g (U ω)*X ω +
      iteratedDeriv 2 g (U ω)*X ω^2/2) P := i4.add i3
  have im : Integrable (fun ω => min (X ω^2) (|X ω|^3)) P := by
    refine i2.mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact min_le_left _ _
  have e : (∫ ω, g (U ω) ∂P) + (∫ ω, iteratedDeriv 2 g (U ω) ∂P) * (∫ ω, X ω^2 ∂P)/2 =
      ∫ ω, (g (U ω) + deriv g (U ω)*X ω + iteratedDeriv 2 g (U ω)*X ω^2/2) ∂P := by
    rw [integral_add i4 i3,integral_add i0 i1,integral_div,first,second,add_zero]
  rw [e,← integral_sub ig i5,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (ig.sub i5).abs (im.const_mul c)
    fun ω => CltReplacement.taylor hg.1 h2 h3 (U ω) (X ω))

/-- Step 2: one exchange. The rest is small where `X` is small, and rare where it is large. -/
lemma exchange {g : ℝ → ℝ} (hg : Weak.Smooth g) {c : ℝ} (hc : 0 ≤ c)
    (h2 : ∀ x, ‖iteratedDeriv 2 g x‖ ≤ c) (h3 : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ c)
    {U X ζ : Ω → ℝ} (mU : Measurable U) (mX : Measurable X) (hz : HasLaw ζ (gaussianReal 0 1) P)
    (mz : Measurable ζ) {σ : ℝ} (hs : 0 ≤ σ)
    (indX : IndepFun U X P) (indZ : IndepFun U (fun ω => σ * ζ ω) P)
    (zero : (∫ ω, X ω ∂P) = 0) (i2 : Integrable (fun ω => X ω^2) P)
    (var : (∫ ω, X ω^2 ∂P) = σ^2) {ε : ℝ} (he : 0 < ε) :
    |(∫ ω, g (U ω + X ω) ∂P) - ∫ ω, g (U ω + σ * ζ ω) ∂P| ≤
      c * (ε * σ^2 + large P ε X + σ^3 * M) := by
  have lp (p : ℝ≥0) : MemLp ζ p P := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) p
    exact (hz.identDistrib HasLaw.id).memLp_iff.mpr this
  have z0 : (∫ ω, σ * ζ ω ∂P) = 0 := by
    rw [integral_const_mul,hz.integral_eq,integral_id_gaussianReal,mul_zero]
  have z2 : Integrable (fun ω => (σ * ζ ω)^2) P := by
    simp_rw [mul_pow]; exact (lp 2).integrable_sq.const_mul _
  have z1 : (∫ ω, (σ * ζ ω)^2 ∂P) = σ^2 := by
    have e := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at e
    simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at e
    simp_rw [mul_pow]
    have t : (∫ ω, ζ ω^2 ∂P) = ∫ x, x^2 ∂gaussianReal 0 1 :=
      hz.integral_comp (f := fun x => x^2) (by fun_prop)
    rw [integral_const_mul,t,e,mul_one]
  have z3 : (∫ ω, |σ * ζ ω|^3 ∂P) = σ^3 * M := by
    simp_rw [abs_mul,mul_pow,abs_of_nonneg hs]
    have t : (∫ ω, |ζ ω|^3 ∂P) = M := hz.integral_comp (f := fun x => |x|^3) (by fun_prop)
    rw [integral_const_mul,t]
  have i3 : Integrable (fun ω => |σ * ζ ω|^3) P := by
    simp_rw [abs_mul,mul_pow]
    have := (lp 3).integrable_norm_pow (by norm_num)
    exact this.const_mul _
  have a := expand hg h2 h3 mU mX indX zero i2
  have b := expand hg h2 h3 mU (mz.const_mul σ) indZ z0 z2
  rw [var] at a
  rw [z1] at b
  have min_int {Y : Ω → ℝ} (mY : Measurable Y) (i : Integrable (fun ω => Y ω^2) P) :
      Integrable (fun ω => min (Y ω^2) (|Y ω|^3)) P := by
    refine i.mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact min_le_left _ _
  have a' : (∫ ω, min (X ω^2) (|X ω|^3) ∂P) ≤ ε * σ^2 + large P ε X := by
    rw [← var,← integral_const_mul,large,← integral_add (i2.const_mul ε) (largeInt mX i2 ε)]
    refine integral_mono (min_int mX i2) ((i2.const_mul ε).add (largeInt mX i2 ε)) fun ω => ?_
    by_cases h : ε < |X ω|
    · simp only [Set.indicator,Set.mem_ofPred_eq,h,ite_true]
      exact (min_le_left _ _).trans (by nlinarith [sq_nonneg (X ω)])
    · simp only [Set.indicator,Set.mem_ofPred_eq,h,ite_false,add_zero]
      refine (min_le_right _ _).trans ?_
      rw [pow_succ,sq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg _)
  have b' : (∫ ω, min ((σ * ζ ω)^2) (|σ * ζ ω|^3) ∂P) ≤ σ^3 * M := by
    rw [← z3]
    exact integral_mono (min_int (mz.const_mul σ) z2) i3 fun ω => min_le_right _ _
  have a2 := abs_le.mp (a.trans (mul_le_mul_of_nonneg_left a' hc))
  have b2 := abs_le.mp (b.trans (mul_le_mul_of_nonneg_left b' hc))
  rw [abs_le]; constructor <;> linarith

/-- The sum of independent normal variables with mean `0` is normal. -/
lemma normalSum {m : ℕ} {ζ : Fin m → Ω → ℝ} (mz : ∀ i, Measurable (ζ i)) (σ : Fin m → ℝ)
    (hz : ∀ i, HasLaw (ζ i) (gaussianReal 0 1) P)
    (ind : iIndepFun (fun i ω => σ i * ζ i ω) P) (one : ∑ i, σ i^2 = 1) :
    HasLaw (fun ω => ∑ i, σ i * ζ i ω) (gaussianReal 0 1) P := by
  have law (s : Finset (Fin m)) : HasLaw (∑ i ∈ s, fun ω => σ i * ζ i ω)
      (gaussianReal 0 (∑ i ∈ s, (σ i^2).toNNReal)) P := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp; fun_prop,?_⟩
      simp only [sum_empty,gaussianReal_zero_var]
      change P.map (fun _ => (0:ℝ)) = _
      rw [Measure.map_const,measure_univ,one_smul]
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      have t : HasLaw (fun ω => σ i * ζ i ω) (gaussianReal 0 (σ i^2).toNNReal) P := by
        have := gaussianReal_const_mul (hz i) (σ i)
        convert this using 2
        · simp
        · ext; simp [Real.coe_toNNReal _ (sq_nonneg (σ i))]
      refine ⟨by fun_prop,?_⟩
      have := gaussianReal_add_gaussianReal_of_indepFun
        (ind.indepFun_finsetSum_of_notMem (fun i => by fun_prop) hi).symm t ih
      simpa using this
  have e := law univ
  rw [← Real.toNNReal_sum_of_nonneg (fun i _ => sq_nonneg _),one,Real.toNNReal_one] at e
  convert e using 1
  funext ω; simp

/-- Steps 2 and 3 for one row on a space that carries the normal variables too. -/
lemma telescope {m : ℕ} {X ζ : Fin m → Ω → ℝ} (mX : ∀ i, Measurable (X i))
    (mz : ∀ i, Measurable (ζ i)) (hz : ∀ i, HasLaw (ζ i) (gaussianReal 0 1) P)
    {σ : Fin m → ℝ} (hs : ∀ i, 0 ≤ σ i)
    (mixed : ∀ k : ℕ, iIndepFun (fun i ω => if i.val < k then X i ω else σ i * ζ i ω) P)
    (zero : ∀ i, (∫ ω, X i ω ∂P) = 0) (i2 : ∀ i, Integrable (fun ω => X i ω^2) P)
    (var : ∀ i, (∫ ω, X i ω^2 ∂P) = σ i^2) (one : ∑ i, σ i^2 = 1)
    {g : ℝ → ℝ} (hg : Weak.Smooth g) {c : ℝ} (hc : 0 ≤ c)
    (h2 : ∀ x, ‖iteratedDeriv 2 g x‖ ≤ c) (h3 : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ c)
    {ε : ℝ} (he : 0 < ε) :
    |(∫ ω, g (∑ i, X i ω) ∂P) - ∫ x, g x ∂gaussianReal 0 1| ≤
      c * (ε + (∑ i, large P ε (X i)) + M * √(ε^2 + ∑ i, large P ε (X i))) := by
  let Y (k : ℕ) (i : Fin m) (ω : Ω) := if i.val < k then X i ω else σ i * ζ i ω
  have mY (k i) : Measurable (Y k i) := by
    unfold Y; split_ifs <;> fun_prop
  let W (k : ℕ) := ∫ ω, g (∑ i, Y k i ω) ∂P
  let b (i : Fin m) := c * (ε * σ i^2 + large P ε (X i) + σ i^3 * M)
  have b0 (i) : 0 ≤ b i := by
    have := large_nonneg (P := P) ε (X i); have := M_nonneg; have := hs i
    unfold b; positivity
  have step (k : ℕ) (hk : k < m) : |W (k+1) - W k| ≤ b ⟨k,hk⟩ := by
    let i : Fin m := ⟨k,hk⟩
    let U (ω : Ω) := ∑ j ∈ univ.erase i, Y k j ω
    have mU : Measurable U := by unfold U; fun_prop
    have same (ω) : U ω = ∑ j ∈ univ.erase i, Y (k+1) j ω := by
      apply sum_congr rfl
      intro j hj
      have ne : j.val ≠ k := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      have : (j.val < k) = (j.val < k+1) := propext (by omega)
      simp only [Y,this]
    have ex : Y (k+1) i = X i := by funext ω; simp [Y,i]
    have ez : Y k i = fun ω => σ i * ζ i ω := by funext ω; simp [Y,i]
    have ind (n : ℕ) (h : U = fun ω => ∑ j ∈ univ.erase i, Y n j ω) : IndepFun U (Y n i) P := by
      have := (mixed n).indepFun_finsetSum_of_notMem (mY n) (s := univ.erase i) (i := i) (by simp)
      rwa [show (∑ j ∈ univ.erase i, Y n j) = U by rw [h]; funext ω; simp] at this
    have s1 (ω) : ∑ j, Y (k+1) j ω = U ω + X i ω := by
      rw [same,← ex]; exact (sum_erase_add _ _ (mem_univ i)).symm
    have s0 (ω) : ∑ j, Y k j ω = U ω + σ i * ζ i ω := by
      rw [show σ i * ζ i ω = Y k i ω from (congrFun ez ω).symm]
      exact (sum_erase_add _ _ (mem_univ i)).symm
    unfold W
    simp_rw [s1,s0]
    exact exchange hg hc h2 h3 mU (mX i) (hz i) (mz i) (hs i)
      (ex ▸ ind (k+1) (funext same)) (ez ▸ ind k rfl) (zero i) (i2 i) (var i) he
  have total (k : ℕ) (hk : k ≤ m) : |W k - W 0| ≤ ∑ i : Fin m with i.val < k, b i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (univ.filter fun i : Fin m => i.val < k+1) =
          insert ⟨k,hk⟩ (univ.filter fun i : Fin m => i.val < k) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [e,sum_insert (by simp)]
      exact (abs_sub_le _ (W k) _).trans (add_le_add (step k hk) (ih (by omega)))
  have t := total m le_rfl
  have e0 : W 0 = ∫ x, g x ∂gaussianReal 0 1 := by
    have n := normalSum mz σ hz (by simpa using mixed 0) one
    rw [← n.integral_comp hg.1.continuous.aestronglyMeasurable]
    simp [W,Y]
  have em : W m = ∫ ω, g (∑ i, X i ω) ∂P := by simp [W,Y]
  rw [e0,em] at t
  refine t.trans ?_
  set L := ∑ i, large P ε (X i)
  have cube (i) : σ i^3 ≤ σ i^2 * √(ε^2+L) := by
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [← var i]
    exact (noneDominates (mX i) (i2 i) ε).trans (add_le_add_right
      (single_le_sum (f := fun i => large P ε (X i)) (fun i _ => large_nonneg ε (X i))
        (mem_univ i)) _)
  calc _ ≤ ∑ i, b i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => b0 i
    _ ≤ ∑ i, c * (ε * σ i^2 + large P ε (X i) + σ i^2 * √(ε^2+L) * M) := by
        apply sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_right (cube i) M_nonneg) _) hc
    _ = _ := by
        rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,one]
        ring

/-- The larger probability space: the bound holds for the row itself. -/
lemma row {m : ℕ} {X : Fin m → Ω → ℝ} (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (zero : ∀ i, (∫ ω, X i ω ∂P) = 0) (i2 : ∀ i, Integrable (fun ω => X i ω^2) P)
    (one : ∑ i, (∫ ω, X i ω^2 ∂P) = 1)
    {g : ℝ → ℝ} (hg : Weak.Smooth g) {c : ℝ} (hc : 0 ≤ c)
    (h2 : ∀ x, ‖iteratedDeriv 2 g x‖ ≤ c) (h3 : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ c)
    {ε : ℝ} (he : 0 < ε) :
    |(∫ ω, g (∑ i, X i ω) ∂P) - ∫ x, g x ∂gaussianReal 0 1| ≤
      c * (ε + (∑ i, large P ε (X i)) + M * √(ε^2 + ∑ i, large P ε (X i))) := by
  let ρ (i : Fin m) := P.map (X i)
  have pr (i) : IsProbabilityMeasure (ρ i) :=
    ⟨by unfold ρ; rw [Measure.map_apply (mX i) MeasurableSet.univ]; simp⟩
  obtain ⟨D,d,Q,T,mT,hT,iT,pq⟩ := exists_hasLaw_indepFun (fun _ : Fin m => ℝ × ℝ)
    (fun i => (ρ i).prod (gaussianReal 0 1))
  let X' (i : Fin m) (ω : D) := (T i ω).1
  let ζ (i : Fin m) (ω : D) := (T i ω).2
  have mX' (i) : Measurable (X' i) := (mT i).fst
  have mz (i) : Measurable (ζ i) := (mT i).snd
  have hx (i) : HasLaw (X' i) (ρ i) Q := measurePreserving_fst.hasLaw.comp (hT i)
  have hz (i) : HasLaw (ζ i) (gaussianReal 0 1) Q := measurePreserving_snd.hasLaw.comp (hT i)
  let σ (i : Fin m) := √(∫ ω, X i ω^2 ∂P)
  have sq (i) : σ i^2 = ∫ ω, X i ω^2 ∂P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have idl (i) : IdentDistrib (X' i) (X i) Q P :=
    (hx i).identDistrib (hasLaw_map (P := P) (mX i).aemeasurable)
  have idc (i) {f : ℝ → ℝ} (mf : Measurable f) : (∫ ω, f (X' i ω) ∂Q) = ∫ ω, f (X i ω) ∂P :=
    ((idl i).comp mf).integral_eq
  have mixed (k : ℕ) : iIndepFun (fun i ω => if i.val < k then X' i ω else σ i * ζ i ω) Q := by
    let f (i : Fin m) (p : ℝ × ℝ) := if i.val < k then p.1 else σ i * p.2
    exact iT.comp f (by intro i; unfold f; split_ifs <;> fun_prop)
  have lg (i) : large Q ε (X' i) = large P ε (X i) :=
    idc i (f := fun x => {x : ℝ | ε < |x|}.indicator (fun x => x^2) x)
      ((by fun_prop : Measurable fun x : ℝ => x^2).indicator
        (measurableSet_lt measurable_const (by fun_prop)))
  have joint := IdentDistrib.pi (E := fun _ : Fin m => ℝ) idl
    (show iIndepFun X' Q from iT.comp (fun _ => Prod.fst) (by fun_prop)) ind
  have t := telescope mX' mz hz (fun i => Real.sqrt_nonneg _) mixed
    (fun i => (idl i).integral_eq.trans (zero i))
    (fun i => ((idl i).comp (u := fun x => x^2) (by fun_prop)).integrable_iff.mpr (i2 i))
    (fun i => (idc i (f := fun x => x^2) (by fun_prop)).trans (sq i).symm)
    (by rw [← one]; exact sum_congr rfl fun i _ => sq i) hg hc h2 h3 he
  simp_rw [lg] at t
  have mg := hg.1.continuous
  rwa [show (∫ ω, g (∑ i, X' i ω) ∂Q) = ∫ ω, g (∑ i, X i ω) ∂P from
    (joint.comp (u := fun f : Fin m → ℝ => g (∑ i, f i)) (by fun_prop)).integral_eq] at t

/-- prob.central-limit.lindeberg.proof. Every row lives on its own probability space. -/
theorem lindeberg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} {X : ∀ n, Fin (m n) → Ω n → ℝ}
    (mX : ∀ n i, Measurable (X n i)) (ind : ∀ n, iIndepFun (X n) (P n))
    (zero : ∀ n i, (∫ ω, X n i ω ∂P n) = 0) (i2 : ∀ n i, Integrable (fun ω => X n i ω^2) (P n))
    (one : ∀ n, ∑ i, (∫ ω, X n i ω^2 ∂P n) = 1)
    (cond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ i, ∫ ω, {ω | ε < |X n i ω|}.indicator
      (fun ω => X n i ω^2) ω ∂P n) atTop (𝓝 0)) :
    Weak.CdfConv (fun n => (P n).map (fun ω => ∑ i, X n i ω)) (gaussianReal 0 1) := by
  have mS (n) : Measurable (fun ω => ∑ i, X n i ω) := by have := mX n; fun_prop
  have pr (n) : IsProbabilityMeasure ((P n).map (fun ω => ∑ i, X n i ω)) :=
    ⟨by rw [Measure.map_apply (mS n) MeasurableSet.univ]; simp⟩
  apply (Weak.weak _ _).2.2
  intro g hg _
  obtain ⟨a,ha⟩ := hg.2 2 (by decide)
  obtain ⟨b,hb⟩ := hg.2 3 (by decide)
  let c := max 1 (max a b)
  have c1 : 1 ≤ c := le_max_left _ _
  have h2 (x) : ‖iteratedDeriv 2 g x‖ ≤ c :=
    (ha x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h3 (x) : ‖iteratedDeriv 3 g x‖ ≤ c :=
    (hb x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have M0 := M_nonneg
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := η/(2*c*(1+M))
  have he : 0 < ε := by unfold ε; positivity
  have lim : Tendsto (fun n => c * (ε + (∑ i, large (P n) ε (X n i)) +
      M * √(ε^2 + ∑ i, large (P n) ε (X n i)))) atTop (𝓝 (c * (ε + 0 + M * √(ε^2+0)))) := by
    have l := cond ε he
    exact ((tendsto_const_nhds.add l).add
      ((tendsto_const_nhds.add l).sqrt.const_mul M)).const_mul c
  have v : c * (ε + 0 + M * √(ε^2+0)) < η := by
    rw [add_zero,add_zero,Real.sqrt_sq he.le]
    have : c * (ε + M*ε) = η/2 := by unfold ε; field_simp
    linarith
  filter_upwards [lim.eventually (gt_mem_nhds v)] with n hn
  rw [Real.dist_eq,integral_map (mS n).aemeasurable hg.1.continuous.aestronglyMeasurable]
  exact (row (mX n) (ind n) (zero n) (i2 n) (one n) hg (zero_le_one.trans c1) h2 h3 he).trans_lt hn

end Arche.Lessons.CentralLimit.Lindeberg
