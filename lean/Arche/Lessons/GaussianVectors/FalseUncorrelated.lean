import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
namespace Arche.Lessons.GaussianVectors.FalseUncorrelated
open Shared
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X e : Ω → ℝ}

/-- `e` is a fair sign. -/
def FairSign (P : Measure Ω) (e : Ω → ℝ) : Prop := P {ω | e ω = 1} = 1/2 ∧ P {ω | e ω = -1} = 1/2

lemma FairSign.ae (h : FairSign P e) (me : Measurable e) : ∀ᵐ ω ∂P, e ω = 1 ∨ e ω = -1 := by
  have d : Disjoint {ω | e ω = 1} {ω | e ω = -1} := by
    rw [Set.disjoint_left]; intro ω a b
    simp only [Set.mem_ofPred_eq] at a b; linarith
  have : P ({ω | e ω = 1} ∪ {ω | e ω = -1}) = 1 := by
    rw [measure_union d (me (measurableSet_singleton _)),h.1,h.2,ENNReal.add_halves]
  exact (prob_compl_eq_zero_iff
    ((me (measurableSet_singleton 1)).union (me (measurableSet_singleton (-1))))).mpr this

/-- An event about `(X,e)` splits into two halves. -/
lemma split (mX : Measurable X) (me : Measurable e) (h : FairSign P e) (ind : IndepFun e X P)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    P {ω | (e ω,X ω) ∈ s} = 1/2*P {ω | (1,X ω) ∈ s}+1/2*P {ω | (-1,X ω) ∈ s} := by
  have part (c : ℝ) : P ({ω | e ω = c} ∩ {ω | (c,X ω) ∈ s}) =
      P {ω | e ω = c}*P {ω | (c,X ω) ∈ s} :=
    ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton c)
      (hs.preimage (by fun_prop : Measurable fun x : ℝ => (c,x)))
  have m (c : ℝ) : MeasurableSet ({ω | e ω = c} ∩ {ω | (c,X ω) ∈ s}) :=
    (me (measurableSet_singleton c)).inter (hs.preimage (by fun_prop))
  have d : Disjoint ({ω | e ω = 1} ∩ {ω | (1,X ω) ∈ s}) ({ω | e ω = -1} ∩ {ω | (-1,X ω) ∈ s}) := by
    rw [Set.disjoint_left]; rintro ω ⟨a,_⟩ ⟨b,_⟩
    simp only [Set.mem_ofPred_eq] at a b; linarith
  rw [← h.1,← part 1,h.1,← h.2,← part (-1),← measure_union d (m _)]
  apply measure_congr
  filter_upwards [h.ae me] with ω hω
  change (e ω,X ω) ∈ s ↔ (e ω = 1 ∧ (1,X ω) ∈ s) ∨ (e ω = -1 ∧ (-1,X ω) ∈ s)
  rcases hω with a|a <;> rw [a] <;> norm_num

/-- `Y = eX` is again normal: `P(Y ≤ y) = ½P(X ≤ y) + ½P(-X ≤ y)`. -/
lemma sameLaw (mX : Measurable X) (me : Measurable e) (h : FairSign P e) (ind : IndepFun e X P)
    (hX : P.map X = gaussianReal 0 1) : P.map (fun ω => e ω*X ω) = gaussianReal 0 1 := by
  have pY : IsProbabilityMeasure (P.map fun ω => e ω*X ω) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have neg : P.map (fun ω => -X ω) = P.map X := by
    rw [show (fun ω => -X ω) = Neg.neg ∘ X from rfl,← Measure.map_map (by fun_prop) mX,hX,
      show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl,gaussianReal_map_neg,neg_zero]
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have := split mX me h ind (s := {p | p.1*p.2 ≤ y}) (measurableSet_le (by fun_prop) (by fun_prop))
  change P {ω | e ω*X ω ≤ y} = 1/2*P {ω | 1*X ω ≤ y}+1/2*P {ω | -1*X ω ≤ y} at this
  have a : P {ω | 1*X ω ≤ y} = gaussianReal 0 1 (Set.Iic y) := by
    rw [← hX,Measure.map_apply mX measurableSet_Iic]; simp [Set.preimage]
  have b : P {ω | -1*X ω ≤ y} = gaussianReal 0 1 (Set.Iic y) := by
    rw [← hX,← neg,Measure.map_apply (by fun_prop) measurableSet_Iic]; simp [Set.preimage]
  rw [a,b,← add_mul,ENNReal.add_halves,one_mul] at this
  exact this

/-- `E(XY) = E(e)E(X²) = 0`. -/
lemma uncorrelated (mX : Measurable X) (me : Measurable e) (h : FairSign P e)
    (ind : IndepFun e X P) : ∫ ω, X ω*(e ω*X ω) ∂P = 0 := by
  have mean : ∫ ω, e ω ∂P = 0 := by
    have ae : e =ᵐ[P] fun ω => {ω | e ω = 1}.indicator 1 ω - {ω | e ω = -1}.indicator 1 ω := by
      filter_upwards [h.ae me] with ω hω
      rcases hω with a|a <;> simp [Set.indicator,a] <;> norm_num
    have m (c : ℝ) : MeasurableSet {ω | e ω = c} := me (measurableSet_singleton c)
    have i (c : ℝ) : Integrable ({ω | e ω = c}.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1:ℝ)).indicator (m c)
    rw [integral_congr_ae ae,integral_sub (i 1) (i (-1)),integral_indicator_one (m _),
      integral_indicator_one (m _)]
    simp [Measure.real,h.1,h.2]
  have := (ind.integral_comp_mul_comp (f := fun x : ℝ => x) (g := fun x : ℝ => x^2)
    me.aemeasurable mX.aemeasurable (by fun_prop) (by fun_prop))
  simp only [Function.comp_def,Pi.mul_apply,mean,zero_mul] at this
  rw [← this]; congr 1; funext ω; ring

/-- `|X| = |Y|`, so the variables are not independent. -/
lemma dependent (mX : Measurable X) (me : Measurable e) (h : FairSign P e)
    (ind : IndepFun e X P) (hX : P.map X = gaussianReal 0 1) :
    ¬ IndepFun X (fun ω => e ω*X ω) P := by
  intro bad
  have m1 : MeasurableSet {x : ℝ | |x| ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have prod := bad.measure_inter_preimage_eq_mul _ _ m1 m2
  have zero : P (X ⁻¹' {x | |x| ≤ 1} ∩ (fun ω => e ω*X ω) ⁻¹' {x | 1 < |x|}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.ae me] with ω hω
    rintro ⟨a,b⟩
    simp only [Set.mem_preimage,Set.mem_ofPred_eq] at a b
    rcases hω with c|c <;> rw [c] at b <;> simp at b <;> linarith
  have pos {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioo a b ⊆ s) :
      gaussianReal 0 1 s ≠ 0 := by
    intro z
    have := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) (measure_mono_null hs z)
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at this
    linarith
  rw [zero,← Measure.map_apply mX m1,← Measure.map_apply (by fun_prop) m2,hX,
    sameLaw mX me h ind hX] at prod
  rcases mul_eq_zero.mp prod.symm with z|z
  · refine pos (a := 0) (b := 1) (by norm_num) (fun x hx => ?_) z
    exact abs_le.mpr ⟨by linarith [hx.1],hx.2.le⟩
  · refine pos (a := 1) (b := 2) (by norm_num) (fun x hx => ?_) z
    exact lt_abs.mpr (.inl hx.1)

/-- `X + Y` is 0 with the probability 1/2, and otherwise it is `2X`. -/
lemma sum (mX : Measurable X) (me : Measurable e) (h : FairSign P e) (ind : IndepFun e X P)
    (hX : P.map X = gaussianReal 0 1) : P {ω | X ω+e ω*X ω = 0} = 1/2 ∧
      ∀ᵐ ω ∂P, X ω+e ω*X ω = 0 ∨ X ω+e ω*X ω = 2*X ω := by
  constructor
  · have := split mX me h ind (s := {p | p.2+p.1*p.2 = 0})
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    change P {ω | X ω+e ω*X ω = 0} =
      1/2*P {ω | X ω+1*X ω = 0}+1/2*P {ω | X ω+-1*X ω = 0} at this
    have z : P {ω | X ω+1*X ω = 0} = 0 := by
      have a := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have : P.map X {0} = 0 := by rw [hX]; exact measure_singleton 0
      rw [Measure.map_apply mX (measurableSet_singleton 0)] at this
      convert this using 2
      ext ω; simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    have o : P {ω | X ω+-1*X ω = 0} = 1 := by simp
    rw [this,z,o]; simp
  · filter_upwards [h.ae me] with ω hω
    rcases hω with a|a <;> rw [a]
    · right; ring
    · left; ring

/-- So the pair is not a Gaussian vector, by prob.gaussian.vector (c). -/
lemma notGauss (mX : Measurable X) (me : Measurable e) (h : FairSign P e) (ind : IndepFun e X P)
    (hX : P.map X = gaussianReal 0 1) :
    (¬ ∃ m v, P.map (fun ω => X ω+e ω*X ω) = gaussianReal m v) ∧
    ¬ ∃ μ C, IsGauss μ C (P.map fun ω => ![X ω,e ω*X ω]) := by
  have no : ¬ ∃ m v, P.map (fun ω => X ω+e ω*X ω) = gaussianReal m v := by
    rintro ⟨m,v,hv⟩
    have half := (sum mX me h ind hX).1
    change P ((fun ω => X ω+e ω*X ω) ⁻¹' {0}) = 1/2 at half
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),hv] at half
    by_cases v0 : v = 0
    · rw [v0,gaussianReal_zero_var,Measure.dirac_apply' _ (measurableSet_singleton 0)] at half
      by_cases m0 : m = 0
      · simp [m0] at half
        exact absurd (congrArg ENNReal.toReal half) (by norm_num)
      · simp [m0] at half
        exact absurd (congrArg ENNReal.toReal half) (by norm_num)
    · have a := nullSingletonClass_gaussianReal (μ := m) v0
      rw [measure_singleton] at half
      simp at half
      exact absurd (congrArg ENNReal.toReal half) (by norm_num)
  refine ⟨no,fun g => no ?_⟩
  have mp : Measurable fun ω => ![X ω,e ω*X ω] := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mp.aemeasurable).mpr inferInstance
  obtain ⟨m,v,hv⟩ := (Vector.vector.2.2.1 _ this).mp g ![1,1]
  refine ⟨m,v,?_⟩
  rw [← hv,Measure.map_map (by fun_prop) mp]
  congr 1; funext ω
  simp [dotProduct,Fin.sum_univ_two]

/-- A normal variable with an independent fair sign exists. -/
lemma construct : ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (X e : ℝ × ℝ → ℝ),
    Measurable X ∧ Measurable e ∧ P.map X = gaussianReal 0 1 ∧ FairSign P e ∧ IndepFun e X P := by
  let S : Measure ℝ := (1/2 : ℝ≥0∞) • Measure.dirac 1+(1/2 : ℝ≥0∞) • Measure.dirac (-1)
  have pS : IsProbabilityMeasure S := ⟨by simp [S,ENNReal.inv_two_add_inv_two]⟩
  have ms (c : ℝ) : ((gaussianReal 0 1).prod S) {ω | ω.2 = c} = S {c} := by
    rw [show {ω : ℝ × ℝ | ω.2 = c} = Set.univ ×ˢ {c} by ext; simp,Measure.prod_prod]; simp
  refine ⟨(gaussianReal 0 1).prod S,inferInstance,Prod.fst,Prod.snd,measurable_fst,measurable_snd,
    by simp [Measure.map_fst_prod],⟨?_,?_⟩,?_⟩
  · rw [ms]; simp [S]; norm_num
  · rw [ms]; simp [S]; norm_num
  · exact (indepFun_prod (X := fun x : ℝ => x) (Y := fun x : ℝ => x) measurable_id
      measurable_id).symm

/-- prob.gaussian.false-uncorrelated.witness. The claim is false; and for every normal `X` with an
independent fair sign `e` the pair `(X,eX)` has all the stated properties. -/
theorem witness :
    (¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ),
      Measurable X → Measurable Y → P.map X = gaussianReal 0 1 → P.map Y = gaussianReal 0 1 →
      ∫ ω, X ω*Y ω ∂P = 0 → IndepFun X Y P) ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X e : Ω → ℝ),
      Measurable X → Measurable e → P.map X = gaussianReal 0 1 →
      (P {ω | e ω = 1} = 1/2 ∧ P {ω | e ω = -1} = 1/2) → IndepFun e X P →
      P.map (fun ω => e ω*X ω) = gaussianReal 0 1 ∧ ∫ ω, X ω*(e ω*X ω) ∂P = 0 ∧
      ¬ IndepFun X (fun ω => e ω*X ω) P ∧
      (P {ω | X ω+e ω*X ω = 0} = 1/2 ∧
        ∀ᵐ ω ∂P, X ω+e ω*X ω = 0 ∨ X ω+e ω*X ω = 2*X ω) ∧
      (¬ ∃ m v, P.map (fun ω => X ω+e ω*X ω) = gaussianReal m v) ∧
      ¬ ∃ μ C, IsGauss μ C (P.map fun ω => ![X ω,e ω*X ω]) := by
  constructor
  · intro claim
    obtain ⟨P,_,X,e,mX,me,hX,h,ind⟩ := construct
    exact dependent mX me h ind hX (claim _ P X _ mX (me.mul mX) hX (sameLaw mX me h ind hX)
      (uncorrelated mX me h ind))
  · intro Ω _ P _ X e mX me hX h ind
    exact ⟨sameLaw mX me h ind hX,uncorrelated mX me h ind,dependent mX me h ind hX,
      sum mX me h ind hX,notGauss mX me h ind hX⟩
end
end Arche.Lessons.GaussianVectors.FalseUncorrelated
