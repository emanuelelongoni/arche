import Arche.Lessons.Astra.AnaFourierCurves1.Shared

namespace Arche.Lessons.Astra.AnaFourierCurves1.Cube
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries

variable {d : ℕ}

def Q (d : ℕ) : Set (X d) := Icc 0 1

def periodic (f : X d → ℂ) : Prop :=
  ∀ (x : X d) (n : Z d), f (x + fun i => (n i:ℝ)) = f x

def project (x : X d) : T d := fun i => x i
def rep (y : T d) : X d := fun i => (AddCircle.equivIco 1 0 (y i)).val

lemma right (y : T d) : project (rep y) = y := by
  ext1 i
  exact AddCircle.coe_equivIco

@[fun_prop] lemma project_cont : Continuous (@project d) := by unfold project; fun_prop

lemma rep_meas : Measurable (@rep d) := by
  exact Measurable.of_eval (f := @rep d) fun i =>
    (AddCircle.measurableEquivIco 1 0).measurable.subtypeVal.comp (measurable_pi_apply i)

lemma quotient : Topology.IsQuotientMap (@project d) := by
  have op : IsOpenMap (@project d) :=
    IsOpenMap.piMap (f := fun _ : Fin d => fun x : ℝ => (x : UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall (fun _ y => ⟨_,AddCircle.coe_equivIco (a := 0)⟩))
  exact op.isQuotientMap project_cont (fun y => ⟨_,right y⟩)

lemma factor {f : X d → ℂ} (h : periodic f) : (f ∘ rep) ∘ project = f := by
  ext1 x
  have e (i : Fin d) : ∃ n : ℤ, (n:ℝ) = rep (project x) i - x i := by
    have r := congrFun (right (project x)) i
    change ((rep (project x) i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) at r
    have t : ((rep (project x) i - x i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub,r,sub_self]
    simpa using (AddCircle.coe_eq_zero_iff 1).mp t
  choose n hn using e
  have eq : rep (project x) = x + fun i => (n i:ℝ) := by
    ext1 i
    simp [hn]
  simp only [Function.comp_apply,eq,h x n]

lemma continuous_rep {f : X d → ℂ} (h : periodic f) (c : Continuous f) :
    Continuous (f ∘ rep) := quotient.continuous_iff.mpr (by rw [factor h]; exact c)

lemma halfOpen :
    (univ.pi (fun _ : Fin d => Ico (0:ℝ) 1)) =ᵐ[volume] Q d :=
  Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume) (f := (0 : X d)) (g := 1)

lemma left : rep ∘ project =ᵐ[volume.restrict (Q d)] (@id (X d)) := by
  rw [← Measure.restrict_congr_set halfOpen]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
  ext1 i
  have e : x i ∈ Ico 0 (0+(1:ℝ)) := by simpa using hx i (mem_univ i)
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq e)

lemma preserves : MeasurePreserving (@project d) (volume.restrict (Q d)) volume := by
  have a : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ico 0 1)) volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa [volume,AddCircle.haarAddCircle] using AddCircle.measurePreserving_mk 1 0
  rw [← Measure.restrict_congr_set halfOpen,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ => a)

lemma rep_preserves : MeasurePreserving (@rep d) volume (volume.restrict (Q d)) := by
  refine ⟨rep_meas,?_⟩
  rw [← (preserves (d := d)).map_eq,Measure.map_map rep_meas project_cont.measurable,
    Measure.map_congr left,Measure.map_id]

lemma int_Q {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : T d → E) :
    (∫ y, g y) = ∫ x in Q d, g (project x) := by
  rw [integral_preimage g 0]
  have e : {x : X d | ∀ i, x i ∈ Ioc ((0:X d) i) ((0:X d) i + 1)} =
      univ.pi (fun _ : Fin d => Ioc (0:ℝ) 1) := by ext; simp [Set.mem_pi]
  rw [e]
  exact setIntegral_congr_set (f := fun x => g (project x))
    (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume) (f := (0:X d)) (g := 1))
/-- Explicit formulas on ℝ^d, with the two different cutoffs in the text. -/
def wave (n : Z d) (x : X d) : ℂ :=
  Complex.exp (2 * π * Complex.I * ↑(∑ j, (n j:ℝ) * x j))

def coeff (f : X d → ℂ) (n : Z d) := ∫ x in Q d, f x * wave (-n) x

def S (f : X d → ℂ) (N : ℕ) (x : X d) :=
  ∑ n ∈ box d N, coeff f n * wave n x

def sigma (f : X d → ℂ) (N : ℕ) (x : X d) :=
  ∑ n ∈ inside d N, (∏ i, (1 - ((n i).natAbs:ℂ)/N)) * coeff f n * wave n x

lemma wave_eq (n : Z d) (x : X d) : wave n x = mFourier n (project x) := by
  simp only [wave, Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Finset.mul_sum, Complex.exp_sum,mFourier, ContinuousMap.coe_mk,project,
    AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,mul_assoc]

lemma coeff_eq {f : X d → ℂ} (h : periodic f) : coeff f = mFourierCoeff (f ∘ rep) := by
  ext1 n
  rw [coeff,mFourierCoeff,int_Q]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_eq,smul_eq_mul,← Function.comp_apply (f := f ∘ rep) (g := project),factor h,mul_comm]

lemma partial_eq (f : X d → ℂ) (N : ℕ) (x : X d) :
    S f N x = poly (box d N) (coeff f) (project x) := by simp only [S,poly_apply,wave_eq]

lemma avg_eq (f : X d → ℂ) (N : ℕ) (x : X d) :
    sigma f N x = avg (coeff f) N (project x) := by simp only [sigma,avg_apply,wave_eq]

/-- At every point the absolute value of a mode is one. -/
lemma wave_norm (n : Z d) (x : X d) : ‖wave n x‖ = 1 := by
  simp [wave,Complex.norm_exp]

/-- A small check on the cube, the frequencies, and the normalization. -/
theorem sanity {N : ℕ} (p : 0 < N) : (0 : Z d) ∈ inside d N ∧
    wt N (0 : Z d) = 1 ∧ coeff (fun _ : X d => 1) 0 = 1 := by
  have e : (0 : Z d) ∈ inside d N := mem_inside.mpr (by simp [p])
  refine ⟨e,by simp [weight e],?_⟩
  rw [coeff_eq (f := fun _ : X d => (1:ℂ)) (fun _ _ => rfl),mFourierCoeff]
  simp [mFourier_zero,probReal_univ]

end
end Arche.Lessons.Astra.AnaFourierCurves1.Cube

