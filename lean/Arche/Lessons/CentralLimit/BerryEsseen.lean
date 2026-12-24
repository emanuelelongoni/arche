import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.CltReplacement
import Arche.Lessons.CentralLimit.Stein
import Arche.Lessons.CentralLimit.Shared

open MeasureTheory ProbabilityTheory Filter Set Topology
open Arche.Lessons.LimitTheorems
open Arche.Lessons.LimitTheorems.CltReplacement (avg S)
open Arche.Lessons.CentralLimit.Shared
open Arche.Lessons.CentralLimit.Stein (G Sol)
noncomputable section
namespace Arche.Lessons.CentralLimit.BerryEsseen

/-- The normal distribution function. -/
def Phi (x : ℝ) := (√(2*Real.pi))⁻¹ * ∫ t in Iic x, Real.exp (-t^2/2)

lemma cdf_G (x : ℝ) : cdf G x = Phi x := by
  have e : (fun t => gaussianPDFReal 0 1 t) =
      fun t => (√(2*Real.pi))⁻¹ * Real.exp (-t^2/2) := by funext t; simp [gaussianPDFReal]
  rw [cdf_eq_real,Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),e,
    integral_const_mul]
  rfl

lemma root_bounds : (√(2*Real.pi))⁻¹ ≤ 1/2 ∧ √2 * (√(2*Real.pi))⁻¹ ≤ 1 := by
  have h : 2 ≤ √(2*Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  constructor
  · rw [one_div]; exact inv_anti₀ two_pos h
  · rw [mul_inv_le_iff₀ (by positivity),one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

/-- The density is at most `1/√(2π)`. -/
lemma density {a b : ℝ} (h : a ≤ b) : Phi b - Phi a ≤ (√(2*Real.pi))⁻¹ * (b-a) := by
  rw [← cdf_G,← cdf_G,← Weak.mass G h,Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have b' : ∀ x ∈ Ioc a b, ‖gaussianPDFReal 0 1 x‖ ≤ (√(2*Real.pi))⁻¹ := fun x _ => by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal]
    simp only [NNReal.coe_one,mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (by have := sq_nonneg (x-0); linarith))
  have := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) b'
  rw [Real.volume_real_Ioc_of_le h] at this
  exact (le_abs_self _).trans this

/-- The steep slope: `1` up to `z`, `0` from `z + ε`, linear between. -/
def h (ε z x : ℝ) := max 0 (min 1 ((z+ε-x)/ε))

section slope
variable {ε : ℝ} (he : 0 < ε) (z : ℝ)

lemma h_cont : Continuous (h ε z) := by unfold h; fun_prop

lemma h_mem (x : ℝ) : 0 ≤ h ε z x ∧ h ε z x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

include he
lemma h_left {x : ℝ} (hx : x ≤ z) : h ε z x = 1 := by
  rw [h,min_eq_left ((one_le_div he).mpr (by linarith)),max_eq_right zero_le_one]

lemma h_right {x : ℝ} (hx : z+ε ≤ x) : h ε z x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le))

lemma h_mul (x : ℝ) : ε * h ε z x = max 0 (min ε (z+ε-x)) := by
  rw [h,mul_max_of_nonneg _ _ he.le,mul_min_of_nonneg _ _ he.le,mul_zero,mul_one,
    mul_div_cancel₀ _ he.ne']

/-- The slope is the integral of its derivative. -/
lemma slope (a b : ℝ) :
    (∫ t in a..b, (Icc z (z+ε)).indicator (1 : ℝ → ℝ) t) = ε * (h ε z a - h ε z b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm,this b a (le_of_not_ge hab)]; ring
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    integral_indicator_one measurableSet_Icc,measureReal_restrict_apply measurableSet_Icc,
    Icc_inter_Icc,Real.volume_real_Icc,mul_sub,h_mul he,h_mul he]
  simp only [max_def,min_def]
  split_ifs <;> linarith

lemma h_diff (x y : ℝ) : |h ε z (x+y) - h ε z x| =
    |y|/ε * ∫ θ in (0:ℝ)..1, (Icc z (z+ε)).indicator (1 : ℝ → ℝ) (x + y*θ) := by
  have e := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1)
    (f := (Icc z (z+ε)).indicator (1 : ℝ → ℝ)) y x
  rw [mul_zero,mul_one,add_zero,slope he] at e
  have p : 0 ≤ ∫ θ in (0:ℝ)..1, (Icc z (z+ε)).indicator (1 : ℝ → ℝ) (x + y*θ) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _
  rw [div_mul_eq_mul_div,eq_div_iff he.ne',← abs_of_nonneg p,← abs_mul,e,abs_mul,
    abs_of_pos he,abs_sub_comm,mul_comm]

/-- Step 1 for one law: the mean of the slope lies between two values of the distribution
function. -/
lemma between (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cdf μ z ≤ (∫ x, h ε z x ∂μ) ∧ (∫ x, h ε z x ∂μ) ≤ cdf μ (z+ε) := by
  have i : Integrable (h ε z) μ := Integrable.of_bound (h_cont z).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h_mem z x).1]; exact (h_mem z x).2)
  rw [cdf_eq_real,cdf_eq_real,← integral_indicator_one measurableSet_Iic,
    ← integral_indicator_one measurableSet_Iic]
  constructor
  · apply integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Iic) i
    intro x
    by_cases hx : x ≤ z
    · simp [hx,h_left he z hx]
    · simpa [hx] using (h_mem z x).1
  · apply integral_mono i ((integrable_const (1:ℝ)).indicator measurableSet_Iic)
    intro x
    by_cases hx : x ≤ z+ε
    · simpa [hx] using (h_mem z x).2
    · simp [hx,h_right he z (le_of_not_ge hx)]

omit z in
/-- Step 1: from steps to slopes. -/
lemma steps (μ : Measure ℝ) [IsProbabilityMeasure μ] {e : ℝ}
    (H : ∀ z, |(∫ x, h ε z x ∂μ) - ∫ x, h ε z x ∂G| ≤ e) (x : ℝ) :
    |cdf μ x - Phi x| ≤ ε/2 + e := by
  have r := mul_le_mul_of_nonneg_right root_bounds.1 he.le
  have d1 := density (show x ≤ x+ε by linarith)
  have d2 := density (show x-ε ≤ x by linarith)
  rw [add_sub_cancel_left] at d1
  rw [sub_sub_cancel] at d2
  have a := between he x μ
  have b := between he x G
  have a' := between he (x-ε) μ
  have b' := between he (x-ε) G
  rw [sub_add_cancel] at a' b'
  rw [cdf_G,cdf_G] at b b'
  have p := abs_le.mp (H x)
  have q := abs_le.mp (H (x-ε))
  rw [abs_le]; constructor <;> linarith

end slope

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → ℝ} (H : Std X P) (i3 : Integrable (fun ω => |X 0 ω|^3) P)

/-- The third absolute moment. -/
def beta (X : ℕ → Ω → ℝ) (P : Measure Ω) := ∫ ω, |X 0 ω|^3 ∂P

include H in
lemma absOne : (∫ ω, |X 0 ω| ∂P) ≤ 1 := by
  have i2 := (H.lp 0).integrable_sq
  calc (∫ ω, |X 0 ω| ∂P) ≤ ∫ ω, (1 + X 0 ω ^ 2)/2 ∂P :=
        integral_mono ((H.lp 0).integrable (by norm_num)).abs
          (((integrable_const 1).add i2).div_const 2) fun ω => by
          dsimp only
          nlinarith [sq_nonneg (|X 0 ω| - 1),sq_abs (X 0 ω)]
    _ = 1 := by
        rw [integral_div,integral_add (integrable_const 1) i2,H.one]; simp

include H i3 in
lemma beta_one : 1 ≤ beta X P := by
  have l := integral_mono (H.lp 0).integrable_sq
    (((integrable_const (1:ℝ)).add (i3.const_mul 2)).div_const 3) (fun ω => by
      change X 0 ω ^ 2 ≤ (1 + 2*|X 0 ω|^3)/3
      rw [← sq_abs]
      nlinarith [mul_nonneg (sq_nonneg (|X 0 ω| - 1))
        (by positivity : (0:ℝ) ≤ 2*|X 0 ω|+1)])
  have e : (∫ ω, (1 + 2*|X 0 ω|^3)/3 ∂P) = (1 + 2*beta X P)/3 := by
    rw [integral_div,integral_add (integrable_const _) (i3.const_mul 2),integral_const_mul]
    simp [beta]
  have l' := H.one.symm.le.trans (l.trans_eq e)
  linarith

omit [IsProbabilityMeasure P] in
/-- The mean of a difference of two values of the slope. -/
lemma slopeMean [IsFiniteMeasure P] {V : Ω → ℝ} (mV : Measurable V) {ε q : ℝ} (he : 0 < ε)
    (hq : ∀ u, P.real {ω | u ≤ V ω ∧ V ω ≤ u+ε} ≤ q) (z y : ℝ) :
    (∫ ω, |h ε z (V ω + y) - h ε z (V ω)| ∂P) ≤ |y| * (q/ε) := by
  let I (θ : ℝ) (ω : Ω) := (Icc z (z+ε)).indicator (1 : ℝ → ℝ) (V ω + y*θ)
  have mI : Measurable (Function.uncurry I) :=
    (measurable_one.indicator measurableSet_Icc).comp
      (by fun_prop : Measurable fun p : ℝ × Ω => V p.2 + y*p.1)
  have bI (θ ω) : ‖I θ ω‖ ≤ 1 := by
    simp only [I,indicator]; split_ifs <;> simp
  have val (θ : ℝ) : (∫ ω, I θ ω ∂P) = P.real {ω | z - y*θ ≤ V ω ∧ V ω ≤ z - y*θ + ε} := by
    have e : I θ = {ω | z - y*θ ≤ V ω ∧ V ω ≤ z - y*θ + ε}.indicator 1 := by
      funext ω
      have : (V ω + y*θ ∈ Icc z (z+ε)) ↔ (z - y*θ ≤ V ω ∧ V ω ≤ z - y*θ + ε) := by
        rw [mem_Icc]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
      simp only [I,indicator,this,mem_ofPred_eq,Pi.one_apply]
    rw [e]
    exact integral_indicator_one ((measurableSet_le measurable_const mV).inter
      (measurableSet_le mV measurable_const))
  simp_rw [h_diff he]
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]; infer_instance
  have sw := intervalIntegral_integral_swap (μ := P) (a := 0) (b := 1) (f := I)
    (Integrable.of_bound mI.aestronglyMeasurable 1 (Eventually.of_forall fun _ => bI _ _))
  rw [integral_const_mul,show (∫ ω, (∫ θ in (0:ℝ)..1, (Icc z (z+ε)).indicator 1 (V ω + y*θ)) ∂P) =
    ∫ θ in (0:ℝ)..1, ∫ ω, I θ ω ∂P from sw.symm]
  have l : (∫ θ in (0:ℝ)..1, ∫ ω, I θ ω ∂P) ≤ q := by
    have i : IntervalIntegrable (fun θ => ∫ ω, I θ ω ∂P) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      apply Integrable.of_bound (C := q)
      · exact mI.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards with θ
        rw [val,Real.norm_of_nonneg measureReal_nonneg]; exact hq _
    simpa using intervalIntegral.integral_mono_on zero_le_one i
      (intervalIntegrable_const (c := q)) (fun θ _ => (val θ).trans_le (hq _))
  calc _ ≤ |y|/ε * q := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by ring

include H i3 in
/-- Step 2: one summand left out. -/
lemma leaveOut (k : ℕ) {ε q : ℝ} (he : 0 < ε)
    (hq : ∀ u, P.real {ω | u ≤ Std.V X k ω ∧ Std.V X k ω ≤ u+ε} ≤ q) (z : ℝ) :
    |(∫ ω, h ε z (avg X (k+1) ω) ∂P) - ∫ x, h ε z x ∂G| ≤
      2 * beta X P / √((k:ℝ)+1) * (4 + q/ε) := by
  have q0 : 0 ≤ q := measureReal_nonneg.trans (hq 0)
  have mX := H.meas
  have mV := H.measV k
  have mS : Measurable (avg X (k+1)) := by unfold avg; fun_prop
  have hh := h_cont (ε := ε) z
  have hc (x) : |h ε z x - ∫ y, h ε z y ∂G| ≤ 1 := by
    have b := between he z G
    have m := h_mem (ε := ε) z x
    rw [abs_le]
    constructor <;> linarith [cdf_nonneg G z,cdf_le_one G (z+ε)]
  obtain ⟨⟨f,sf,_⟩,bd,_⟩ := Stein.stein.{0} hh hc
  have cf := sf.2.1
  have cd := cf.continuous_deriv le_rfl
  let K (y : ℝ) := |y| * (4 + q/ε)
  have mean (y : ℝ) : (∫ ω, |deriv f (Std.V X k ω + y) - deriv f (Std.V X k ω)| ∂P) ≤ K y := by
    have iV := ((H.lpV k).integrable (by norm_num)).abs
    have i1 : Integrable (fun ω => 2*1 + 2*1*|Std.V X k ω|) P :=
      (integrable_const _).add (iV.const_mul _)
    have i2 : Integrable (fun ω => |h ε z (Std.V X k ω + y) - h ε z (Std.V X k ω)|) P :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
        have a := h_mem (ε := ε) z (Std.V X k ω + y)
        have b := h_mem (ε := ε) z (Std.V X k ω)
        rw [Real.norm_eq_abs,abs_abs,abs_le]; constructor <;> linarith)
    have i0 : Integrable (fun ω => |deriv f (Std.V X k ω + y) - deriv f (Std.V X k ω)|) P :=
      Integrable.of_bound (by fun_prop) (2*1+2*1) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (add_le_add (bd f sf _).2.2 (bd f sf _).2.2))
    refine (integral_mono i0 ((i1.const_mul |y|).add i2)
      fun ω => Stein.change hh hc sf _ _).trans ?_
    rw [integral_add' (i1.const_mul |y|) i2,integral_const_mul,
      integral_add (integrable_const _) (iV.const_mul _),
      integral_const_mul (2*1) (fun ω => |Std.V X k ω|)]
    simp only [integral_const,probReal_univ,one_smul]
    have a := mul_le_mul_of_nonneg_left (H.absV k) (abs_nonneg y)
    have b := slopeMean mV he hq z y
    unfold K
    linarith
  have r0 : 0 < √((k:ℝ)+1) := by positivity
  have pt (x : ℝ) : (1+x^2) * K (x/√((k:ℝ)+1)) =
      (4+q/ε)/√((k:ℝ)+1) * (|x| + |x|^3) := by
    unfold K
    rw [abs_div,abs_of_pos r0,pow_succ |x| 2,sq_abs]; ring
  have i1 := ((H.lp 0).integrable (by norm_num)).abs
  rw [meanEquation hh hc sf mS]
  refine (H.error k cf (fun x => (bd f sf x).1) (fun x => (bd f sf x).2.2)
    (K := K) (by unfold K; fun_prop) ?_ mean ?_).trans ?_
  · intro y θ hθ
    unfold K
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg y) hθ.2) (by positivity)
  · simp_rw [pt]
    exact (((H.same k).comp (u := fun x => |x| + |x|^3) (by fun_prop)).integrable_iff.mpr
      (show Integrable ((fun x => |x| + |x|^3) ∘ X 0) P from i1.add i3)).const_mul _
  · rw [H.law (F := fun x => (1+x^2) * K (x/√((k:ℝ)+1))) (by unfold K; fun_prop) k]
    simp_rw [pt]
    rw [integral_const_mul,integral_add i1 i3]
    have : (∫ ω, |X 0 ω| ∂P) + (∫ ω, |X 0 ω|^3 ∂P) ≤ 2 * beta X P := by
      have := (absOne H).trans (beta_one H i3)
      unfold beta at *; linarith
    calc _ ≤ (4+q/ε)/√((k:ℝ)+1) * (2 * beta X P) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- The distribution function of the sum. -/
abbrev F (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) := P.real {ω | avg X n ω ≤ x}

lemma F_cdf (mX : ∀ i, Measurable (X i)) (n : ℕ) :
    IsProbabilityMeasure (P.map (avg X n)) ∧ ∀ x, cdf (P.map (avg X n)) x = F X P n x := by
  have mS : Measurable (avg X n) := by unfold avg; fun_prop
  have pr : IsProbabilityMeasure (P.map (avg X n)) :=
    ⟨by rw [Measure.map_apply mS MeasurableSet.univ]; simp⟩
  refine ⟨pr,fun x => ?_⟩
  rw [cdf_eq_real,map_measureReal_apply mS measurableSet_Iic]; rfl

include H in
/-- Step 3: a short interval, from the bound `d` for one summand less. -/
lemma short {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : ∀ x, |F X P k x - Phi x| ≤ d) {ε : ℝ}
    (he : 0 < ε) (u : ℝ) :
    P.real {ω | u ≤ Std.V X k ω ∧ Std.V X k ω ≤ u+ε} ≤ 2*d + ε := by
  have mX := H.meas
  obtain ⟨pr,ec⟩ := F_cdf (P := P) mX k
  have mS : Measurable (avg X k) := by unfold avg; fun_prop
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  set r := √((k:ℝ)+1)/√k with hr
  have r0 : 0 < r := by positivity
  have r2 : r ≤ √2 := by
    rw [hr,← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ kp]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ev : {ω | u ≤ Std.V X k ω ∧ Std.V X k ω ≤ u+ε} = avg X k ⁻¹' Icc (u*r) ((u+ε)*r) := by
    ext ω
    have e : avg X k ω = Std.V X k ω * r := by
      rw [avg,Std.V,hr]; field_simp
    simp only [mem_ofPred_eq,mem_preimage,mem_Icc,e,mul_le_mul_iff_left₀ r0]
  rw [ev,← map_measureReal_apply mS measurableSet_Icc]
  apply le_of_forall_pos_le_add
  intro η hη
  have ab : u*r ≤ (u+ε)*r := by nlinarith
  have dn := density (show u*r-η ≤ (u+ε)*r by linarith)
  have s : (P.map (avg X k)).real (Icc (u*r) ((u+ε)*r)) ≤
      (P.map (avg X k)).real (Ioc (u*r-η) ((u+ε)*r)) :=
    measureReal_mono (fun x hx => ⟨by linarith [hx.1],hx.2⟩)
  rw [Weak.mass _ (show u*r-η ≤ (u+ε)*r by linarith),ec,ec] at s
  have p := (abs_le.mp (hd ((u+ε)*r))).2
  have q := (abs_le.mp (hd (u*r-η))).1
  have c0 : 0 < (√(2*Real.pi))⁻¹ := by positivity
  have t1 : (√(2*Real.pi))⁻¹ * (ε*r) ≤ ε := by
    have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right r2 c0.le).trans
      root_bounds.2) he.le
    linarith
  have t2 := mul_le_mul_of_nonneg_right root_bounds.1 hη.le
  linarith

include H i3 in
/-- Step 4: the recursion. -/
lemma recursion {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : ∀ x, |F X P k x - Phi x| ≤ d) (x : ℝ) :
    |F X P (k+1) x - Phi x| ≤ 14 * beta X P / √((k:ℝ)+1) + d/2 := by
  obtain ⟨pr,ec⟩ := F_cdf (P := P) H.meas (k+1)
  have mX := H.meas
  have mS : Measurable (avg X (k+1)) := by unfold avg; fun_prop
  have b1 := beta_one H i3
  have r0 : 0 < √((k:ℝ)+1) := by positivity
  let ε := 8 * beta X P / √((k:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have s := steps he (P.map (avg X (k+1))) (e := 2 * beta X P / √((k:ℝ)+1) * (4 + (2*d+ε)/ε))
    (fun z => by
      rw [integral_map mS.aemeasurable (h_cont z).aestronglyMeasurable]
      exact leaveOut H i3 k he (short H hk hd he) z) x
  rw [ec] at s
  refine s.trans (le_of_eq ?_)
  unfold ε
  field_simp
  ring

include H i3 in
/-- Step 5: the bound for standardised variables. -/
lemma bound (n : ℕ) (hn : 1 ≤ n) : ∀ x, |F X P n x - Phi x| ≤ 48 * beta X P / √n := by
  have b1 := beta_one H i3
  induction n, hn using Nat.le_induction with
  | base =>
    intro x
    have a : F X P 1 x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
    have b : 0 ≤ Phi x ∧ Phi x ≤ 1 := by
      rw [← cdf_G]; exact ⟨cdf_nonneg _ _,cdf_le_one _ _⟩
    simp only [Nat.cast_one,Real.sqrt_one,div_one]
    rw [abs_le]; constructor <;> linarith [a.1,a.2]
  | succ k hk ih =>
    intro x
    refine (recursion H i3 hk ih x).trans ?_
    have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
    have r0 : 0 < √((k:ℝ)+1) := by positivity
    have r1 : 0 < √(k:ℝ) := by positivity
    have q : √((k:ℝ)+1) ≤ √2 * √k := by
      rw [← Real.sqrt_mul two_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
    have s2 : √2 ≤ 17/12 := Real.sqrt_le_iff.mpr (by norm_num)
    have inv : 1/√(k:ℝ) ≤ (17/12) / √((k:ℝ)+1) := by
      rw [div_le_div_iff₀ r1 r0]; nlinarith
    have := mul_le_mul_of_nonneg_left inv (by positivity : 0 ≤ 24 * beta X P)
    push_cast
    calc 14 * beta X P / √((k:ℝ)+1) + 48 * beta X P / √k / 2
        = 14 * beta X P / √((k:ℝ)+1) + 24 * beta X P * (1/√k) := by ring
      _ ≤ 14 * beta X P / √((k:ℝ)+1) + 24 * beta X P * ((17/12) / √((k:ℝ)+1)) := by linarith
      _ = _ := by ring

/-! Step 6: fair signs. -/

section signs
variable (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
  (fair : ∀ i, P.real {ω | X i ω = 1} = 1/2 ∧ P.real {ω | X i ω = -1} = 1/2)

/-- The probability that the sum of `n` signs is `a`. -/
def p (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (a : ℝ) :=
  P.real {ω | ∑ i ∈ Finset.range n, X i ω = a}

include mX ind fair
lemma walk (n : ℕ) (a : ℝ) : p X P (n+1) a = (p X P n (a-1) + p X P n (a+1))/2 := by
  let T (ω : Ω) := ∑ i ∈ Finset.range n, X i ω
  have mT : Measurable T := by unfold T; fun_prop
  have hi : IndepFun T (X n) P := by
    have := ind.indepFun_finsetSum_of_notMem mX (s := Finset.range n) (i := n) (by simp)
    rwa [show (∑ j ∈ Finset.range n, X j) = T by funext ω; simp [T]] at this
  have pr (b c : ℝ) : P.real ({ω | T ω = b} ∩ {ω | X n ω = c}) =
      P.real {ω | T ω = b} * P.real {ω | X n ω = c} := by
    have := hi.measure_inter_preimage_eq_mul {b} {c} (measurableSet_singleton b)
      (measurableSet_singleton c)
    exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_mul
  have m (b : ℝ) (Y : Ω → ℝ) (h : Measurable Y) : MeasurableSet {ω | Y ω = b} :=
    h (measurableSet_singleton b)
  have d : Disjoint {ω | X n ω = 1} {ω | X n ω = -1} := disjoint_left.mpr fun ω h h' => by
    simp only [mem_ofPred_eq] at h h'; linarith
  have full : ∀ᵐ ω ∂P, X n ω = 1 ∨ X n ω = -1 := by
    have e : P.real ({ω | X n ω = 1} ∪ {ω | X n ω = -1}) = 1 := by
      rw [measureReal_union d (m _ _ (mX n)),(fair n).1,(fair n).2]; norm_num
    have := (probReal_compl_eq_one_sub ((m 1 _ (mX n)).union (m (-1) _ (mX n)))).trans
      (by rw [e,sub_self])
    exact (measureReal_eq_zero_iff).mp this
  have e : {ω | ∑ i ∈ Finset.range (n+1), X i ω = a} =ᵐ[P]
      (({ω | T ω = a-1} ∩ {ω | X n ω = 1}) ∪ ({ω | T ω = a+1} ∩ {ω | X n ω = -1}) : Set Ω) := by
    filter_upwards [full] with ω hw
    change ∑ i ∈ Finset.range (n+1), X i ω = a ↔ (T ω = a-1 ∧ X n ω = 1) ∨
      (T ω = a+1 ∧ X n ω = -1)
    rw [Finset.sum_range_succ]
    change T ω + X n ω = a ↔ _
    constructor
    · intro h
      rcases hw with hw|hw
      · exact .inl ⟨by linarith,hw⟩
      · exact .inr ⟨by linarith,hw⟩
    · rintro (⟨h,h'⟩|⟨h,h'⟩) <;> linarith
  rw [p,measureReal_congr e,measureReal_union
    (d.mono inter_subset_right inter_subset_right) ((m _ _ mT).inter (m _ _ (mX n))),pr,pr,
    (fair n).1,(fair n).2]
  unfold p; ring

lemma count (n : ℕ) : (∀ j : ℕ, p X P n (2*j-n) = n.choose j / 2^n) ∧
    ∀ i : ℕ, p X P n (-n-2-2*i) = 0 := by
  induction n with
  | zero =>
    constructor
    · intro j
      cases j with
      | zero => simp [p]
      | succ j =>
        have : ¬ (0:ℝ) = 2*(j+1) := by positivity
        simp [p,this]
    · intro i
      have : ¬ (0:ℝ) = -2-2*i := by have := Nat.cast_nonneg (α := ℝ) i; intro h; linarith
      simp [p,this]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · intro j
      rw [walk mX ind fair]
      cases j with
      | zero =>
        have h0 := b 0
        have h1 := a 0
        rw [show (2*((0:ℕ):ℝ) - ((n+1:ℕ):ℝ)) - 1 = -n-2-2*(0:ℕ) by push_cast; ring,h0,
          show (2*((0:ℕ):ℝ) - ((n+1:ℕ):ℝ)) + 1 = 2*(0:ℕ)-n by push_cast; ring,h1]
        simp [pow_succ]; ring
      | succ j =>
        rw [show (2*((j+1:ℕ):ℝ) - ((n+1:ℕ):ℝ)) - 1 = 2*j-n by push_cast; ring,a j,
          show (2*((j+1:ℕ):ℝ) - ((n+1:ℕ):ℝ)) + 1 = 2*(j+1:ℕ)-n by push_cast; ring,a (j+1),
          Nat.choose_succ_succ]
        push_cast; ring
    · intro i
      rw [walk mX ind fair,show (-((n+1:ℕ):ℝ)-2-2*i) - 1 = -n-2-2*(i+1:ℕ) by push_cast; ring,b,
        show (-((n+1:ℕ):ℝ)-2-2*i) + 1 = -n-2-2*i by push_cast; ring,b]
      simp

omit mX ind fair in
lemma central (k : ℕ) (hk : 1 ≤ k) :
    1/(2*√((2*k:ℕ):ℝ)) ≤ ((2*k).choose k : ℝ)/2^(2*k) := by
  let w (k : ℕ) := ((2*k).choose k : ℝ)/2^(2*k)
  have w0 (k) : 0 ≤ w k := by unfold w; positivity
  have next (k : ℕ) : w (k+1) = w k * ((2*k+1)/(2*k+2)) := by
    have e := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom] at e
    have e' : ((k:ℝ)+1) * ((2*(k+1)).choose (k+1)) = 2*(2*k+1) * ((2*k).choose k) := by
      exact_mod_cast e
    unfold w
    rw [show 2*(k+1) = 2*k+2 by ring,pow_add] at *
    field_simp
    linear_combination e'
  have sq : 1/4 ≤ k * w k ^ 2 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [w,Nat.choose]
    | succ k hk ih =>
      refine ih.trans ?_
      rw [next]; push_cast
      rw [show ((k:ℝ)+1) * (w k * ((2*k+1)/(2*k+2)))^2 = w k ^2 * ((2*k+1)^2/(4*(k+1))) by
        field_simp; ring,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]; nlinarith
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have a : 1/(2*√k) ≤ w k := by
    apply (sq_le_sq₀ (by positivity) (w0 k)).mp
    rw [div_pow,mul_pow,Real.sq_sqrt kp.le,div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ a
  apply one_div_le_one_div_of_le (by positivity)
  have : √(k:ℝ) ≤ √((2*k:ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  linarith

lemma jump (n : ℕ) (ev : Even n) (hn : 0 < n) :
    P.real {ω | avg X n ω = 0} = n.choose (n/2) / 2^n ∧
    1/(2*√n) ≤ (n.choose (n/2) : ℝ) / 2^n ∧ ∃ x, 1/(4*√n) ≤ |F X P n x - Phi x| := by
  obtain ⟨k,rfl⟩ := ev.two_dvd
  have k1 : 1 ≤ k := by omega
  have half : 2*k/2 = k := by omega
  have r0 : 0 < √((2*k:ℕ):ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have mS : Measurable (avg X (2*k)) := by unfold avg; fun_prop
  have eq : P.real {ω | avg X (2*k) ω = 0} = (2*k).choose k / 2^(2*k) := by
    rw [← (count mX ind fair (2*k)).1 k,p]
    congr 1; ext ω
    simp only [mem_ofPred_eq,avg,div_eq_zero_iff,r0.ne',or_false]
    push_cast; rw [sub_self]
  rw [half]
  refine ⟨eq,central k k1,?_⟩
  by_contra! no
  set e := 1/(4*√((2*k:ℕ):ℝ)) with he
  have eta : 2*e ≤ P.real {ω | avg X (2*k) ω = 0} := by
    rw [eq]; refine le_trans (le_of_eq ?_) (central k k1)
    rw [he]; field_simp; norm_num
  let t := e - |F X P (2*k) 0 - Phi 0|
  have t0 : 0 < t := sub_pos.mpr (no 0)
  have left : F X P (2*k) (-t) + P.real {ω | avg X (2*k) ω = 0} ≤ F X P (2*k) 0 := by
    have d : Disjoint {ω | avg X (2*k) ω ≤ -t} {ω | avg X (2*k) ω = 0} :=
      disjoint_left.mpr fun ω h h' => by simp only [mem_ofPred_eq] at h h'; linarith
    have m : MeasurableSet {ω | avg X (2*k) ω = 0} := mS (measurableSet_singleton 0)
    unfold F
    rw [← measureReal_union d m]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω (h|h) <;> simp only [mem_ofPred_eq] at h ⊢ <;> linarith
  have con := density (show -t ≤ 0 by linarith)
  have c := mul_le_mul_of_nonneg_right root_bounds.1 t0.le
  have a := (abs_lt.mp (no (-t))).1
  have b := le_abs_self (F X P (2*k) 0 - Phi 0)
  have : t = e - |F X P (2*k) 0 - Phi 0| := rfl
  linarith

end signs

/-- prob.central-limit.berry-esseen.proof. The bound with the constant `48`, and the example of fair
signs, which shows that the order is right. -/
theorem berryEsseen :
    (∀ {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X 0) P P) → ∀ {m s : ℝ}, 0 < s → P[X 0] = m →
      (∫ ω, (X 0 ω - m)^2 ∂P) = s^2 → Integrable (fun ω => |X 0 ω - m|^3) P →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |P.real {ω | S X m s n ω ≤ x} - Phi x| ≤
        48 * ((∫ ω, |X 0 ω - m|^3 ∂P) / s^3) / √n) ∧
    (∀ {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.real {ω | X i ω = 1} = 1/2 ∧ P.real {ω | X i ω = -1} = 1/2) →
      ∀ n : ℕ, Even n → 0 < n →
        P.real {ω | S X 0 1 n ω = 0} = n.choose (n/2) / 2^n ∧
        1/(2*√n) ≤ (n.choose (n/2) : ℝ) / 2^n ∧
        ∃ x, 1/(4*√n) ≤ |P.real {ω | S X 0 1 n ω ≤ x} - Phi x|) := by
  constructor
  · intro X mX ind same m s hs mean var third n hn x
    obtain ⟨H,e⟩ := standardise mX ind same hs mean var
    have pt (ω) : |(X 0 ω - m)/s|^3 = |X 0 ω - m|^3 / s^3 := by
      rw [abs_div,abs_of_pos hs,div_pow]
    have b := bound H (by simp_rw [pt]; exact third.div_const _) n hn x
    unfold F beta at b
    simp_rw [pt] at b
    rwa [e,integral_div] at b
  · intro X mX ind fair n ev hn
    have e : S X 0 1 n = avg X n := by funext ω; simp [S,avg]
    rw [e]
    exact jump mX ind fair n ev hn

end Arche.Lessons.CentralLimit.BerryEsseen
