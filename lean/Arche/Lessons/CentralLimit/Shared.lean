import Mathlib
import Arche.Lessons.LimitTheorems.CltReplacement
import Arche.Lessons.CentralLimit.Standardise
import Arche.Lessons.CentralLimit.Stein

/-! Lemmas for the proofs that leave out one summand (`CltStein`, `BerryEsseen`): the passage to
mean `0` and variance `1`, and the mean of `S f(S)`. The variable left out is the last one. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open Arche.Lessons.LimitTheorems.CltReplacement (avg S)
noncomputable section
namespace Arche.Lessons.CentralLimit.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean of Stein's equation with `T` in place of `x`. -/
lemma meanEquation {h f : ℝ → ℝ} (hh : Continuous h) {c : ℝ}
    (hc : ∀ x, |h x - ∫ y, h y ∂Stein.G| ≤ c) (sf : Stein.Sol h f) {T : Ω → ℝ}
    (mT : Measurable T) : (∫ ω, h (T ω) ∂P) - (∫ x, h x ∂Stein.G) =
      ∫ ω, (deriv f (T ω) - T ω * f (T ω)) ∂P := by
  have i : Integrable (fun ω => h (T ω)) P :=
    Integrable.of_bound (hh.measurable.comp mT).aestronglyMeasurable (c + |∫ y, h y ∂Stein.G|)
      (Eventually.of_forall fun ω => by
        have := abs_add_le (h (T ω) - ∫ y, h y ∂Stein.G) (∫ y, h y ∂Stein.G)
        rw [sub_add_cancel] at this
        exact this.trans (add_le_add_left (hc _) _))
  simp_rw [sf.2.2]
  rw [integral_sub i (integrable_const _)]; simp

/-- Independent variables with one law, mean `0` and variance `1`. -/
structure Std (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  meas : ∀ i, Measurable (X i)
  ind : iIndepFun X P
  same : ∀ i, IdentDistrib (X i) (X 0) P P
  zero : (∫ ω, X 0 ω ∂P) = 0
  one : (∫ ω, X 0 ω ^ 2 ∂P) = 1

/-- Replace `X i` by `(X i - m)/s`. -/
lemma standardise {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2) :
    Std (fun i ω => (X i ω - m)/s) P ∧ avg (fun i ω => (X i ω - m)/s) = S X m s := by
  have iv : Integrable (fun ω => (X 0 ω - m)^2) P := by
    by_contra hn
    rw [integral_undef hn] at variance
    exact (sq_pos_of_pos hs).ne variance
  have i := (memLp_one_iff_integrable.mp (((memLp_two_iff_integrable_sq
    (f := fun ω => X 0 ω - m) (by fun_prop)).mpr iv).mono_exponent (by simp)))
  have ix : Integrable (X 0) P :=
    (i.add (integrable_const m)).congr (Eventually.of_forall fun ω => by simp)
  refine ⟨⟨fun i => by fun_prop,ind.comp (fun _ x => (x-m)/s) (by fun_prop),
    fun i => (same i).comp (u := fun x => (x-m)/s) (by fun_prop),?_,?_⟩,?_⟩
  · rw [integral_div,integral_sub ix (integrable_const _),mean]; simp
  · simp only [div_pow]
    rw [integral_div,variance,div_self (by positivity)]
  · funext n ω
    simp only [avg,S]
    rw [← Finset.sum_div,Finset.sum_sub_distrib]
    simp [div_eq_mul_inv]; ring

namespace Std
variable {X : ℕ → Ω → ℝ} (H : Std X P) (k : ℕ)
set_option linter.unusedSectionVars false
include H

/-- The sum without its last member, `V = S - Y`. -/
def V (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) := (∑ i ∈ Finset.range k, X i ω) / √((k:ℝ)+1)

omit H [MeasurableSpace Ω] in
lemma split (ω : Ω) : avg X (k+1) ω = V X k ω + X k ω / √((k:ℝ)+1) := by
  rw [avg,V,Finset.sum_range_succ,add_div]; push_cast; rfl

omit [IsProbabilityMeasure P] in
lemma measV : Measurable (V X k) := by have := H.meas; unfold V; fun_prop

lemma lp (i : ℕ) : MemLp (X i) 2 P := by
  have h0 : MemLp (X 0) 2 P := (memLp_two_iff_integrable_sq
    (H.meas 0).aestronglyMeasurable).mpr (by
      by_contra h
      exact zero_ne_one ((integral_undef h).symm.trans H.one))
  exact (H.same i).memLp_iff.mpr h0

lemma mean (i : ℕ) : (∫ ω, X i ω ∂P) = 0 := (H.same i).integral_eq.trans H.zero

omit [IsProbabilityMeasure P] in
lemma law {F : ℝ → ℝ} (mF : Measurable F) (i : ℕ) : (∫ ω, F (X i ω) ∂P) = ∫ ω, F (X 0 ω) ∂P :=
  ((H.same i).comp mF).integral_eq

lemma sq (i : ℕ) : (∫ ω, X i ω ^ 2 ∂P) = 1 :=
  (H.law (F := fun x => x^2) (by fun_prop) i).trans H.one

lemma indV : IndepFun (V X k) (X k) P := by
  have h := (H.ind.indepFun_finsetSum_of_notMem H.meas (s := Finset.range k) (i := k)
    (by simp)).comp (φ := fun x => x / √((k:ℝ)+1)) (ψ := id) (by fun_prop) measurable_id
  have e : V X k = (fun x => x / √((k:ℝ)+1)) ∘ (∑ j ∈ Finset.range k, X j) := by
    funext ω; simp [V]
  rw [e]; exact h

lemma lpV : MemLp (V X k) 2 P := by
  have := (memLp_finsetSum (Finset.range k) (fun i _ => H.lp i)).mul_const (√((k:ℝ)+1))⁻¹
  exact this.congr_norm (H.measV k).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simp [V,div_eq_mul_inv])

/-- The variances add up, so `E(V²) ≤ 1` and `E|V| ≤ 1`. -/
lemma absV : (∫ ω, |V X k ω| ∂P) ≤ 1 := by
  have m0 : (∫ ω, (∑ i ∈ Finset.range k, X i) ω ∂P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (H.lp i).integrable (by norm_num))]
    simp [H.mean]
  have v1 (i : ℕ) : variance (X i) P = 1 := by
    rw [variance_of_integral_eq_zero (H.meas i).aemeasurable (H.mean i)]
    exact H.sq i
  have vs : (∫ ω, (∑ i ∈ Finset.range k, X i) ω ^ 2 ∂P) = k := by
    have e := variance_of_integral_eq_zero (μ := P) (X := ∑ i ∈ Finset.range k, X i)
      (by
        have := H.meas
        exact (show Measurable (∑ i ∈ Finset.range k, X i) by fun_prop).aemeasurable) m0
    rw [IndepFun.variance_sum (fun i _ => H.lp i)
      (fun i _ j _ hij => H.ind.indepFun hij)] at e
    simp only [v1,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at e
    exact e.symm
  have s2 : (∫ ω, V X k ω ^ 2 ∂P) ≤ 1 := by
    have e : (fun ω => V X k ω ^ 2) = fun ω => (∑ i ∈ Finset.range k, X i) ω ^ 2 / ((k:ℝ)+1) := by
      funext ω
      rw [V,div_pow,Real.sq_sqrt (by positivity)]; simp
    rw [e,integral_div,vs,div_le_one (by positivity)]
    linarith
  have i1 := (H.lpV k).integrable (by norm_num)
  have i2 := (H.lpV k).integrable_sq
  calc (∫ ω, |V X k ω| ∂P) ≤ ∫ ω, (1 + V X k ω ^ 2)/2 ∂P :=
        integral_mono i1.abs (((integrable_const 1).add i2).div_const 2) fun ω => by
          dsimp only
          nlinarith [sq_nonneg (|V X k ω| - 1),sq_abs (V X k ω)]
    _ ≤ 1 := by
        rw [integral_div,integral_add (integrable_const 1) i2]
        simp; linarith

/-- All products `X i * f(S)` have the same mean: exchange two of the variables. -/
lemma swap {f : ℝ → ℝ} (mf : Measurable f) {i : ℕ} (hi : i < k+1) :
    (∫ ω, X i ω * f (avg X (k+1) ω) ∂P) = ∫ ω, X k ω * f (avg X (k+1) ω) ∂P := by
  exact Standardise.symmetry H.ind H.same (F := fun x y => x * f (y/√((k+1:ℕ):ℝ)))
    (show Measurable fun p : ℝ × ℝ => p.1 * f (p.2/√((k+1:ℕ):ℝ)) by fun_prop)
    hi (Nat.lt_succ_self k)

lemma prodInt {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    {U : Ω → ℝ} (mU : Measurable U) (i : ℕ) : Integrable (fun ω => X i ω * g (U ω)) P :=
  ((H.lp i).integrable (by norm_num)).mul_bdd (hg.measurable.comp mU).aestronglyMeasurable
    (Eventually.of_forall fun _ => hB _)

omit H [MeasurableSpace Ω] in
lemma ftc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    f (x+y) - f x = y * ∫ θ in (0:ℝ)..1, deriv f (x + θ*y) := by
  have d (θ : ℝ) : HasDerivAt (fun θ => f (x + θ*y)) (deriv f (x + θ*y) * y) θ := by
    have := (hf.differentiable one_ne_zero (x + θ*y)).hasDerivAt.comp θ
      (((hasDerivAt_id' θ).mul_const y).const_add x)
    simpa [Function.comp_def] using this
  have c : Continuous fun θ : ℝ => deriv f (x + θ*y) * y :=
    ((hf.continuous_deriv le_rfl).comp (by fun_prop)).mul_const y
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => d θ)
    (c.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at e
  simp only [one_mul,zero_mul,add_zero] at e
  rw [← e]; ring

/-- The mean of `S f(S)` with one summand left out. -/
theorem identity {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {A : ℝ} (hA : ∀ x, |f x| ≤ A) :
    (∫ ω, avg X (k+1) ω * f (avg X (k+1) ω) ∂P) =
      ∫ ω, X k ω ^ 2 * (∫ θ in (0:ℝ)..1, deriv f (V X k ω + θ*(X k ω / √((k:ℝ)+1)))) ∂P := by
  have cf := hf.continuous
  have mS : Measurable (avg X (k+1)) := by have := H.meas; unfold avg; fun_prop
  have hs : 0 < √((k:ℝ)+1) := by positivity
  have hq := Real.mul_self_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
  have a : (∫ ω, avg X (k+1) ω * f (avg X (k+1) ω) ∂P) =
      √((k:ℝ)+1) * ∫ ω, X k ω * f (avg X (k+1) ω) ∂P := by
    have e (ω) : avg X (k+1) ω * f (avg X (k+1) ω) =
        (∑ i ∈ Finset.range (k+1), X i ω * f (avg X (k+1) ω)) / √((k:ℝ)+1) := by
      rw [← Finset.sum_mul]
      nth_rw 1 [avg]
      push_cast; ring
    simp_rw [e]
    rw [integral_div,integral_finsetSum _ (fun i _ => H.prodInt cf hA mS i),
      Finset.sum_congr rfl (fun i hi => H.swap k cf.measurable (Finset.mem_range.mp hi))]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    rw [div_eq_iff hs.ne']
    linear_combination (-∫ ω, X k ω * f (avg X (k+1) ω) ∂P) * hq
  have b : (∫ ω, X k ω * f (V X k ω) ∂P) = 0 := by
    have e := ((H.indV k).symm.comp measurable_id cf.measurable).integral_fun_mul_eq_mul_integral
      (H.meas k).aestronglyMeasurable (cf.measurable.comp (H.measV k)).aestronglyMeasurable
    simpa [H.mean] using e
  have c := integral_sub (H.prodInt cf hA mS k) (H.prodInt cf hA (H.measV k) k)
  rw [b,sub_zero] at c
  rw [a,← c,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← mul_sub,split,ftc hf]
  field_simp

/-- The difference of two values, and its means along a segment. -/
def D (g : ℝ → ℝ) (p : ℝ × ℝ) := g (p.1+p.2) - g p.1
def J (g : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) := ∫ θ in (0:ℝ)..1, D g (p.1,θ*(p.2/s))
def L (g : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) := ∫ θ in (0:ℝ)..1, |D g (p.1,θ*(p.2/s))|

section
omit H [MeasurableSpace Ω]
variable {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (s : ℝ)
include hg

lemma contD : Continuous (D g) := by unfold D; fun_prop

lemma contJ : Continuous (J g s) := by
  unfold J D
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

lemma contL : Continuous (L g s) := by
  unfold L D
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

lemma contSeg (v y : ℝ) : Continuous fun θ : ℝ => D g (v,θ*y) := by unfold D; fun_prop

lemma J_eq (p : ℝ × ℝ) : J g s p = (∫ θ in (0:ℝ)..1, g (p.1 + θ*(p.2/s))) - g p.1 := by
  simp only [J,D]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ : ℝ => g (p.1 + θ*(p.2/s))).intervalIntegrable 0 1)
    intervalIntegrable_const]
  simp

omit hg in
lemma J_le (p : ℝ × ℝ) : |J g s p| ≤ L g s p :=
  intervalIntegral.abs_integral_le_integral_abs zero_le_one

omit hg in
lemma L_nonneg (p : ℝ × ℝ) : 0 ≤ L g s p := (abs_nonneg _).trans (J_le s p)

include hB
omit hg in
lemma D_le (p : ℝ × ℝ) : |D g p| ≤ 2*B := by
  refine (abs_sub _ _).trans ?_
  linarith [hB (p.1+p.2),hB p.1]

lemma L_le (p : ℝ × ℝ) : |L g s p| ≤ 2*B := by
  rw [abs_of_nonneg (L_nonneg s p)]
  have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((contSeg hg p.1 (p.2/s)).abs.intervalIntegrable 0 1)
    (intervalIntegrable_const (c := 2*B)) (fun θ _ => D_le hB _)
  simpa [L] using this

/-- Averages over `U` first, then along the segment. -/
lemma L_mean {U : Ω → ℝ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (mU : Measurable U) {K : ℝ → ℝ} (mono : ∀ y, ∀ θ ∈ Icc (0:ℝ) 1, K (θ*y) ≤ K y)
    (hK : ∀ y, (∫ ω, |D g (U ω,y)| ∂P) ≤ K y) (y : ℝ) : (∫ ω, L g s (U ω,y) ∂P) ≤ K (y/s) := by
  have mD := (contD hg).measurable
  have fub : (∫ ω, L g s (U ω,y) ∂P) = ∫ θ in (0:ℝ)..1, ∫ ω, |D g (U ω,θ*(y/s))| ∂P := by
    simp only [L,intervalIntegral.integral_of_le zero_le_one]
    apply integral_integral_swap (f := fun ω θ => |D g (U ω,θ*(y/s))|)
    apply Integrable.of_bound (C := 2*B)
    · exact (show Measurable fun p : Ω × ℝ => |D g (U p.1,p.2*(y/s))| by fun_prop
        ).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => by
        simp only [Function.uncurry,Real.norm_eq_abs,abs_abs]; exact D_le hB _
  have q : IntervalIntegrable (fun θ : ℝ => ∫ ω, |D g (U ω,θ*(y/s))| ∂P) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply Integrable.of_bound (C := 2*B)
    · exact (StronglyMeasurable.integral_prod_right (f := fun (θ : ℝ) ω =>
        |D g (U ω,θ*(y/s))|) (show Measurable fun p : ℝ × Ω => |D g (U p.2,p.1*(y/s))| by
          fun_prop).stronglyMeasurable).aestronglyMeasurable
    · filter_upwards with θ
      refine (norm_integral_le_of_norm_le_const (C := 2*B)
        (Eventually.of_forall fun _ => ?_)).trans (by simp)
      rw [Real.norm_eq_abs,abs_abs]; exact D_le hB _
  rw [fub]
  simpa using intervalIntegral.integral_mono_on zero_le_one q
    (intervalIntegrable_const (c := K (y/s))) (fun θ hθ => (hK _).trans (mono _ θ hθ))

end

omit H in
/-- Take the mean over `U` first, for a fixed value of `Y`. -/
lemma inner {U Y : Ω → ℝ} (mU : Measurable U) (mY : Measurable Y) (hi : IndepFun U Y P)
    {F : ℝ × ℝ → ℝ} (mF : Measurable F) (iF : Integrable (fun ω => F (U ω,Y ω)) P)
    {M : ℝ → ℝ} (mM : Measurable M) (iM : Integrable (fun ω => M (Y ω)) P)
    (h : ∀ y, (∫ ω, F (U ω,y) ∂P) ≤ M y) : (∫ ω, F (U ω,Y ω) ∂P) ≤ ∫ ω, M (Y ω) ∂P := by
  have pU : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply mU MeasurableSet.univ]; simp⟩
  have pY : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply mY MeasurableSet.univ]; simp⟩
  have j := (indepFun_iff_map_prod_eq_prod_map_map mU.aemeasurable mY.aemeasurable).mp hi
  have iF' : Integrable F ((P.map U).prod (P.map Y)) := by
    rw [← j]
    exact (integrable_map_measure mF.aestronglyMeasurable (mU.prodMk mY).aemeasurable).mpr iF
  rw [← integral_map (φ := fun ω => (U ω,Y ω)) (mU.prodMk mY).aemeasurable
    mF.aestronglyMeasurable,j,integral_prod_symm _ iF',← integral_map mY.aemeasurable
    mM.aestronglyMeasurable]
  refine integral_mono iF'.integral_prod_right
    ((integrable_map_measure mM.aestronglyMeasurable mY.aemeasurable).mpr iM) fun y => ?_
  dsimp only
  rw [integral_map (f := fun x => F (x,y)) mU.aemeasurable
    (mF.comp (by fun_prop : Measurable fun x : ℝ => (x,y))).aestronglyMeasurable]
  exact h y

/-- The error in Stein's equation. If `E|f'(V+y) - f'(V)| ≤ K(y)`, then
`|E(f'(S) - S f(S))| ≤ E((1 + X²) K(X/√n))`. -/
theorem error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {A B : ℝ} (hA : ∀ x, |f x| ≤ A)
    (hB : ∀ x, |deriv f x| ≤ B) {K : ℝ → ℝ} (mK : Measurable K)
    (mono : ∀ y, ∀ θ ∈ Icc (0:ℝ) 1, K (θ*y) ≤ K y)
    (hK : ∀ y, (∫ ω, |deriv f (V X k ω + y) - deriv f (V X k ω)| ∂P) ≤ K y)
    (iK : Integrable (fun ω => (1 + X k ω ^ 2) * K (X k ω / √((k:ℝ)+1))) P) :
    |∫ ω, (deriv f (avg X (k+1) ω) - avg X (k+1) ω * f (avg X (k+1) ω)) ∂P| ≤
      ∫ ω, (1 + X k ω ^ 2) * K (X k ω / √((k:ℝ)+1)) ∂P := by
  have cf := hf.continuous
  have cd := hf.continuous_deriv le_rfl
  have mS : Measurable (avg X (k+1)) := by have := H.meas; unfold avg; fun_prop
  have mV := H.measV k
  have mX := H.meas k
  set s := √((k:ℝ)+1) with hs
  have i2 := (H.lp k).integrable_sq
  have iS : Integrable (fun ω => deriv f (avg X (k+1) ω)) P :=
    Integrable.of_bound (cd.measurable.comp mS).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)
  have iV : Integrable (fun ω => deriv f (V X k ω)) P :=
    Integrable.of_bound (cd.measurable.comp mV).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)
  have iXV : Integrable (fun ω => X k ω ^ 2 * deriv f (V X k ω)) P :=
    i2.mul_bdd (cd.measurable.comp mV).aestronglyMeasurable (Eventually.of_forall fun _ => hB _)
  have mJ := (contJ cd s).measurable
  have mL := (contL cd s).measurable
  have mD := (contD cd).measurable
  have iJ : Integrable (fun ω => X k ω ^ 2 * J (deriv f) s (V X k ω,X k ω)) P :=
    i2.mul_bdd (mJ.comp (mV.prodMk mX)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (J_le _ _).trans ((le_abs_self _).trans (L_le cd hB _ _)))
  have iL : Integrable (fun ω => X k ω ^ 2 * L (deriv f) s (V X k ω,X k ω)) P :=
    i2.mul_bdd (mL.comp (mV.prodMk mX)).aestronglyMeasurable
      (Eventually.of_forall fun _ => L_le cd hB _ _)
  have iSf : Integrable (fun ω => avg X (k+1) ω * f (avg X (k+1) ω)) P := by
    have : Integrable (avg X (k+1)) P := by
      refine (((H.lpV k).integrable (by norm_num)).add
        (((H.lp k).integrable (by norm_num)).div_const s)).congr
          (Eventually.of_forall fun ω => (split k ω).symm)
    exact this.mul_bdd (cf.measurable.comp mS).aestronglyMeasurable
      (Eventually.of_forall fun _ => hA _)
  have same : (∫ ω, X k ω ^ 2 * deriv f (V X k ω) ∂P) = ∫ ω, deriv f (V X k ω) ∂P := by
    have e := ((H.indV k).symm.comp (φ := fun x => x^2) (by fun_prop)
      cd.measurable).integral_fun_mul_eq_mul_integral
      (by fun_prop) (cd.measurable.comp mV).aestronglyMeasurable
    simpa [H.sq] using e
  have e1 : (∫ ω, D (deriv f) (V X k ω,X k ω/s) ∂P) =
      (∫ ω, deriv f (avg X (k+1) ω) ∂P) - ∫ ω, deriv f (V X k ω) ∂P := by
    rw [← integral_sub iS iV]
    simp only [D,split]; rfl
  have e2 : (∫ ω, X k ω ^ 2 * J (deriv f) s (V X k ω,X k ω) ∂P) =
      (∫ ω, avg X (k+1) ω * f (avg X (k+1) ω) ∂P) - ∫ ω, deriv f (V X k ω) ∂P := by
    have pt (ω) : X k ω ^ 2 * (∫ θ in (0:ℝ)..1, deriv f (V X k ω + θ*(X k ω / s))) =
        X k ω ^ 2 * J (deriv f) s (V X k ω,X k ω) + X k ω ^ 2 * deriv f (V X k ω) := by
      rw [J_eq cd]; ring
    rw [H.identity k hf hA,← same]
    simp_rw [← hs,pt]
    rw [integral_add iJ iXV]; ring
  let F (p : ℝ × ℝ) := |D (deriv f) (p.1,p.2/s)| + p.2^2 * L (deriv f) s p
  have mF : Measurable F := by unfold F; fun_prop
  have iD : Integrable (fun ω => |D (deriv f) (V X k ω,X k ω/s)|) P :=
    Integrable.of_bound (mD.comp (mV.prodMk (mX.div_const s))).abs.aestronglyMeasurable (2*B) (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs,abs_abs]; exact D_le hB _)
  have fixed (y : ℝ) : (∫ ω, F (V X k ω,y) ∂P) ≤ (1+y^2) * K (y/s) := by
    have j1 : Integrable (fun ω => |D (deriv f) (V X k ω,y/s)|) P :=
      Integrable.of_bound (mD.comp (mV.prodMk measurable_const)).abs.aestronglyMeasurable (2*B) (Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs,abs_abs]; exact D_le hB _)
    have j2 : Integrable (fun ω => L (deriv f) s (V X k ω,y)) P :=
      Integrable.of_bound (mL.comp (mV.prodMk measurable_const)).aestronglyMeasurable (2*B)
        (Eventually.of_forall fun _ => L_le cd hB _ _)
    have l := L_mean cd hB s mV mono hK y
    simp only [F]
    rw [integral_add j1 (j2.const_mul _),integral_const_mul]
    have := hK (y/s)
    change (∫ ω, |D (deriv f) (V X k ω,y/s)| ∂P) ≤ _ at this
    linarith [mul_le_mul_of_nonneg_left l (sq_nonneg y)]
  rw [integral_sub iS iSf,show (∫ ω, deriv f (avg X (k+1) ω) ∂P) -
    (∫ ω, avg X (k+1) ω * f (avg X (k+1) ω) ∂P) = (∫ ω, D (deriv f) (V X k ω,X k ω/s) ∂P) -
      ∫ ω, X k ω ^ 2 * J (deriv f) s (V X k ω,X k ω) ∂P by rw [e1,e2]; ring]
  calc _ ≤ (∫ ω, |D (deriv f) (V X k ω,X k ω/s)| ∂P) +
        ∫ ω, X k ω ^ 2 * L (deriv f) s (V X k ω,X k ω) ∂P := by
        refine (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs
          (abs_integral_le_integral_abs.trans (integral_mono iJ.abs iL fun ω => ?_)))
        simp only [abs_mul,abs_pow,sq_abs]
        exact mul_le_mul_of_nonneg_left (J_le _ _) (sq_nonneg _)
    _ = ∫ ω, F (V X k ω,X k ω) ∂P := (integral_add iD iL).symm
    _ ≤ _ := inner mV mX (H.indV k) mF (iD.add iL)
        (M := fun y => (1+y^2) * K (y/s)) (by fun_prop) iK fixed

end Std
end Arche.Lessons.CentralLimit.Shared
