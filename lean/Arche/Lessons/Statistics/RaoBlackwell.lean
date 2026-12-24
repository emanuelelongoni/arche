import Arche.Lessons.Statistics.Defs

open MeasureTheory Set
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.RaoBlackwell

variable {X Y Θ : Type*}

open Classical in
/-- The average of `S` over the fibre `T = t`, if the series converges absolutely, and `0`
otherwise. -/
def average (T : X → Y) (κ S : X → ℝ) (t : Y) : ℝ :=
  if Summable (fun x : T ⁻¹' {t} => |κ x * S x|) then ∑' x : T ⁻¹' {t}, κ x * S x else 0

variable [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X]

lemma summable_mass {P : Measure X} {f : X → ℝ} (hf : Integrable f P) :
    Summable fun x => P.real {x} * |f x| := by
  rw [← Measure.sum_smul_dirac P] at hf
  simpa [Measure.real] using hf.summable_of_dirac

section one
variable {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {T : X → Y} {κ S : X → ℝ}

omit [∀ θ, IsProbabilityMeasure (P θ)] in
/-- Step 1: on a fibre with positive probability the series converges absolutely, and it gives the
expectation of `S` on the fibre. -/
lemma fibre (hκ : IsKernel P T κ) (θ : Θ) {f : X → ℝ} (hf : Integrable f (P θ)) {t : Y}
    (ht : (P θ).real (T ⁻¹' {t}) ≠ 0) :
    Summable (fun x : T ⁻¹' {t} => |κ x * f x|) ∧
      ∫ x in T ⁻¹' {t}, f x ∂P θ = (P θ).real (T ⁻¹' {t}) * ∑' x : T ⁻¹' {t}, κ x * f x := by
  have m (x : T ⁻¹' {t}) : (P θ).real {(x : X)} = (P θ).real (T ⁻¹' {t}) * κ x := by
    have hx : T x = t := x.2
    rw [hκ.law θ x, hx]
  constructor
  · have s := ((summable_mass hf).comp_injective
      (Subtype.val_injective (p := (· ∈ T ⁻¹' {t})))).mul_left ((P θ).real (T ⁻¹' {t}))⁻¹
    refine s.congr fun x => ?_
    simp only [Function.comp_apply]
    rw [m, abs_mul, abs_of_nonneg (hκ.nonneg x)]
    field_simp
  · rw [setIntegral_countable f (to_countable _) hf.integrableOn, ← tsum_mul_left]
    exact tsum_congr fun x => by rw [m, smul_eq_mul, mul_assoc]

/-- Step 1, second claim: `E(S 1_{T=t}) = P(T=t) S̄(t)`. It holds for all `t`. -/
lemma fibre_mean (hκ : IsKernel P T κ) (θ : Θ) (hS : Integrable S (P θ)) (t : Y) :
    ∫ x in T ⁻¹' {t}, S x ∂P θ = (P θ).real (T ⁻¹' {t}) * average T κ S t := by
  by_cases ht : (P θ).real (T ⁻¹' {t}) = 0
  · rw [ht, zero_mul, setIntegral_measure_zero]
    exact (measureReal_eq_zero_iff).1 ht
  · obtain ⟨h, e⟩ := fibre hκ θ hS ht
    rw [e, average, ite_eq_left h]

/-- The inequality of Cauchy and Schwarz for weights with the sum `1`. -/
lemma cauchySchwarz {ι : Type*} {w s : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1)
    (hs : Summable fun i => w i * s i) (hq : Summable fun i => w i * s i ^ 2) :
    (∑' i, w i * s i) ^ 2 ≤ ∑' i, w i * s i ^ 2 := by
  set m := ∑' i, w i * s i with hm
  have h := (hq.hasSum.sub (hs.hasSum.mul_left (2 * m))).add (h1.mul_left (m ^ 2))
  have := h.nonneg fun i => by
    have := mul_nonneg (hw i) (sq_nonneg (s i - m))
    nlinarith
  rw [← hm] at this
  nlinarith

omit [∀ θ, IsProbabilityMeasure (P θ)] in
/-- Step 1, third claim: `P(T=t) S̄(t)² ≤ E(S² 1_{T=t})`. -/
lemma fibre_sq (hκ : IsKernel P T κ) (θ : Θ) (hS : Integrable S (P θ))
    (hS2 : Integrable (fun x => S x ^ 2) (P θ)) (t : Y) :
    (P θ).real (T ⁻¹' {t}) * average T κ S t ^ 2 ≤ ∫ x in T ⁻¹' {t}, S x ^ 2 ∂P θ := by
  by_cases ht : (P θ).real (T ⁻¹' {t}) = 0
  · rw [ht, zero_mul]; exact integral_nonneg fun x => sq_nonneg _
  · obtain ⟨h, -⟩ := fibre hκ θ hS ht
    obtain ⟨h2, e2⟩ := fibre hκ θ hS2 ht
    have ne : (T ⁻¹' {t}).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      simp [hn] at ht
    obtain ⟨x, hx⟩ := ne
    rw [e2, average, ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (cauchySchwarz (fun i => hκ.nonneg _)
      (hκ.sum t ⟨x, hx⟩) h.of_abs h2.of_abs) measureReal_nonneg

end one

section fibres
variable {P : Measure X} {T : X → Y}

omit [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] in
lemma union (T : X → Y) : ⋃ t : range T, T ⁻¹' {(t : Y)} = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨T x, x, rfl⟩, rfl⟩

omit [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] in
lemma disjoint (T : X → Y) : Pairwise (Function.onFun Disjoint fun t : range T => T ⁻¹' {(t : Y)}) :=
  fun _ _ hst => Set.disjoint_left.2 fun _ hx hy => hst (Subtype.ext (hx.symm.trans hy))

/-- An expectation is the sum over the values of `T`. -/
lemma sumFibres {f : X → ℝ} (hf : Integrable f P) :
    HasSum (fun t : range T => ∫ x in T ⁻¹' {(t : Y)}, f x ∂P) (∫ x, f x ∂P) := by
  have : Countable (range T) := (countable_range T).to_subtype
  have := hasSum_integral_iUnion (μ := P) (f := f) (fun t : range T => .of_discrete) (disjoint T)
    hf.integrableOn
  rwa [union, setIntegral_univ] at this

omit [Countable X] in
lemma fibreCongr {f g : X → ℝ} {t : Y} (h : ∀ x, T x = t → f x = g x) :
    ∫ x in T ⁻¹' {t}, f x ∂P = ∫ x in T ⁻¹' {t}, g x ∂P :=
  setIntegral_congr_fun .of_discrete fun x hx => h x hx

omit [Countable X] in
lemma constant (f : Y → ℝ) (t : Y) :
    ∫ x in T ⁻¹' {t}, f (T x) ∂P = P.real (T ⁻¹' {t}) * f t := by
  rw [fibreCongr (g := fun _ => f t) (fun x hx => by rw [hx])]
  simp

end fibres

variable {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {T : X → Y} {κ S : X → ℝ}

/-- Step 2: the second moment of the average is finite. -/
lemma average_sq (hκ : IsKernel P T κ) (θ : Θ) (hS : Integrable S (P θ))
    (hS2 : Integrable (fun x => S x ^ 2) (P θ)) :
    Integrable (fun x => average T κ S (T x) ^ 2) (P θ) := by
  have nn (t : range T) : ∫ x in T ⁻¹' {(t : Y)}, ‖average T κ S (T x) ^ 2‖ ∂P θ =
      (P θ).real (T ⁻¹' {(t : Y)}) * average T κ S t ^ 2 := by
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact constant (fun t => average T κ S t ^ 2) t
  have : Countable (range T) := (countable_range T).to_subtype
  have := integrableOn_iUnion_of_summable_integral_norm (μ := P θ)
    (f := fun x => average T κ S (T x) ^ 2) (s := fun t : range T => T ⁻¹' {(t : Y)})
    (fun t => ?_) ?_
  · rwa [union, integrableOn_univ] at this
  · refine (integrableOn_const (C := average T κ S t ^ 2) (measure_ne_top _ _)).congr_fun
      (fun x hx => ?_) .of_discrete
    have hx : T x = t := hx
    simp [hx]
  · simp_rw [nn]
    exact Summable.of_nonneg_of_le (fun t => mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun t => fibre_sq hκ θ hS hS2 t) (sumFibres hS2).summable

omit [Countable X] in
lemma memLp {P : Measure X} {f : X → ℝ} (h : Integrable (fun x => f x ^ 2) P) : MemLp f 2 P :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 h

/-- Step 2: the right angle. -/
lemma rightAngle (hκ : IsKernel P T κ) (θ : Θ) (hS : Integrable S (P θ))
    (hS2 : Integrable (fun x => S x ^ 2) (P θ)) (f : Y → ℝ)
    (hf : Integrable (fun x => f (T x) ^ 2) (P θ)) :
    Integrable (fun x => (S x - average T κ S (T x)) * f (T x)) (P θ) ∧
      ∫ x, (S x - average T κ S (T x)) * f (T x) ∂P θ = 0 := by
  have hA := average_sq hκ θ hS hS2
  have i : Integrable (fun x => (S x - average T κ S (T x)) * f (T x)) (P θ) :=
    ((memLp hS2).sub (memLp hA)).integrable_mul (memLp hf)
  refine ⟨i, ?_⟩
  rw [← (sumFibres (T := T) i).tsum_eq]
  convert tsum_zero with t
  rw [fibreCongr
    (g := fun x => (S x - average T κ S t) * f t) (fun x hx => by rw [hx]),
    integral_mul_const, integral_sub hS.integrableOn (integrableOn_const (measure_ne_top _ _)),
    fibre_mean hκ θ hS]
  simp

/-- prob.statistics.rao-blackwell.proof. The average depends on `T`, `κ` and `S` only. For every
`θ` it has a finite second moment, (a) the same expectation, and (b) the square errors add up;
so the error does not increase, and it decreases unless `S = S̄(T)` almost surely. -/
theorem raoBlackwell (hκ : IsKernel P T κ) (hS2 : ∀ θ, Integrable (fun x => S x ^ 2) (P θ))
    (g : Θ → ℝ) :
    (∀ θ, Integrable (fun x => average T κ S (T x) ^ 2) (P θ) ∧
      -- (a)
      ∫ x, average T κ S (T x) ∂P θ = ∫ x, S x ∂P θ ∧
      -- (b)
      ∫ x, (S x - g θ) ^ 2 ∂P θ = ∫ x, (average T κ S (T x) - g θ) ^ 2 ∂P θ +
        ∫ x, (S x - average T κ S (T x)) ^ 2 ∂P θ ∧
      ∫ x, (average T κ S (T x) - g θ) ^ 2 ∂P θ ≤ ∫ x, (S x - g θ) ^ 2 ∂P θ ∧
      (¬ (∀ᵐ x ∂P θ, S x = average T κ S (T x)) →
        ∫ x, (average T κ S (T x) - g θ) ^ 2 ∂P θ < ∫ x, (S x - g θ) ^ 2 ∂P θ)) ∧
    (IsUnbiased P g S → IsUnbiased P g fun x => average T κ S (T x)) := by
  have hS (θ : Θ) : Integrable S (P θ) := (memLp (hS2 θ)).integrable (by norm_num)
  have hA2 (θ : Θ) := average_sq hκ θ (hS θ) (hS2 θ)
  have hA (θ : Θ) : Integrable (fun x => average T κ S (T x)) (P θ) :=
    (memLp (hA2 θ)).integrable (by norm_num)
  have a (θ : Θ) : ∫ x, average T κ S (T x) ∂P θ = ∫ x, S x ∂P θ := by
    have := (rightAngle hκ θ (hS θ) (hS2 θ) (fun _ => 1) (by simp)).2
    simp only [mul_one] at this
    rw [integral_sub (hS θ) (hA θ)] at this
    linarith
  refine ⟨fun θ => ?_, fun h => ⟨.of_discrete, hA, fun θ => (a θ).trans (h.mean θ)⟩⟩
  have d1 : Integrable (fun x => (average T κ S (T x) - g θ) ^ 2) (P θ) :=
    ((memLp (hA2 θ)).sub (memLp_const (g θ))).integrable_sq
  have d2 : Integrable (fun x => (S x - average T κ S (T x)) ^ 2) (P θ) :=
    ((memLp (hS2 θ)).sub (memLp (hA2 θ))).integrable_sq
  obtain ⟨i, z⟩ := rightAngle hκ θ (hS θ) (hS2 θ) (fun t => average T κ S t - g θ) d1
  have b : ∫ x, (S x - g θ) ^ 2 ∂P θ = ∫ x, (average T κ S (T x) - g θ) ^ 2 ∂P θ +
        ∫ x, (S x - average T κ S (T x)) ^ 2 ∂P θ := by
    calc _ = ∫ x, ((average T κ S (T x) - g θ) ^ 2 + (S x - average T κ S (T x)) ^ 2) +
          2 * ((S x - average T κ S (T x)) * (average T κ S (T x) - g θ)) ∂P θ :=
          integral_congr_ae (.of_forall fun x => by ring)
      _ = _ := by
        have e := integral_add (d1.add d2) (i.const_mul 2)
        simp only [Pi.add_apply] at e
        rw [e, integral_add d1 d2, integral_const_mul, z, mul_zero, add_zero]
  have n : 0 ≤ ∫ x, (S x - average T κ S (T x)) ^ 2 ∂P θ := integral_nonneg fun x => sq_nonneg _
  refine ⟨hA2 θ, a θ, b, by linarith, fun hne => ?_⟩
  refine lt_of_le_of_ne (by linarith) fun e => hne ?_
  have z0 : ∫ x, (S x - average T κ S (T x)) ^ 2 ∂P θ = 0 := by linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) d2).1 z0] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

end Arche.Lessons.Statistics.RaoBlackwell
