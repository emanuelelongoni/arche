import Arche.Lessons.Statistics.Defs

open MeasureTheory Set
open scoped ENNReal
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.Sufficient

variable {X Y Θ : Type*} [MeasurableSpace X]

/-- The product formula of Fisher and Neyman. -/
def ProductFormula (P : Θ → Measure X) (T : X → Y) (g : Θ → range T → ℝ) (h : X → ℝ) : Prop :=
  (∀ θ t, 0 ≤ g θ t) ∧ (∀ x, 0 ≤ h x) ∧ ∀ θ x, (P θ).real {x} = g θ ⟨T x, x, rfl⟩ * h x

/-- Step 1: from the kernel to the product. -/
lemma toProduct {P : Θ → Measure X} {T : X → Y} {κ : X → ℝ} (hκ : IsKernel P T κ) :
    ProductFormula P T (fun θ t => (P θ).real (T ⁻¹' {(t : Y)})) κ :=
  ⟨fun _ _ => measureReal_nonneg, hκ.nonneg, hκ.law⟩

/-- The sum `H(t)` over a fibre, a number in `[0,∞]`. -/
def H (T : X → Y) (h : X → ℝ) (t : Y) : ℝ≥0∞ := ∑' x : T ⁻¹' {t}, ENNReal.ofReal (h x)

variable [Countable X] [DiscreteMeasurableSpace X]

/-- The law of `T`: the product formula summed over a fibre, with `0 · ∞ = 0`. -/
lemma lawT {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {T : X → Y}
    {g : Θ → range T → ℝ} {h : X → ℝ} (hp : ProductFormula P T g h) (θ : Θ) (t : range T) :
    P θ (T ⁻¹' {(t : Y)}) = ENNReal.ofReal (g θ t) * H T h t := by
  rw [← Measure.tsum_indicator_apply_singleton (P θ) _ (.of_discrete),
    ← tsum_subtype (T ⁻¹' {(t : Y)}) (fun x => P θ {x}), H, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hx : (⟨T x, x, rfl⟩ : range T) = t := Subtype.ext x.2
  rw [← ENNReal.ofReal_mul (hp.1 θ t), show g θ t = g θ ⟨T x, x, rfl⟩ by rw [hx], ← hp.2.2 θ x,
    ofReal_measureReal]

/-- One chosen point in each fibre. -/
def point (T : X → Y) (x : X) : X := (⟨x, rfl⟩ : ∃ y, T y = T x).choose

omit [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] in
lemma point_spec (T : X → Y) (x : X) : T (point T x) = T x :=
  (⟨x, rfl⟩ : ∃ y, T y = T x).choose_spec

omit [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] in
lemma point_congr {T : X → Y} {x y : X} (h : T x = T y) : point T x = point T y := by
  unfold point; congr 1; simp [h]

open Classical in
/-- The kernel of Step 2, with the exceptional cases `H = 0` and `H = ∞`. -/
def kernel (T : X → Y) (h : X → ℝ) (x : X) : ℝ :=
  if H T h (T x) = 0 ∨ H T h (T x) = ∞ then (if x = point T x then 1 else 0)
  else h x / (H T h (T x)).toReal

omit [Countable X] [DiscreteMeasurableSpace X] [MeasurableSpace X] in
lemma kernel_nonneg {T : X → Y} {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (x : X) : 0 ≤ kernel T h x := by
  unfold kernel
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hh x) ENNReal.toReal_nonneg

omit [Countable X] [DiscreteMeasurableSpace X] [MeasurableSpace X] in
/-- The kernel has the sum `1` on each fibre. -/
lemma kernel_sum {T : X → Y} {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) {t : Y} (ht : t ∈ range T) :
    HasSum (fun x : T ⁻¹' {t} => kernel T h x) 1 := by
  classical
  obtain ⟨x₀, rfl⟩ := ht
  by_cases hc : H T h (T x₀) = 0 ∨ H T h (T x₀) = ∞
  · have e (x : T ⁻¹' {T x₀}) : kernel T h x =
        if x = ⟨point T x₀, point_spec T x₀⟩ then 1 else 0 := by
      have hx : T x = T x₀ := x.2
      rw [kernel, hx, ite_eq_left hc, point_congr hx]
      simp [Subtype.ext_iff]
    simp_rw [e]
    exact hasSum_ite_eq _ _
  · have e (x : T ⁻¹' {T x₀}) : kernel T h x = h x / (H T h (T x₀)).toReal := by
      have hx : T x = T x₀ := x.2
      rw [kernel, hx, ite_eq_right hc]
    simp_rw [e]
    push Not at hc
    have s := ENNReal.hasSum_toReal (f := fun x : T ⁻¹' {T x₀} => ENNReal.ofReal (h x)) hc.2
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at s
    simp_rw [ENNReal.toReal_ofReal (hh _)] at s
    have := s.div_const (H T h (T x₀)).toReal
    rwa [show (∑' x : T ⁻¹' {T x₀}, ENNReal.ofReal (h x)).toReal = (H T h (T x₀)).toReal from rfl,
      div_self (ENNReal.toReal_ne_zero.2 hc)] at this

/-- Step 2: from the product to the kernel. -/
lemma toKernel {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {T : X → Y}
    {g : Θ → range T → ℝ} {h : X → ℝ} (hp : ProductFormula P T g h) :
    IsKernel P T (kernel T h) := by
  have nn := kernel_nonneg (T := T) hp.2.1
  refine ⟨nn, fun x => ?_, fun t ht => kernel_sum hp.2.1 ht, fun θ x => ?_⟩
  · exact le_hasSum (kernel_sum hp.2.1 ⟨x, rfl⟩) (⟨x, rfl⟩ : T ⁻¹' {T x}) fun y _ => nn y
  · have l := lawT hp θ ⟨T x, x, rfl⟩
    by_cases hc : H T h (T x) = 0 ∨ H T h (T x) = ∞
    · -- the value `T x` has the probability zero
      have z : P θ (T ⁻¹' {T x}) = 0 := by
        rcases hc with hc | hc
        · rw [l, hc, mul_zero]
        · have g0 : ENNReal.ofReal (g θ ⟨T x, x, rfl⟩) = 0 := by
            by_contra hne
            rw [hc, ENNReal.mul_top hne] at l
            exact measure_ne_top _ _ l
          rw [l, g0, zero_mul]
      have z' : P θ {x} = 0 := measure_mono_null (by simp) z
      rw [Measure.real, Measure.real, z, z', ENNReal.toReal_zero, zero_mul]
    · rw [kernel, ite_eq_right hc, hp.2.2 θ x, Measure.real, l, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hp.1 _ _)]
      push Not at hc
      have := ENNReal.toReal_ne_zero.2 hc
      field_simp

omit [Countable X] [DiscreteMeasurableSpace X] in
/-- The kernel is the conditional probability of `X = x` given `T(X) = t`. -/
lemma conditional {P : Θ → Measure X} {T : X → Y} {κ : X → ℝ} (hκ : IsKernel P T κ) (θ : Θ) (t : Y)
    (ht : 0 < (P θ).real (T ⁻¹' {t})) (x : X) (hx : T x = t) :
    (P θ).real ({x} ∩ T ⁻¹' {t}) / (P θ).real (T ⁻¹' {t}) = κ x := by
  rw [inter_eq_left.2 (by simpa using hx), hκ.law θ x, hx]
  field_simp

/-- For tosses of a coin the number of heads is sufficient. -/
lemma coins (n : ℕ) : Sufficient (fun t : Icc (0 : ℝ) 1 => tosses n t) (heads (n := n)) := by
  have (t : Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin t) := coin_prob t.2
  have h : ProductFormula (fun t : Icc (0 : ℝ) 1 => tosses n t) (heads (n := n))
      (fun t k => (t : ℝ) ^ (k : ℕ) * (1 - (t : ℝ)) ^ (n - (k : ℕ))) (fun _ => 1) :=
    ⟨fun t k => mul_nonneg (pow_nonneg t.2.1 _) (pow_nonneg (sub_nonneg.2 t.2.2) _),
      fun _ => zero_le_one, fun t x => by rw [tosses_singleton t.2, mul_one]⟩
  exact ⟨_, toKernel h⟩

/-- prob.statistics.sufficient.proof: the theorem of Fisher and Neyman; then the meaning of the
kernel as a conditional probability, and the example of the coin. -/
theorem sufficient (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)] (T : X → Y) :
    (Sufficient P T ↔ ∃ (g : Θ → range T → ℝ) (h : X → ℝ), (∀ θ t, 0 ≤ g θ t) ∧ (∀ x, 0 ≤ h x) ∧
      ∀ θ x, (P θ).real {x} = g θ ⟨T x, x, rfl⟩ * h x) ∧
    (∀ κ, IsKernel P T κ → ∀ θ t, 0 < (P θ).real (T ⁻¹' {t}) → ∀ x, T x = t →
      (P θ).real ({x} ∩ T ⁻¹' {t}) / (P θ).real (T ⁻¹' {t}) = κ x) ∧
    ∀ n, Sufficient (fun t : Icc (0 : ℝ) 1 => tosses n t) (heads (n := n)) :=
  ⟨⟨fun ⟨_, hκ⟩ => ⟨_, _, toProduct hκ⟩, fun ⟨_, _, hp⟩ => ⟨_, toKernel hp⟩⟩,
    fun _ hκ => conditional hκ, coins⟩

end Arche.Lessons.Statistics.Sufficient
