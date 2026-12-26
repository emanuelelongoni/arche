import Arche.Lessons.Next.N14Ergodic.Arcs
import Arche.Lessons.Equidistribution.Shared
import Mathlib.MeasureTheory.Group.Prod

/-! Which maps can be divided: tripling, the reflection of the circle, and a translation of the torus
along the diagonal. -/

open MeasureTheory Set Function Filter
open scoped Topology ENNReal

namespace Arche.Lessons.Next.N14Ergodic.Divide

open Stretching Arcs Arche.Lessons.FourierSeries.Weyl

/-- The translation of the torus by `(α, α)`. -/
def diagonal (α : ℝ) (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (p.1 + α, p.2 + α)

/-- Step 2, the reflection: the points at a distance less than `1/4` from `0`. -/
lemma reflection_arc : (fun x : UnitAddCircle => -x) ⁻¹' {x | dist x 0 < 1 / 4} = {x | dist x 0 < 1 / 4} ∧
    volume {x : UnitAddCircle | dist x 0 < 1 / 4} = ENNReal.ofReal (1 / 2) := by
  constructor
  · ext x
    simp
  · change volume (Metric.ball (0 : UnitAddCircle) (1 / 4)) = _
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
    norm_num

/-- The pairs for which `y - x` has a representative in `[0, 1/2)`. -/
def strip : Set (UnitAddCircle × UnitAddCircle) := {p | rep (p.2 - p.1) ∈ Ico (0 : ℝ) (1 / 2)}

lemma measurableSet_strip : MeasurableSet strip :=
  (measurable_rep.comp (measurable_snd.sub measurable_fst)) measurableSet_Ico

/-- Step 2, the translation: the difference `y - x` does not change, and for each `x` the points `y`
form an arc of length `1/2`. -/
lemma strip_half (α : ℝ) : diagonal α ⁻¹' strip = strip ∧ volume strip = ENNReal.ofReal (1 / 2) := by
  constructor
  · ext p
    simp [strip, diagonal]
  · have e (x : UnitAddCircle) : Prod.mk x ⁻¹' strip = (fun y => y - x) ⁻¹' arc 2 0 := by
      ext y
      simp [strip, arc]
    rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_strip]
    have l (x : UnitAddCircle) : volume ((fun y => y - x) ⁻¹' arc 2 0) = ENNReal.ofReal (1 / 2) := by
      rw [(measurePreserving_sub_right volume x).measure_preimage
        (measurableSet_arc 2 0).nullMeasurableSet, length two_pos two_pos, Nat.cast_ofNat]
    simp only [e, l, lintegral_const, measure_univ, mul_one]

lemma not_zeroOne {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (h : T ⁻¹' A = A ∧ μ A = ENNReal.ofReal (1 / 2)) : ¬ ZeroOne T μ := by
  intro z
  rcases z A hA h.1 with q | q <;> rw [h.2] at q
  · norm_num at q
  · rw [ENNReal.ofReal_eq_one] at q
    norm_num at q

lemma diagonal_iterate (α : ℝ) (n : ℕ) (p : UnitAddCircle × UnitAddCircle) :
    (diagonal α)^[n] p = (p.1 + ((n * α : ℝ) : UnitAddCircle), p.2 + ((n * α : ℝ) : UnitAddCircle)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, diagonal]
    push_cast
    rw [add_mul, one_mul, AddCircle.coe_add]
    simp only [add_assoc]

/-- Step 3: the averages along the orbit of `(x, y)` are averages of `g(t) = f(x+t, y+t)` at the
multiples of `α`, which are equidistributed. -/
lemma averages {α : ℝ} (hα : Irrational α) (f : UnitAddCircle × UnitAddCircle → ℝ) (hf : Continuous f)
    (p : UnitAddCircle × UnitAddCircle) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f ((diagonal α)^[i] p)) / N) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, f (p.1 + t, p.2 + t))) := by
  let g : UnitAddCircle → ℝ := fun t => f (p.1 + t, p.2 + t)
  have hg : Continuous g := by fun_prop
  -- the cited theorems count from `1`, so shift the function by one step
  let G : C(UnitAddCircle, ℂ) := ⟨fun t => (g (t - α) : ℂ), by fun_prop⟩
  have h := ((weyl _).1.1 (Arche.Lessons.Equidistribution.Shared.rotation hα) G).2
  have hint : (∫ t in I, pull G t) = ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) := by
    have e1 : (∫ t in I, pull G t) = ∫ t in (0 : ℝ)..1, ((g ((t : UnitAddCircle) - α) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
      rfl
    rw [e1, intervalIntegral.integral_ofReal]
    congr 1
    have a1 := UnitAddCircle.intervalIntegral_preimage 0 fun s => g (s - α)
    have a2 := UnitAddCircle.intervalIntegral_preimage 0 g
    rw [zero_add] at a1 a2
    rw [a1, a2]
    exact integral_sub_right_eq_self g _
  rw [hint] at h
  refine tendsto_ofReal_iff.1 (h.congr fun N => ?_)
  rw [avg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfr : ((Int.fract (((i : ℝ) + 1) * α) : ℝ) : UnitAddCircle) = (((i : ℝ) + 1) * α : ℝ) := by
    simp
  change ((g (((Int.fract (((i : ℝ) + 1) * α) : ℝ) : UnitAddCircle) - α) : ℝ) : ℂ) = _
  rw [hfr, diagonal_iterate, add_mul, one_mul, AddCircle.coe_add, add_sub_cancel_right]

/-- `x.ana.orbit-means.divide.solution`.
(a) Tripling preserves length and is ergodic. (b) The reflection preserves length and is not ergodic.
(c) For irrational `α` the translation of the torus by `(α, α)` preserves area and is not ergodic.
(d) For a continuous `f` the averages along the orbits in (c) tend, for every starting point `(x, y)`,
to the integral of `f(x+t, y+t)` over `0 ≤ t ≤ 1`. -/
theorem divide :
    (MeasurePreserving (fun x : UnitAddCircle => 3 • x) volume volume ∧
      ZeroOne (fun x : UnitAddCircle => 3 • x) volume) ∧
    (MeasurePreserving (fun x : UnitAddCircle => -x) volume volume ∧
      ¬ ZeroOne (fun x : UnitAddCircle => -x) volume) ∧
    ∀ α : ℝ, Irrational α →
      (MeasurePreserving (diagonal α) volume volume ∧ ¬ ZeroOne (diagonal α) volume) ∧
      ∀ f : UnitAddCircle × UnitAddCircle → ℝ, Continuous f → ∀ x y : UnitAddCircle,
        Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f ((diagonal α)^[i] (x, y))) / N) atTop
          (𝓝 (∫ t in (0 : ℝ)..1, f (x + t, y + t))) :=
  ⟨⟨preserves (by norm_num), ergodic (by norm_num)⟩,
    ⟨Measure.measurePreserving_neg _,
      not_zeroOne (Metric.isOpen_ball.measurableSet) reflection_arc⟩,
    fun α hα => ⟨⟨(measurePreserving_add_right _ _).prod (measurePreserving_add_right _ _),
      not_zeroOne measurableSet_strip (strip_half α)⟩, fun f hf x y => averages hα f hf (x, y)⟩⟩

end Arche.Lessons.Next.N14Ergodic.Divide
