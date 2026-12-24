import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.CltReplacement

/-! Two reductions that several proofs of the central limit theorem share: the change to mean `0`
and variance `1`, and the symmetry between the summands. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.Standardise

open Arche.Lessons.LimitTheorems
open Arche.Lessons.LimitTheorems.CltReplacement (S avg normalContinuous)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Independent variables with one law: a mean that involves one summand and the sum does not
depend on the summand. -/
lemma symmetry {X : ℕ → Ω → ℝ} (ind : iIndepFun X P)
    (same : ∀ i, IdentDistrib (X i) (X 0) P P) {F : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (∫ ω, F (X i ω) (∑ l ∈ Finset.range n, X l ω) ∂P) =
      ∫ ω, F (X j ω) (∑ l ∈ Finset.range n, X l ω) ∂P := by
  let e := Equiv.swap i j
  have joint := IdentDistrib.pi (E := fun _ : ℕ => ℝ)
    (fun l => (same (e l)).trans (same l).symm) (ind.precomp e.injective) ind
  have mu : Measurable fun f : ℕ → ℝ => F (f j) (∑ l ∈ Finset.range n, f l) :=
    hF.comp (show Measurable fun f : ℕ → ℝ => (f j, ∑ l ∈ Finset.range n, f l) by fun_prop)
  have h := (joint.comp mu).integral_eq
  have perm (ω : Ω) : ∑ l ∈ Finset.range n, X (e l) ω = ∑ l ∈ Finset.range n, X l ω := by
    refine Finset.sum_equiv e (fun l => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_range, e, Equiv.swap_apply_def]
    split_ifs <;> omega
  simpa [Function.comp_def, perm, e] using h

/-- It is enough to treat mean `0` and variance `1`, with smooth tests. -/
theorem reduce {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2)
    (main : ∀ Y : ℕ → Ω → ℝ, (∀ i, Measurable (Y i)) → iIndepFun Y P →
      (∀ i, IdentDistrib (Y i) (Y 0) P P) → Integrable (Y 0) P → (∫ ω, Y 0 ω ∂P) = 0 →
      Integrable (fun ω => Y 0 ω^2) P → (∫ ω, Y 0 ω^2 ∂P) = 1 →
      ∀ g : ℝ → ℝ, Weak.Smooth g →
        Tendsto (fun n => ∫ ω, g (avg Y n ω) ∂P) atTop (𝓝 (∫ x, g x ∂gaussianReal 0 1))) :
    Weak.CdfConv (fun n => P.map (S X m s n)) (gaussianReal 0 1) ∧
    ∀ a b : ℝ, a < b → Tendsto (fun n => P.real {ω | a < S X m s n ω ∧ S X m s n ω ≤ b})
      atTop (𝓝 (∫ x in Ioc a b, gaussianPDFReal 0 1 x)) := by
  let Y (i : ℕ) (ω : Ω) := (X i ω - m)/s
  have my (i : ℕ) : Measurable (Y i) := by unfold Y; fun_prop
  have iv : Integrable (fun ω => (X 0 ω - m)^2) P := by
    by_contra hn
    rw [integral_undef hn] at variance
    exact (sq_pos_of_pos hs).ne variance
  have iy : Integrable (fun ω => X 0 ω - m) P := memLp_one_iff_integrable.mp
    (((memLp_two_iff_integrable_sq (by fun_prop)).mpr iv).mono_exponent (by simp))
  have ix : Integrable (X 0) P := (iy.add (integrable_const m)).congr
    (Eventually.of_forall fun ω => by simp)
  have iv' : Integrable (fun ω => Y 0 ω^2) P := by
    simp only [Y, div_pow]; exact iv.div_const _
  have zero : (∫ ω, Y 0 ω ∂P) = 0 := by
    unfold Y
    rw [integral_div, integral_sub ix (integrable_const _), mean]; simp
  have one : (∫ ω, Y 0 ω^2 ∂P) = 1 := by
    simp only [Y, div_pow]
    rw [integral_div, variance, div_self (by positivity)]
  have eq : avg Y = S X m s := by
    funext n ω
    unfold avg Y S
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp [div_eq_mul_inv]; ring
  have ms (n) : Measurable (S X m s n) := by unfold S; fun_prop
  have pr : ∀ n, IsProbabilityMeasure (P.map (S X m s n)) :=
    fun n => ⟨by rw [Measure.map_apply (ms n) MeasurableSet.univ]; simp⟩
  have tests : Weak.Tests (fun n => P.map (S X m s n)) (gaussianReal 0 1) Weak.Smooth := by
    intro g hg _
    refine (main Y my (ind.comp (fun _ x => (x-m)/s) (by fun_prop))
      (fun i => (same i).comp (u := fun x => (x-m)/s) (by fun_prop))
      (iy.div_const s) zero iv' one g hg).congr fun n => ?_
    rw [eq, integral_map (ms n).aemeasurable hg.1.continuous.aestronglyMeasurable]
  have limit := (Weak.weak (fun n => P.map (S X m s n)) (gaussianReal 0 1)).2.2 tests
  refine ⟨limit, fun a b hab => ?_⟩
  have l := (limit b (normalContinuous b)).sub (limit a (normalContinuous a))
  rw [← Weak.mass _ hab.le, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))] at l
  refine l.congr fun n => ?_
  rw [← Weak.mass _ hab.le, Measure.real, Measure.map_apply (ms n) measurableSet_Ioc]
  rfl

end Arche.Lessons.CentralLimit.Standardise
