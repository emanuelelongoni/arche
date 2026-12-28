import Arche.Lessons.Astra.AnaFourierCurves1.Cube
import Arche.Lessons.Astra.AnaFourierCurves1.Indicators

namespace Arche.Lessons.Astra.AnaFourierCurves1.OnCube
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries
open Arche.Lessons.Astra.AnaFourierCurves1.Cube Projection
variable {d : ℕ}

/-- The upper faces are discarded before extending a function periodically.
The identity holds even if opposite faces carry different values. -/
lemma diff (f : X d → ℂ) (P : CSpace d) :
    (∫ y : T d, ‖(f ∘ rep) y - P y‖^2) = ∫ x in Q d, ‖f x - P (project x)‖^2 := by
  rw [int_Q]
  apply integral_congr_ae
  filter_upwards [left] with x hx
  change rep (project x) = x at hx
  simp only [Function.comp_apply,hx]

lemma difference {v : H d} {f : X d → ℂ} (e : v =ᵐ[volume] (f ∘ rep))
    (p : CSpace d) :
    ‖v - embed p‖^2 = ∫ x in Q d, ‖f x - p (project x)‖^2 := by
  rw [← diff]
  exact energy ((Lp.coeFn_sub _ _).trans (e.sub (coe_embed _)))

lemma energy_Q {v : H d} {f : X d → ℂ} (e : v =ᵐ[volume] (f ∘ rep)) :
    ‖v‖^2 = ∫ x in Q d, ‖f x‖^2 := by
  simpa using difference e 0

lemma pairing_Q {v w : H d} {f g : X d → ℂ} (e : v =ᵐ[volume] (f ∘ rep))
    (e' : w =ᵐ[volume] (g ∘ rep)) :
    inner ℂ w v = ∫ x in Q d, f x * conj (g x) := by
  rw [pairing e e',int_Q]
  apply integral_congr_ae
  filter_upwards [left] with x hx
  change rep (project x) = x at hx
  simp only [Function.comp_apply,hx]

/-- Every square-integrable function on the cube is integrable. -/
lemma integrable_Q {f : X d → ℂ} (h : MemLp f 2 (volume.restrict (Q d))) :
    IntegrableOn f (Q d) := by
  have t : IsFiniteMeasure (volume.restrict (Q d)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have b := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine ((integrable_const (1:ℝ)).add b).mono' h.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    change ‖f x‖ ≤ 1 + ‖f x‖^2
    nlinarith [sq_nonneg (‖f x‖-1)]

theorem square_mean {f g : X d → ℂ} (pf : periodic f) (pg : periodic g)
    (hf : MemLp f 2 (volume.restrict (Q d))) (hg : MemLp g 2 (volume.restrict (Q d))) :
    Tendsto (fun N => ∫ x in Q d, ‖f x - S f N x‖^2) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ x in Q d, ‖f x - sigma f N x‖^2) atTop (𝓝 0) ∧
    HasSum (fun n => ‖coeff f n‖^2) (∫ x in Q d, ‖f x‖^2) ∧
    HasSum (fun n => coeff f n * conj (coeff g n)) (∫ x in Q d, f x * conj (g x)) ∧
    Summable (fun n => ‖coeff f n * conj (coeff g n)‖) := by
  have u := hf.comp_measurePreserving rep_preserves
  have z := hg.comp_measurePreserving rep_preserves
  let v : H d := u.toLp _
  let w : H d := z.toLp _
  have e : v =ᵐ[volume] (f ∘ rep) := u.coeFn_toLp
  have k : w =ᵐ[volume] (g ∘ rep) := z.coeFn_toLp
  have i : coeff f = a v := (coeff_eq pf).trans (coord e).symm
  have j : coeff g = a w := (coeff_eq pg).trans (coord k).symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · have t := ((tendsto_const_nhds (x := v)).sub (Mean.partialSums v)).norm.pow 2
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at t
    refine t.congr fun N => ?_
    simp only [partial_eq,i,difference e]
  · have t := Indicators.error u
    refine t.congr fun N => ?_
    simp only [avg_eq,coeff_eq pf,diff]
  · rw [i,← energy_Q e]
    exact Mean.parseval v
  · rw [i,j,← pairing_Q e k]
    exact Mean.polarized v w
  rw [i,j]
  exact Mean.abs_products v w

/-- Step 4. A Fejér mean of the periodized indicator works, with real
values everywhere on ℝ^d. Null-measurability includes Lebesgue sets. -/
theorem indicator {A : Set (X d)} (hA : A ⊆ Q d) (m : NullMeasurableSet A volume)
    {ε : ℝ} (p : 0 < ε) :
    ∃ (s : Finset (Z d)) (b : Z d → ℂ),
      (∀ x, (∑ n ∈ s, b n * wave n x).im = 0) ∧
      (∫ x in Q d, ‖A.indicator (fun _ => (1:ℂ)) x - ∑ n ∈ s, b n * wave n x‖^2) < ε := by
  let f := A.indicator (fun _ => (1:ℂ))
  have small : volume A < ∞ := (measure_mono hA).trans_lt isCompact_Icc.measure_lt_top
  have h : MemLp f 2 (volume.restrict (Q d)) :=
    (memLp_indicator_const 2 m (1:ℂ) (.inr small.ne)).mono_measure Measure.restrict_le_self
  let g := f ∘ rep
  have hg : MemLp g 2 volume := h.comp_measurePreserving rep_preserves
  have real (y : T d) : conj (g y) = g y := by
    by_cases h : rep y ∈ A <;> simp [g,f,h]
  obtain ⟨N,hN⟩ := ((Indicators.error hg).eventually (gt_mem_nhds p)).exists
  refine ⟨box d N,fun n => wt N n * mFourierCoeff g n,?_,?_⟩
  · intro x
    simpa only [avg,poly_apply,wave_eq] using Indicators.real_avg real N (project x)
  rw [diff f] at hN
  simpa only [avg,poly_apply,wave_eq] using hN
/-- The two assertions of Step 2 in the original coordinates and measure. -/
theorem finite {f : X d → ℂ} (pf : periodic f) (hf : MemLp f 2 (volume.restrict (Q d)))
    (s : Finset (Z d)) (b : Z d → ℂ) :
    (∫ x in Q d, ‖f x - ∑ n ∈ s, coeff f n * wave n x‖^2) =
      (∫ x in Q d, ‖f x‖^2) - ∑ n ∈ s, ‖coeff f n‖^2 ∧
    (∫ x in Q d, ‖f x - ∑ n ∈ s, coeff f n * wave n x‖^2) ≤
      ∫ x in Q d, ‖f x - ∑ n ∈ s, b n * wave n x‖^2 := by
  have u := hf.comp_measurePreserving rep_preserves
  let v : H d := u.toLp _
  have e : v =ᵐ[volume] (f ∘ rep) := u.coeFn_toLp
  have eq : coeff f = a v := (coeff_eq pf).trans (coord e).symm
  have t := remainder v s
  have l := pow_le_pow_left₀ (norm_nonneg _) (best v s b) 2
  rw [difference e,energy_Q e] at t
  rw [difference e,difference e] at l
  simpa only [eq,wave_eq,poly_apply] using And.intro t l

end
end Arche.Lessons.Astra.AnaFourierCurves1.OnCube

