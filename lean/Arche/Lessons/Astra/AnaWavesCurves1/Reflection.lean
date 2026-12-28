import Arche.Lessons.Astra.AnaWavesCurves1.Shared

namespace Arche.Lessons.Astra.AnaWavesCurves1.Reflection
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaWavesCurves1.Shared
open Arche.Lessons.FourierPointwise.Shared

variable {f : ℝ → ℂ}

lemma continuous (h : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Continuous (F f) := by
  let v (x : ℝ) := f (projIcc 0 1 zero_le_one x)
  have hc : Continuous v :=
    h.comp_continuous (by fun_prop) (fun x => (projIcc 0 1 zero_le_one x).2)
  have low {x : ℝ} (p : x ≤ 0) : v x = 0 := by
    simp [v,projIcc_of_le_left zero_le_one p,h0]
  have yes {x : ℝ} (p : x ∈ Icc (0:ℝ) 1) : v x = f x := by
    simp [v,projIcc_of_mem zero_le_one p]
  have eq : EqOn (fun x => v x - v (-x)) (raw f) (Icc (-1:ℝ) 1) := by
    intro x hx
    change v x - v (-x) = raw f x
    rw [← base hx]
    rcases le_total 0 x with p|p
    · have e := (show x ∈ Icc (0:ℝ) 1 from ⟨p,hx.2⟩)
      rw [yes e,low (neg_nonpos.mpr p),sub_zero,pinned h0 h1 e]
    have e : -x ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hx.1]⟩
    rw [low p,yes e,zero_sub,← pinned h0 h1 e,odd,neg_neg]
  have U : Continuous (AddCircle.liftIco 2 (-1) (raw f)) := by
    apply AddCircle.liftIco_continuous
    · norm_num [raw]
    rw [show (-1:ℝ)+2 = 1 by norm_num]
    exact (hc.sub (hc.comp continuous_neg)).continuousOn.congr eq.symm
  exact U.comp (AddCircle.continuous_mk' 2)

lemma reflect {E : Type} [NormedAddCommGroup E] {u : ℝ → E}
    (h : IntervalIntegrable u volume 0 1) :
    IntervalIntegrable (fun x => u (-x)) volume (-1) 0 := by
  simpa only [zero_sub,neg_zero] using (h.comp_sub_left 0).symm

lemma full (h : shape f) : IntervalIntegrable (F f) volume (-1) 1 ∧
    IntervalIntegrable (fun x => ‖F f x‖^2) volume (-1) 1 := by
  have e : f =ᵐ[volume.restrict (uIoc 0 1)] F f := by
    rw [uIoc_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => (inside hx).symm
  have hi := h.int.congr_ae e
  have hs : IntervalIntegrable (fun x => ‖F f x‖^2) volume 0 1 :=
    h.sq.congr_ae (e.mono (fun x hx => by simp only [hx]))
  constructor
  · have l := (reflect hi).neg
    simp only [Pi.neg_def,odd,neg_neg] at l
    exact l.trans hi
  have l := reflect hs
  simp only [odd,norm_neg] at l
  exact l.trans hs

lemma half (h : shape f) :
    MemLp (g f) 2 (volume.restrict (Ioc (-(1/2):ℝ) (1/2))) := by
  obtain ⟨a,b⟩ := full h
  have i : IntervalIntegrable (g f) volume (-(1/2)) (1/2) := by
    unfold g
    simpa [neg_div] using a.comp_mul_left (c := 2)
  have j : IntervalIntegrable (fun x => ‖g f x‖^2) volume (-(1/2)) (1/2) := by
    simpa [g,neg_div] using b.comp_mul_left (c := 2)
  exact (memLp_two_iff_integrable_sq_norm i.1.aestronglyMeasurable).mpr j.1

lemma double {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
    (h : IntervalIntegrable u volume (-1) 1) :
    (∫ x in (-1:ℝ)..1, u x) = ∫ x in (0:ℝ)..1, u x + u (-x) := by
  have l : IntervalIntegrable u volume (-1) 0 := h.mono_set (by
    simp only [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0),uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl zero_le_one)
  have r : IntervalIntegrable u volume 0 1 := h.mono_set (by
    simp only [uIcc_of_le zero_le_one,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have v : IntervalIntegrable (fun x => u (-x)) volume 0 1 := by
    simpa only [zero_sub,neg_neg,neg_zero] using (l.comp_sub_left 0).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals l r,intervalIntegral.integral_add r v,
    intervalIntegral.integral_comp_neg,neg_zero,add_comm]

lemma scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ → E) :
    (∫ x in (-(1/2):ℝ)..(1/2), u (2*x)) = (1/2:ℝ) • ∫ x in (-1:ℝ)..1, u x := by
  rw [intervalIntegral.integral_comp_mul_left u (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

lemma energy (h : shape f) : (∫ y in (-(1/2):ℝ)..(1/2), ‖g f y‖^2) =
    ∫ x in (0:ℝ)..1, ‖f x‖^2 := by
  unfold g
  rw [scale (fun x => ‖F f x‖^2),double (full h).2]
  have eq : (∫ x in (0:ℝ)..1, ‖F f x‖^2 + ‖F f (-x)‖^2) =
      ∫ x in (0:ℝ)..1, 2 * ‖f x‖^2 := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt zero_lt_one]
    intro x hx
    simp only [odd,norm_neg,inside hx,two_mul]
  rw [eq,intervalIntegral.integral_const_mul,smul_eq_mul]
  ring
end
end Arche.Lessons.Astra.AnaWavesCurves1.Reflection

