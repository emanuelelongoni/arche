import Arche.Lessons.FourierSeries.Isoperimetric

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Formulas
open MeasureTheory Real ComplexConjugate
open Arche.Lessons.FourierSeries.Smooth
open Arche.Lessons.FourierSeries.Wirtinger
open Arche.Lessons.FourierSeries.Isoperimetric

noncomputable section

def coeff (z : ℝ → ℂ) (n : ℤ) := ∫ x in (0:ℝ)..1, e (-n) (x : T) * z x
def signed (z : ℝ → ℂ) := (1/2 : ℝ) * ∫ x in (0:ℝ)..1, (conj (z x) * deriv z x).im

lemma lift (z : ℝ → ℂ) (hp : Function.Periodic z 1) (hc : Continuous z) :
    ∃ f : F, ∀ x : ℝ, f (x : T) = z x := by
  have hh : Continuous (AddCircle.liftIco 1 0 z) :=
    AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm) hc.continuousOn
  rw [AddCircle.liftIco_eq_periodicLift hp 0] at hh
  exact ⟨⟨hp.lift,hh⟩,hp.lift_coe⟩

theorem certificate {z : ℝ → ℂ} {L : ℝ} (hp : Function.Periodic z 1)
    (hd : Differentiable ℝ z) (hc : Continuous (deriv z)) (hs : ∀ t, ‖deriv z t‖ = L) :
    let c := coeff z
    let A := signed z
    Summable (fun n : ℤ => (n:ℝ)^2 * ‖c n‖^2) ∧
    Summable (fun n : ℤ => (n:ℝ) * ‖c n‖^2) ∧
    Summable (fun n : ℤ => ((n:ℝ)^2 - n) * ‖c n‖^2) ∧
    L^2 = 4*π^2 * ∑' n : ℤ, (n:ℝ)^2 * ‖c n‖^2 ∧
    A = π * ∑' n : ℤ, (n:ℝ) * ‖c n‖^2 ∧
    L^2 - 4*π*A = 4*π^2 * ∑' n : ℤ, ((n:ℝ)^2 - n) * ‖c n‖^2 := by
  intro c A
  have hp' : Function.Periodic (deriv z) 1 := by
    intro x
    have d := deriv_comp_add_const z 1 x
    rw [show (fun y => z (y+1)) = z from funext hp] at d
    exact d.symm
  obtain ⟨f,hf⟩ := lift z hp hd.continuous
  obtain ⟨g,hg⟩ := lift (deriv z) hp' hc
  have h : D f g := by
    intro x
    rw [show (fun y : ℝ => f (y : T)) = z from funext hf,hg]
    exact (hd x).hasDerivAt
  have he : a f = c := by
    funext n
    simp only [a,c,coeff,AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,
      one_div, inv_one, one_smul,zero_add,smul_eq_mul,hf,e]
  have hl : energy g = L^2 := by
    rw [energy,μ,AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage 1 0]
    simp [hg,hs]
  have ha : area f g = A := by
    rw [area,μ,AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage 1 0]
    simp [hg,hf,A,signed,mul_comm]
  have h1 := weighted h
  have h2 := areaSeries h
  rw [he,hl] at h1
  rw [he,ha] at h2
  have len : HasSum (fun n : ℤ => (n:ℝ)^2 * ‖c n‖^2) (L^2 / (4*π^2)) := by
    convert h1.div_const (4*π^2) using 1
    funext n
    field_simp
  have ar : HasSum (fun n : ℤ => (n:ℝ) * ‖c n‖^2) (A / π) := by
    convert h2.div_const π using 1
    funext n
    field_simp
  have diff : HasSum (fun n : ℤ => ((n:ℝ)^2 - n)*‖c n‖^2) (L^2/(4*π^2) - A/π) := by
    convert len.sub ar using 1
    funext n
    ring
  refine ⟨len.summable,ar.summable,diff.summable,?_,?_,?_⟩
  · rw [len.tsum_eq]; field_simp
  · rw [ar.tsum_eq]; field_simp
  · rw [diff.tsum_eq]; field_simp

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Formulas
