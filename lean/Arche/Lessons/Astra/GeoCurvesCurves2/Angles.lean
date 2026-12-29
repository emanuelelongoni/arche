import Arche.Lessons.Astra.GeoCurvesCurves2.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Angles
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves2.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side
open Arche.Lessons.PlaneFlows.Shared
variable {z w : ℂ} {t : ℝ}

variable {a b d : ℝ} {w : ℂ}

lemma arc (le : a ≤ b) : Arc γ v a b := by
  refine ⟨le, ?_, fun t _ => (velocity t).hasDerivWithinAt⟩
  unfold v; fun_prop

lemma split (ad : a ≤ d) (db : d ≤ b) (wo : ∀ t ∈ Icc a b, γ t ≠ w) :
    arcInt γ v a b w = arcInt γ v a d w + arcInt γ v d b w := by
  have i := ((arc (ad.trans db)).integrand
    (w := w) fun ⟨t,ht,e⟩ => wo t ht e)
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((i.mono (Icc_subset_Icc_right db)).intervalIntegrable_of_Icc ad)
    ((i.mono (Icc_subset_Icc_left ad)).intervalIntegrable_of_Icc db)).symm

lemma upper (ha : a = 0 ∨ a = π) (ht : t ∈ Ioo a (a + π/2)) :
    0 < (γ t).im := by
  have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*(t-a) by linarith [ht.1])
    (by linarith [ht.2])
  rw [Shared.im]
  rcases ha with rfl|rfl
  · rw [sub_zero, Real.sin_two_mul] at h; linarith
  · rw [Real.sin_two_mul,Real.sin_sub_pi,Real.cos_sub_pi] at h; linarith

lemma lower (ha : a = 0 ∨ a = π) (ht : t ∈ Ioo (a + π/2) (a+π)) :
    (γ t).im < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*(t-a)-π by linarith [ht.1])
    (by linarith [ht.2])
  rw [Real.sin_sub_pi] at h
  rw [Shared.im]
  rcases ha with rfl|rfl
  · rw [sub_zero, Real.sin_two_mul] at h; linarith
  · rw [Real.sin_two_mul,Real.sin_sub_pi,Real.cos_sub_pi] at h; linarith

/-- On each loop the open upper and lower arcs occupy opposite half-planes.
Use opposite cuts to read off the total change of angle. -/
lemma turn (ha : a = 0 ∨ a = π) (b' : b = a + π) (d' : d = a + π/2)
    (wo : ∀ t ∈ Icc a b, γ t ≠ w) (hw : w.im = 0)
    (x : (γ a - w).re ≠ 0) (y : (γ d - w).re ≠ 0) (e : γ b = γ a) :
    arcInt γ v a b w =
    (log (I * (γ a - w)) - log (-I * (γ a - w))) -
    (log (I * (γ d - w)) - log (-I * (γ d - w))) := by
  have ad : a ≤ d := by linarith [Real.pi_pos]
  have db : d ≤ b := by linarith [Real.pi_pos]
  have hi (t) (ht : t ∈ Icc a d) : -I * (γ t - w) ∈ slitPlane := by
    refine mem_slit_down fun h => ?_
    have h1 := lt_of_le_of_ne ht.1 (by rintro eq; exact x (eq.symm ▸ h))
    have h2 := lt_of_le_of_ne ht.2 (by rintro eq; exact y (eq ▸ h))
    rw [sub_im,hw,sub_zero]
    exact upper ha ⟨h1,h2.trans_eq d'⟩
  have lo (t) (ht : t ∈ Icc d b) : I * (γ t - w) ∈ slitPlane := by
    refine mem_slit_up fun h => ?_
    have h1 := lt_of_le_of_ne ht.1 (by rintro eq; exact y (eq.symm ▸ h))
    have h2 := lt_of_le_of_ne ht.2 (by rintro eq; rw [eq,e] at h; exact x h)
    rw [sub_im,hw,sub_zero]
    exact lower ha ⟨d'.symm.trans_lt h1,h2.trans_eq b'⟩
  rw [split ad db wo, (arc ad).primitive (neg_ne_zero.mpr I_ne_zero) hi,
    (arc db).primitive I_ne_zero lo, e]
  ring

lemma wFormula (off : w ∉ J) :
    W w = (2 * π * I)⁻¹ * (arcInt γ v 0 π w + arcInt γ v π (2*π) w) := by
  have h (t) (ht : t ∈ Icc 0 (2*π)) : γ t ≠ w := fun e => off ⟨t,ht,e⟩
  rw [← split Real.pi_pos.le (by linarith [Real.pi_pos]) h, W, wind, along, arcInt]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(velocity t).deriv, div_eq_mul_inv, mul_comm]
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Angles

