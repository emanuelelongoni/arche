import Arche.Lessons.Astra.GeoCurvesCurves2.Angles
import Arche.Lessons.Astra.GeoCurvesCurves2.Regions

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Winding
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves2.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side
open Arche.Lessons.Astra.GeoCurvesCurves2.Angles Arche.Lessons.Astra.GeoCurvesCurves2.Regions Arche.Lessons.Astra.GeoCurvesCurves2.Lobes
open Arche.Lessons.PlaneFlows.Shared
variable {z w : ℂ} {t : ℝ}

lemma evaluation (off : w ∉ J) (hw : w.im = 0)
    (lt : -1 < w.re) (gt : w.re < 1) (nz : w.re ≠ 0) :
    W w = (2 * π * I)⁻¹ *
      (2 * (log (I * (γ 0 - w)) - log (-I * (γ 0 - w)))) := by
  have p := Real.pi_pos
  have h (t) (ht : t ∈ Icc 0 (2*π)) : γ t ≠ w := fun e => off ⟨t,ht,e⟩
  have e0 : γ π = γ 0 := by simp [γ]
  have e1 : γ (2*π) = γ π := by simp [γ]
  have x : (γ 0 - w).re ≠ 0 := by simpa using nz
  have y : 0 < (γ (π/2) - w).re := by simpa using gt
  have z : (γ (π + π/2) - w).re < 0 := by
    rw [sub_re, Shared.re, add_comm, Real.sin_add_pi, Real.sin_pi_div_two]; linarith
  have e := turn (a := 0) (b := π) (d := π/2) (.inl rfl) (by ring) (by ring)
    (fun s hs => h s ⟨hs.1,by linarith [hs.2]⟩) hw x y.ne' e0
  have f := turn (a := π) (b := 2*π) (d := π+π/2) (.inr rfl) (by ring) rfl
    (fun s hs => h s ⟨by linarith [hs.1],hs.2⟩) hw (by rwa [e0]) z.ne e1
  rw [wFormula off,e,f,log_right y,log_left z,e0]
  ring

lemma atR : W (1/2) = -1 := by
  have h : (γ 0 - 1/2).re < 0 := by norm_num
  rw [evaluation (rOff rpoint) (by norm_num) (by norm_num) (by norm_num) (by norm_num),log_left h]
  rw [show 2 * -((π:ℂ) * I) = -(2 * π * I) by ring, mul_neg,
    inv_mul_cancel₀ two_pi_I_ne_zero]

lemma atL : W (-1/2) = 1 := by
  have h : 0 < (γ 0 - -1/2).re := by norm_num
  rw [evaluation (lOff lpoint) (by norm_num) (by norm_num) (by norm_num) (by norm_num),log_right h]
  rw [← mul_assoc (2 : ℂ) (π : ℂ) I,inv_mul_cancel₀ two_pi_I_ne_zero]

lemma rightValue (hz : z ∈ R) : W z = -1 :=
  (fixed closed rightConnected (disjoint_left.mpr fun _ h => rOff h) hz rpoint).trans atR

lemma leftValue (hz : z ∈ L) : W z = 1 :=
  (fixed closed leftConnected (disjoint_left.mpr fun _ h => lOff h) hz lpoint).trans atL

lemma exteriorValue (h : 0 < F z) : W z = 0 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn closed.cont).isBounded.exists_norm_le
  let B := max M 1 + 1
  have pos : 0 < B := by unfold B; linarith [le_max_right M 1]
  have sub : J ⊆ ball (0:ℂ) B := by
    intro w hw
    rw [mem_ball,dist_zero_right]
    unfold B; linarith [hM w hw,le_max_left M 1]
  let S := connectedComponentIn Jᶜ z
  have m : z ∈ S := mem_connectedComponentIn (away h.ne')
  obtain ⟨w,hw,far⟩ := exists_outside (escape h) B
  have d : Disjoint S J := disjoint_left.mpr fun _ ht => connectedComponentIn_subset _ _ ht
  change wind γ 0 (2*π) z = _
  rw [fixed closed isPreconnected_connectedComponentIn d m hw]
  exact outside closed isOpen_ball ((convex_ball _ _).starConvex (mem_ball_self pos)) sub
    (by simpa using far.le)
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Winding

