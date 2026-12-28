import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Disc

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Island

open Set Filter Complex
open scoped Real Topology RealInnerProductSpace
open Arche.Lessons.VectorFields Rotation ZeroIndex

noncomputable section

abbrev D : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- On the shore the linear deformation towards the inward unit normal never vanishes. -/
lemma shoreline (v : ℂ → ℂ) (cv : ContinuousOn v D)
    (shore : ∀ z : ℂ, ‖z‖ = 1 → ⟪v z, z⟫ < 0) : circ v 0 1 = 1 := by
  let c (t : ℝ) := exp (t * I)
  have nc (t : ℝ) : ‖c t‖ = 1 := norm_exp_ofReal_mul_I t
  let H := fun p : ℝ × ℝ => (1 - p.1) • v (c p.2) - p.1 • c p.2
  have cc : Continuous (fun p : ℝ × ℝ => c p.2) := by unfold c; fun_prop
  have cv' : Continuous (fun p : ℝ × ℝ => v (c p.2)) :=
    cv.comp_continuous cc (fun p => by simp [D,nc])
  have ch : Continuous H := ((continuous_const.sub continuous_fst).smul cv').sub
    (continuous_fst.smul cc)
  have nz (p : ℝ × ℝ) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 (2*π)) : H p ≠ 0 := by
    have hs := shore _ (nc p.2)
    have h : ⟪H p, c p.2⟫ < 0 := by
      rw [H,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,nc]
      rcases hp.1.1.eq_or_lt with he|he
      · simpa [← he] using hs
      · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1.2) hs.le
        linarith
    intro e
    simpa [e] using h
  have ht := rot_homotopy (by positivity) ch.continuousOn nz (fun t _ => by
    simp only [H,c,exp_closed])
  have minus := rot_const_mul (a := 0) (b := 2*π) (c := c) (by positivity)
    (show (-1 : ℂ) ≠ 0 by norm_num) (by unfold c; fun_prop) (fun _ _ => exp_ne_zero _)
  have r : rot c 0 (2 * π) = 1 := by simpa [c] using rot_round zero_lt_one
  simp [H] at ht
  simp only [neg_one_mul] at minus
  simpa [circ,c] using ht.trans (minus.trans r)

private lemma notBoth {h : ℂ → ℝ} {z : ℂ} (hd : (fderiv ℝ (gradient h) z).det ≠ 0)
    (hm : IsLocalMin h z) (hp : IsLocalMax h z) : False := by
  have e : h =ᶠ[𝓝 z] Function.const ℂ (h z) := by
    filter_upwards [hm,hp] with y yl yu using le_antisymm yu yl
  have g : gradient h =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [e.gradient] with y h using h.trans (gradient_const y _)
  apply hd
  rw [g.fderiv_eq,det_eq]
  simp
