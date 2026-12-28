import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Disc
import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Test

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
      unfold H
      rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,nc]
      rcases hp.1.1.eq_or_lt with he|he
      · simpa [← he] using hs
      · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1.2) hs.le
        linarith
    intro e
    simp [e] at h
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

def critical (h : ℂ → ℝ) : Set ℂ := {z ∈ D | gradient h z = 0}
def peaks (h : ℂ → ℝ) : Set ℂ := {z ∈ critical h | IsLocalMax h z}
def pits (h : ℂ → ℝ) : Set ℂ := {z ∈ critical h | IsLocalMin h z}
def passes (h : ℂ → ℝ) : Set ℂ := {z ∈ critical h | ¬ IsLocalExtr h z}

private lemma count {h : ℂ → ℝ} (Z : Finset ℂ) (mem : ∀ z, z ∈ Z ↔ z ∈ critical h)
    (det : ∀ z ∈ Z, (fderiv ℝ (gradient h) z).det ≠ 0)
    (extr : ∀ z ∈ Z, IsLocalExtr h z ↔ 0 < (fderiv ℝ (gradient h) z).det)
    (sum : (1:ℝ) = ∑ z ∈ Z, (sgn (fderiv ℝ (gradient h) z) : ℝ)) :
    ((peaks h).ncard : ℤ) + (pits h).ncard - (passes h).ncard = 1 := by
  classical
  have p : peaks h = ↑(Z.filter (IsLocalMax h)) := by ext; simp [mem,peaks]
  have q : pits h = ↑(Z.filter (IsLocalMin h)) := by ext; simp [mem,pits]
  have r : passes h = ↑(Z.filter (fun z => ¬ IsLocalExtr h z)) := by ext; simp [mem,passes]
  rw [p,q,r,Set.ncard_coe_finset,Set.ncard_coe_finset,Set.ncard_coe_finset,
    ← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  have s : (1:ℤ) = ∑ z ∈ Z, sgn (fderiv ℝ (gradient h) z) := by exact_mod_cast sum
  refine Eq.trans (Finset.sum_congr rfl ?_) s.symm
  intro z hz
  have d := det z hz
  have e := extr z hz
  by_cases a : IsLocalMin h z
  · have b : ¬ IsLocalMax h z := notBoth d a
    have u : IsLocalExtr h z := Or.inl a
    simp [sgn,a,b,u,sign_pos (e.mp u)]
  by_cases b : IsLocalMax h z
  · have u : IsLocalExtr h z := Or.inr b
    simp [sgn,a,b,u,sign_pos (e.mp u)]
  have u : ¬ IsLocalExtr h z := fun f => Or.elim f a b
  have l := lt_of_le_of_ne (le_of_not_gt (mt e.mpr u)) d
  simp [sgn,a,b,u,sign_neg l]

theorem certificate (h : ℂ → ℝ) (smooth : ∀ z ∈ D, ContDiffAt ℝ 2 h z)
    (shore : ∀ z : ℂ, ‖z‖ = 1 → ⟪gradient h z, z⟫ < 0)
    (det : ∀ z ∈ D, gradient h z = 0 → (fderiv ℝ (gradient h) z).det ≠ 0) :
    (critical h).Finite ∧ ((peaks h).ncard : ℤ) + (pits h).ncard - (passes h).ncard = 1 := by
  classical
  have cv : ContinuousOn (gradient h) D :=
    fun z hz => (Test.smooth (smooth z hz)).continuousAt.continuousWithinAt
  have hd (z : ℂ) (hz : z ∈ D) :
      HasFDerivAt (gradient h) (fderiv ℝ (gradient h) z) z :=
    ((Test.smooth (smooth z hz)).differentiableAt (by simp)).hasFDerivAt
  have fin : (critical h).Finite := finite_zeros (isCompact_closedBall _ _) cv
    (fun z hz e => isolated (hd z hz) (det z hz e))
  let Z := fin.toFinset
  have mem (z : ℂ) : z ∈ Z ↔ z ∈ critical h := fin.mem_toFinset
  have interior (z : ℂ) (hz : z ∈ Z) : z ∈ Metric.ball (0:ℂ) 1 := by
    obtain ⟨le,e⟩ := (mem z).mp hz
    refine lt_of_le_of_ne (Metric.mem_closedBall.mp le) ?_
    intro eq
    rw [dist_zero_right] at eq
    have := shore z eq
    simp [e] at this
  have nondeg (z : ℂ) (hz : z ∈ Z) := det z ((mem z).mp hz).1 ((mem z).mp hz).2
  refine ⟨fin,count Z mem nondeg (fun z hz =>
    Test.test (smooth z ((mem z).mp hz).1) ((mem z).mp hz).2 (nondeg z hz)) ?_⟩
  rw [← shoreline _ cv shore]
  apply Disc.certificate zero_lt_one cv Z mem interior
  intro z hz
  have cf : ∀ᶠ x in 𝓝[≠] z, ContinuousAt (gradient h) x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (interior z hz))]
      with x hx using cv.continuousAt (Metric.closedBall_mem_nhds_of_mem hx)
  filter_upwards [circ_deriv (hd z ((mem z).mp hz).1) (nondeg z hz) cf] with r hr
  simpa only [((mem z).mp hz).2,sub_zero] using hr.2

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Island
