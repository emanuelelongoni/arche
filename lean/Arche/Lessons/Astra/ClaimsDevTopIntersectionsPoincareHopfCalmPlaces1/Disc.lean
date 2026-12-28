import Arche.Lessons.VectorFields.RotationSum
import Arche.Lessons.VectorFields.ZeroIndex

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Disc

open Set Complex Filter
open scoped Real Topology
open Arche.Lessons.VectorFields Rotation RotationSum ZeroIndex

noncomputable section

/-- Retract the plane radially, leaving every point of the closed disc fixed. -/
def project (a : ℂ) (R : ℝ) (z : ℂ) : ℂ := a + (R / max R ‖z-a‖ : ℝ) • (z-a)

variable {v : ℂ → ℂ} {a : ℂ} {R : ℝ}

private lemma projected (hR : 0 < R) (z : ℂ) :
    project a R z ∈ Metric.closedBall a R ∧
    (z ∈ Metric.closedBall a R → project a R z = z) ∧
    (project a R z ∈ Metric.ball a R → z ∈ Metric.closedBall a R) := by
  by_cases h : ‖z-a‖ ≤ R
  · have fix : project a R z = z := by simp [project,max_eq_left h,hR.ne']
    have mem : z ∈ Metric.closedBall a R := by rwa [Metric.mem_closedBall,dist_eq_norm]
    exact ⟨by rwa [fix],fun _ => fix,fun _ => mem⟩
  have p := hR.trans (lt_of_not_ge h)
  have e : dist (project a R z) a = R := by
    rw [project, dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      max_eq_right (lt_of_not_ge h).le, abs_of_pos (div_pos hR p), div_mul_cancel₀ _ p.ne']
  refine ⟨e.le, fun hz => ?_, fun hz => ?_⟩
  · exact (h (by rwa [← dist_eq_norm])).elim
  · exact ((Metric.mem_ball.mp hz).ne e).elim

private lemma interior {z : ℂ} (hz : z ∈ Metric.ball a R) :
    z ∈ Core (a.re-R) (a.re+R) (a.im-R) (a.im+R) := by
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have x := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)
  have y := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
  rw [sub_re] at x
  rw [sub_im] at y
  exact ⟨⟨by linarith, by linarith⟩,by linarith,by linarith⟩

private lemma border (hR : 0 < R) (cv : ContinuousOn v (Metric.closedBall a R))
    (nz : ∀ z, dist z a = R → v z ≠ 0) :
    rot (fun t => v (project a R (frame (a.re-R) (a.re+R) (a.im-R) (a.im+R) t))) 0 4 =
      circ v a R := by
  let F := frame (a.re-R) (a.re+R) (a.im-R) (a.im+R)
  have far (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : R ≤ ‖F t - a‖ := by
    apply le_of_not_gt
    intro h
    have e : F t ∈ Metric.ball a R := by rwa [Metric.mem_ball,dist_eq_norm]
    exact (frame_mem (a := a.re-R) (b := a.re+R) (c := a.im-R) (d := a.im+R)
      (by linarith) (by linarith) ht).2 (interior e)
  have nonzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : F t - a ≠ 0 :=
    norm_pos_iff.mp (hR.trans_le (far t ht))
  have cf : Continuous (fun t => F t - a) := (continuous_frame _ _ _ _).sub continuous_const
  obtain ⟨φ,cφ,hφ⟩ := pathAngle cf.continuousOn nonzero
  have turn := frame_turns (interior (Metric.mem_ball_self (x := a) hR))
  rw [rot_eq (by norm_num) nonzero ⟨cφ,hφ⟩,div_eq_one_iff_eq (by positivity)] at turn
  have along := rot_circle (w := v) (z := a) (s := R) (φ := φ) (a := 0) (b := 4) (n := 1)
    (cv.comp_continuous (by fun_prop) fun t => (circle_dist hR t).le)
    (fun t => nz _ (circle_dist hR t)) (by norm_num) cφ (by rw [turn]; simp)
  rw [Int.cast_one,one_mul] at along
  refine Eq.trans (rot_congr ?_) along
  intro t ht
  apply congrArg v
  change project a R (F t) = _
  rw [project,max_eq_right (far t ht),real_smul,ofReal_div]
  have p := ofReal_ne_zero.mpr (hR.trans_le (far t ht)).ne'
  congr 1
  dsimp only at hφ
  conv_lhs => rhs; rw [hφ t ht]
  rw [← mul_assoc,div_mul_cancel₀ _ p]

theorem certificate (hR : 0 < R) (cv : ContinuousOn v (Metric.closedBall a R))
    (Z : Finset ℂ) (zeros : ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall a R ∧ v z = 0)
    (inner : ∀ z ∈ Z, z ∈ Metric.ball a R) (N : ℂ → ℝ)
    (small : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, circ v z r = N z) :
    circ v a R = ∑ z ∈ Z, N z := by
  let g := v ∘ project a R
  have fix (x : ℂ) (hx : x ∈ Metric.closedBall a R) : g x = v x :=
    congrArg v ((projected hR x).2.1 hx)
  have nz (z : ℂ) (e : dist z a = R) (h : v z = 0) : False :=
    (inner z ((zeros z).mpr ⟨e.le,h⟩) : dist z a < R).ne e
  have cp : Continuous (project a R) := by
    unfold project
    have ne (z : ℂ) : max R ‖z-a‖ ≠ 0 := (hR.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := exact ne _)
  have cg : Continuous g := cv.comp_continuous cp (fun z => (projected hR z).1)
  rw [← border hR cv nz]
  apply sum_index (g := g) N Z.card (by linarith) (by linarith) cg.continuousOn Z le_rfl
  · intro z
    constructor
    · intro hz
      exact ⟨inner_box (interior (inner z hz)),(fix z ((zeros z).mp hz).1).trans ((zeros z).mp hz).2⟩
    · rintro ⟨_,hg⟩
      have h := projected (a := a) hR z
      have m := h.2.2 (inner _ ((zeros _).mpr ⟨h.1,hg⟩))
      exact (zeros z).mpr ⟨m,(fix z m).symm.trans hg⟩
  · exact fun z hz => interior (inner z hz)
  · intro z hz
    obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z (inner z hz)
    filter_upwards [Ioo_mem_nhdsGT hε,small z hz] with r hr h
    refine Eq.trans ?_ h
    exact rot_congr fun t _ => fix _ (Metric.ball_subset_closedBall (sub
      (Metric.mem_ball.mpr ((circle_dist hr.1 t).trans_lt hr.2))))

/-- The small-circle integers exist for every finite zero set. -/
theorem indices (hR : 0 < R) (cv : ContinuousOn v (Metric.closedBall a R))
    (Z : Finset ℂ) (zeros : ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall a R ∧ v z = 0)
    (inner : ∀ z ∈ Z, z ∈ Metric.ball a R) :
    ∃ N : ℂ → ℤ, (∀ z ∈ Z, IsIndex v z (N z)) ∧ circ v a R = ∑ z ∈ Z, (N z : ℝ) := by
  classical
  have localIndex (z : ℂ) : ∃ k : ℤ, z ∈ Z → IsIndex v z k := by
    by_cases hz : z ∈ Z
    · have hU := Metric.isOpen_ball (x := a) (ε := R) |>.sdiff (Z.erase z).finite_toSet.isClosed
      obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp hU z ⟨inner z hz,by simp⟩
      obtain ⟨k,hk⟩ := circ_int (v := v) (a := z) hε
        (fun x _ hx => cv.continuousAt (Metric.closedBall_mem_nhds_of_mem (sub hx).1))
        (fun x ne hx h => (sub hx).2 (Finset.mem_erase.mpr
          ⟨ne,(zeros x).mpr ⟨Metric.ball_subset_closedBall (sub hx).1,h⟩⟩))
      refine ⟨k,fun _ => ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      exact hk r hr.1 hr.2
    exact ⟨0,fun h => (hz h).elim⟩
  choose N hN using localIndex
  exact ⟨N,hN,certificate hR cv Z zeros inner (fun z => N z) hN⟩

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Disc
