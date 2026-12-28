import Arche.Lessons.VectorFields.RotationSum

open Set Complex Filter Metric
open scoped Real Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Disc
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum

def proj (z : ℂ) (r : ℝ) (x : ℂ) : ℂ :=
  z + ((r / max r ‖x-z‖ : ℝ) : ℂ) * (x-z)

variable {z : ℂ} {r : ℝ}

lemma proj_id (hr : 0 < r) {x : ℂ} (hx : x ∈ closedBall z r) : proj z r x = x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  simp [proj, max_eq_left hx, hr.ne']

lemma proj_rim (hr : 0 < r) {x : ℂ} (hx : r ≤ ‖x-z‖) : dist (proj z r x) z = r := by
  have h := hr.trans_le hx
  rw [proj, max_eq_right hx, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg (div_nonneg hr.le h.le), div_mul_cancel₀ _ h.ne']

lemma inside {x : ℂ} (hx : x ∈ ball z r) :
    x ∈ Core (z.re-r) (z.re+r) (z.im-r) (z.im+r) := by
  rw [mem_ball, dist_eq_norm] at hx
  have a := abs_lt.mp ((abs_re_le_norm (x-z)).trans_lt hx)
  have b := abs_lt.mp ((abs_im_le_norm (x-z)).trans_lt hx)
  rw [sub_re] at a
  rw [sub_im] at b
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma disc_sum (hr : 0 < r) (g : ℂ → ℂ) (cg : ContinuousOn g (closedBall z r))
    (Z : Finset ℂ) (zeros : ∀ x, x ∈ Z ↔ x ∈ closedBall z r ∧ g x = 0)
    (inner : ∀ x ∈ Z, x ∈ ball z r) (N : ℂ → ℝ)
    (small : ∀ x ∈ Z, ∀ᶠ s in 𝓝[>] 0, circ g x s = N x) :
    circ g z r = ∑ x ∈ Z, N x := by
  let a := z.re-r
  let b := z.re+r
  let c := z.im-r
  let d := z.im+r
  have hab : a < b := by unfold a b; linarith
  have hcd : c < d := by unfold c d; linarith
  have core : z ∈ Core a b c d := inside (mem_ball_self hr)
  have nz (x : ℂ) (hx : dist x z = r) : g x ≠ 0 := by
    intro e
    exact (mem_ball.mp (inner x ((zeros x).mpr ⟨mem_closedBall.mpr hx.le,e⟩))).ne hx
  let G := g ∘ proj z r
  have cp : Continuous (proj z r) := by
    have hn (x : ℂ) : max r ‖x-z‖ ≠ 0 := (hr.trans_le (le_max_left ..)).ne'
    unfold proj
    fun_prop (disch := exact hn)
  have cG : Continuous G := by
    refine cg.comp_continuous cp fun x => ?_
    by_cases h : x ∈ closedBall z r
    · rwa [proj_id hr h]
    rw [mem_closedBall, dist_eq_norm] at h
    exact mem_closedBall.mpr (proj_rim hr (not_le.mp h).le).le
  have eq (x : ℂ) (h : x ∈ closedBall z r) : G x = g x := by simp [G, proj_id hr h]
  have zg (x : ℂ) : x ∈ Z ↔ x ∈ Box a b c d ∧ G x = 0 := by
    constructor
    · intro h
      exact ⟨inner_box (inside (inner x h)), (eq x ((zeros x).mp h).1).trans ((zeros x).mp h).2⟩
    · rintro ⟨_, h⟩
      by_cases hx : x ∈ closedBall z r
      · exact (zeros x).mpr ⟨hx, (eq x hx).symm.trans h⟩
      rw [mem_closedBall, dist_eq_norm] at hx
      exact (nz _ (proj_rim hr (not_le.mp hx).le) h).elim
  have sg (x : ℂ) (hx : x ∈ Z) : ∀ᶠ s in 𝓝[>] 0, circ G x s = N x := by
    have h := mem_ball.mp (inner x hx)
    filter_upwards [small x hx, Ioo_mem_nhdsGT (sub_pos.mpr h)] with s hs hsr
    rw [← hs]
    apply rot_congr
    intro t _
    apply eq
    apply mem_closedBall.mpr
    apply (dist_triangle _ x _).trans
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hsr.1]
    linarith [hsr.2]
  have total := sum_index N Z.card hab hcd cG.continuousOn Z le_rfl zg
    (fun x hx => inside (inner x hx)) sg
  let f (t : ℝ) := frame a b c d t - z
  have cf : Continuous f := by unfold f; fun_prop
  have far (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : r ≤ ‖f t‖ := by
    by_contra! e
    exact (frame_mem hab.le hcd.le ht).2
      (inside (mem_ball.mpr (by rwa [dist_eq_norm])))
  have nf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : f t ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (far t ht))
  obtain ⟨φ, cφ, hφ⟩ := pathAngle cf.continuousOn nf
  have turn := frame_turns core
  rw [rot_eq (by norm_num) nf ⟨cφ, hφ⟩, div_eq_one_iff_eq (by positivity)] at turn
  have rim (t : ℝ) : dist (z + r * exp (t * I)) z = r := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have C := rot_circle (w := g) (z := z) (s := r) (φ := φ) (a := 0) (b := 4) (n := 1)
    (cg.comp_continuous (by fun_prop) fun t => mem_closedBall.mpr (rim t).le)
    (fun t => nz _ (rim t)) (by norm_num) cφ (by rw [turn]; simp)
  rw [Int.cast_one, one_mul] at C
  rw [← total, circ, ← C]
  apply rot_congr
  intro t ht
  apply congrArg g
  change _ = z + ((r / max r ‖f t‖ : ℝ) : ℂ) * f t
  have ne : (‖f t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nf t ht))
  rw [max_eq_right (far t ht), ofReal_div]
  conv_rhs => enter [2,2]; rw [hφ t ht]
  rw [← mul_assoc, div_mul_cancel₀ _ ne]

theorem certificate (hr : 0 < r) (g : ℂ → ℂ) (cg : ContinuousOn g (closedBall z r))
    (Z : Finset ℂ) (zeros : ∀ x, x ∈ Z ↔ x ∈ closedBall z r ∧ g x = 0)
    (inner : ∀ x ∈ Z, x ∈ ball z r) (N : ℂ → ℝ)
    (small : ∀ x ∈ Z, ∀ᶠ s in 𝓝[>] 0, circ g x s = N x)
    (six : Z.card = 6) (sign : ∀ x ∈ Z, N x = 1 ∨ N x = -1) (turn : circ g z r = -2) :
    (Z.filter (fun x => N x = 1)).card = 2 := by
  have h := disc_sum hr g cg Z zeros inner N small
  have e : (∑ x ∈ Z, N x) = ∑ x ∈ Z, ((if N x = 1 then (2:ℝ) else 0) - 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases sign x hx with a | a <;> norm_num [a]
  rw [turn, e, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, six, nsmul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  exact_mod_cast (show ((Z.filter (fun x => N x = 1)).card : ℝ) = 2 by linarith)

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Disc
