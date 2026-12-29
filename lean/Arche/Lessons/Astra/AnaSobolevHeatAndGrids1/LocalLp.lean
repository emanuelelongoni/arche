import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.CornerEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Step 3. Local square integrability, including the vertex weights for the circular boundaries. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.LocalLp

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Sides CornerEstimates
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {P : Polygon U} {u f : Scalar} {v : Plane}

lemma whole (b : Bornology.IsBounded U)
    (h : ∀ x ∈ closure U, ∃ r : ℝ, 0 < r ∧ IntegrableOn f (ball x r ∩ U)) :
    IntegrableOn f U := by
  have t : LocallyIntegrableOn f (closure U) (volume.restrict U) := by
    intro x hx
    obtain ⟨r,p,k⟩ := h x hx
    refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p), ?_⟩
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_ball]
  have e := t.integrableOn_isCompact b.isCompact_closure
  rwa [IntegrableOn, Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_self_of_subset_right subset_closure] at e

/-- An exponent strictly larger than -2 is sufficient. -/
lemma radial (v : Plane) (r : ℝ) {a : ℝ} (p : -2 < a) :
    IntegrableOn (fun x => dist x v ^ a) (ball v r) := by
  have e : Module.finrank ℝ Plane = 2 := by simp [Plane, E]
  have h : IntegrableOn (fun x : Plane => ‖x‖ ^ a) (ball 0 r) := by
    apply integrableOn_ball_of_norm_le_rpow (α := -a) (C := 1)
      (by rw [e]; norm_num) (by rw [e]; norm_num; linarith)
    · filter_upwards with x
      simp only [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _), le_refl]
    · exact (by fun_prop : Measurable (fun x : Plane => ‖x‖ ^ a)).aestronglyMeasurable
  have t := ((measurePreserving_add_right volume (-v)).integrableOn_comp_preimage
    (Homeomorph.addRight (-v)).measurableEmbedding).mpr h
  have S : (fun y => y + -v) ⁻¹' ball (0 : Plane) r = ball v r := by
    ext x; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [S] at t
  simpa only [Function.comp_def, dist_eq_norm, sub_eq_add_neg] using t

lemma corner_sq (o : IsOpen U) (c : ContinuousOn f U)
    {r α C : ℝ} (a : 1 < α) (h : ∀ x ∈ ball v r, x ∈ U →
      |f x| ≤ C * dist x v ^ (α - 2)) :
    IntegrableOn (fun x => f x ^ 2) (ball v r ∩ U) := by
  have d := radial v r (a := (α-2)+(α-2)) (by linarith)
  apply Integrable.mono' ((d.mono_set inter_subset_left).const_mul (C ^ 2))
    (((c.pow 2).mono inter_subset_right).aestronglyMeasurable
      (measurableSet_ball.inter o.measurableSet))
  filter_upwards [ae_restrict_mem (measurableSet_ball.inter o.measurableSet)] with x hx
  have t := pow_le_pow_left₀ (abs_nonneg _) (h x hx.1 hx.2) 2
  rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast dist_nonneg, Nat.cast_ofNat,
    mul_two] at t
  rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))]
  exact t

lemma not_vertex (P : Polygon U) (hv : v ∈ P.vertices) : v ∉ U := by
  have h := P.boundary _ hv
  rw [P.isOpen.frontier_eq] at h
  exact h.2

lemma around_regular (s : Smooth U u) (b : SideData P u) (x : Plane) (hx : x ∈ closure U)
    (n : x ∉ P.vertices) :
    ∃ (r : ℝ) (w : Scalar), 0 < r ∧ Smooth (ball x r) w ∧ EqOn w u (ball x r ∩ U) := by
  by_cases h : x ∈ U
  · obtain ⟨r,p,e⟩ := Metric.isOpen_iff.mp P.isOpen x h
    exact ⟨r,u,p,fun y hy => s _ (e hy),fun _ _ => rfl⟩
  have t : x ∈ frontier U := ⟨hx,fun k => h (interior_subset k)⟩
  obtain ⟨i,hi,_⟩ := P.edge x t n
  obtain ⟨r,w,p,c,k,_⟩ := b x t n i hi
  exact ⟨r,w,p,c,k⟩

lemma partial_eq {x : Plane} {f g : Scalar} (e : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    partial' i f =ᶠ[𝓝 x] partial' i g :=
  (e.fderiv (𝕜 := ℝ)).mono fun _ h => by rw [partial', partial', h]

lemma regular_sq (s : Smooth U u) (b : SideData P u) (x : Plane) (hx : x ∈ closure U)
    (n : x ∉ P.vertices) (i j : Fin 2) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun y => partial' i (partial' j u) y ^ 2) (ball x r ∩ U) := by
  obtain ⟨r,w,p,c,k⟩ := around_regular s b x hx n
  have m := (((c.pderiv j).pderiv i).cont.pow 2).locallyIntegrableOn
    (μ := volume) measurableSet_ball
  have q := m.integrableOn_compact_subset
    (closedBall_subset_ball (half_lt_self p)) (isCompact_closedBall _ _)
  refine ⟨r/2, half_pos p, (q.mono_set (inter_subset_left.trans ball_subset_closedBall)).congr ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_ball.inter P.isOpen.measurableSet)] with y hy
  have e := k.eventuallyEq_of_mem ((isOpen_ball.inter P.isOpen).mem_nhds
    ⟨ball_subset_ball (half_le_self p.le) hy.1,hy.2⟩)
  exact congrArg (fun t : ℝ => t ^ 2) (partial_eq (partial_eq e j) i).eq_of_nhds

theorem hessian_L2 (s : Smooth U u) (b : SideData P u) (a : CornerData P u) (i j : Fin 2) :
    MemLp (partial' i (partial' j u)) 2 (volume.restrict U) := by
  apply (memLp_two_iff_integrable_sq
    (((s.pderiv j).pderiv i).cont.aestronglyMeasurable P.isOpen.measurableSet)).mpr
  apply whole P.bounded
  intro x hx
  by_cases n : x ∈ P.vertices
  · obtain ⟨α,t,C,_,ρ,p,h⟩ := a x n
    exact ⟨ρ,p,corner_sq P.isOpen ((s.pderiv j).pderiv i).cont t
      (C := C) fun y hy m => (h _ hy m).2 i j⟩
  · exact regular_sq s b x hx n i j


lemma grad_cont (s : Smooth U u) : ContinuousOn (fun x => ‖∇ u x‖) U := by
  simp only [norm_grad]
  exact fun x hx => ((s x hx).fderiv_right (m := 1) (by simp)).continuousAt.norm.continuousWithinAt

lemma dist_pos_of_vertex (hv : v ∈ P.vertices) {x : Plane} (m : x ∈ U) :
    0 < dist x v :=
  dist_pos.mpr fun h => not_vertex P hv (h ▸ m)

def weight (u : Scalar) (v x : Plane) := ‖∇ u x‖ / dist x v

/-- This extra L² estimate is precisely what will absorb the derivative
of the smooth circular cut at a corner. -/
theorem weighted_L2 (s : Smooth U u) (g : MemLp (∇ u) 2 (volume.restrict U))
    (a : CornerData P u) (hv : v ∈ P.vertices) :
    MemLp (weight u v) 2 (volume.restrict U) := by
  have c : ContinuousOn (weight u v) U :=
    (grad_cont s).div (continuous_id.dist continuous_const).continuousOn
      fun _ hx => (dist_pos_of_vertex hv hx).ne'
  apply (memLp_two_iff_integrable_sq (c.aestronglyMeasurable P.isOpen.measurableSet)).mpr
  apply whole P.bounded
  intro x _
  by_cases e : x = v
  · subst x
    obtain ⟨α,t,C,_,ρ,p,h⟩ := a v hv
    refine ⟨ρ,p,corner_sq P.isOpen c t (C := C) fun y hy m => ?_⟩
    have d := dist_pos_of_vertex hv m
    rw [weight, abs_of_nonneg (by positivity), show α - 2 = α - 1 - 1 by ring,
      Real.rpow_sub_one d.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h y hy m).1 d.le
  · let δ := dist x v / 2
    have p : 0 < δ := half_pos (dist_pos.mpr e)
    refine ⟨δ,p,?_⟩
    have i : IntegrableOn (fun y => ‖∇ u y‖ ^ 2) U :=
      g.integrable_norm_pow (p := 2) (by decide)
    apply Integrable.mono' ((i.mono_set inter_subset_right).div_const (δ ^ 2))
      (((c.pow 2).mono inter_subset_right).aestronglyMeasurable
        (measurableSet_ball.inter P.isOpen.measurableSet))
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter P.isOpen.measurableSet)] with y hy
    have t : δ ≤ dist y v := by
      have := mem_ball.mp hy.1
      unfold δ at *
      linarith [dist_triangle x y v, dist_comm y x]
    rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (weight u v y)), weight, div_pow]
    gcongr

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.LocalLp
