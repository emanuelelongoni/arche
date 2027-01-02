import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Divergence
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.LocalLp

/-! Step 3. Remove the circular neighborhoods first, then the strips adjacent to the sides. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Green

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Cutoff LocalLp Divergence Divergence.Flow
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {P : Polygon U} {A : Flow}

def line (P : Polygon U) (i : Fin P.sides) : Scalar := height (P.p i) (P.n i)

lemma line_smooth (P : Polygon U) (i : Fin P.sides) : ContDiff ℝ ∞ (line P i) :=
  height_smooth _ _

lemma inside (P : Polygon U) (i : Fin P.sides) (x : Plane) (hx : x ∈ U) :
    0 < line P i x := (P.mem _).mp hx i

lemma line_flux (A : Flow) (P : Polygon U) (i : Fin P.sides) :
    A.flux (line P i) = A.normal (P.n i) := by
  ext x
  have t (j : Fin 2) : partial' j (line P i) x = P.n i j := by
    rw [partial', line, height_diff, real_inner_comm]
    simpa [SobolevSpaces.Basic.unit] using EuclideanSpace.inner_basisFun_real (Fin 2) (P.n i) j
  rw [flux, t, t, normal]

def Flat (P : Polygon U) (A : Flow) : Prop :=
  ∀ x ∈ closure U, x ∉ P.vertices → ∀ i, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, y ∈ U →
    |A.normal (P.n i) y| ≤ |line P i y| * M

lemma flat_times (b : Flat P A) {η : Scalar} (h : ∀ x, |η x| ≤ 1) : Flat P (A.times η) := by
  intro x hx n i
  obtain ⟨M,k⟩ := b x hx n i
  refine ⟨M, ?_⟩
  filter_upwards [k] with y hy m
  rw [← line_flux, flux_times, line_flux, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h _)).trans (hy m)

lemma side_control (g : A.Good U) (b : Flat P A) (v : ∀ x ∈ P.vertices, A.Away U x)
    (i : Fin P.sides) : A.Control U (line P i) := by
  let H : Scalar := fun x => |A.normal (P.n i) x| / |line P i x|
  have c : ContinuousOn H U :=
    ((g.sx.cont.mul continuousOn_const).add
      (g.sy.cont.mul continuousOn_const)).abs.div (line_smooth P i).continuous.abs.continuousOn
        fun x hx => (abs_pos.mpr (inside P i x hx).ne').ne'
  have localBound (x : Plane) (hx : x ∈ closure U) :
      ∃ M : ℝ, ∀ᶠ y in 𝓝 x, y ∈ U → |H y| ≤ M := by
    by_cases h : x ∈ P.vertices
    · refine ⟨0, ?_⟩
      filter_upwards [v x h] with y hy m
      simp [H, normal, (hy m).1, (hy m).2]
    obtain ⟨M,d⟩ := b x hx h i
    refine ⟨M, ?_⟩
    filter_upwards [d] with y hy m
    rw [abs_of_nonneg (show 0 ≤ H y by unfold H; positivity)]
    unfold H
    rw [div_le_iff₀ (abs_pos.mpr (inside P i y m).ne'), mul_comm]
    exact hy m
  refine ⟨H,whole P.bounded ?_,fun x hx => ?_⟩
  · intro x hx
    obtain ⟨M,t⟩ := localBound x hx
    obtain ⟨r,p,k⟩ := Metric.eventually_nhds_iff.mp t
    refine ⟨r,p,?_⟩
    have m : MeasurableSet (ball x r ∩ U) := measurableSet_ball.inter P.isOpen.measurableSet
    have hb : volume (ball x r ∩ U) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right) P.bounded.measure_lt_top).ne
    apply Integrable.mono' (integrableOn_const (C := M) hb)
      ((c.mono inter_subset_right).aestronglyMeasurable m)
    filter_upwards [ae_restrict_mem m] with y hy
    exact k hy.1 hy.2
  · rw [line_flux]
    unfold H
    have p := abs_pos.mpr (inside P i x hx).ne'
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ p.ne']

/-- Only cuts meeting the boundary need attention. -/
lemma sides_removed (P : Polygon U) (s : Finset (Fin P.sides))
    (g : A.Good U) (b : Flat P A) (v : ∀ x ∈ P.vertices, A.Away U x)
    (h : ∀ i ∉ s, ∀ x, line P i x = 0 → A.Away U x) :
    (∫ x in U, A.div x) = 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    apply away_boundary P.isOpen P.bounded g
    intro x hx
    by_cases hv : x ∈ P.vertices
    · exact v x hv
    obtain ⟨i,hi,_⟩ := P.edge x hx hv
    exact h i (by simp) _ hi
  | @insert i s hi ih =>
    apply remove P.isOpen g (line_smooth P i) (inside P i) (side_control g b v i)
    intro k t
    refine ih t (flat_times b fun _ => abs_θ _ _) (fun x hx => (v x hx).times _) ?_
    intro j hj x hx
    by_cases e : j = i
    · subst j
      exact times_away k (line_smooth _ _) hx
    · exact (h j (by simp [e,hj]) x hx).times _

def radiusSq (v x : Plane) := ‖x - v‖ ^ 2

lemma radius_smooth (v : Plane) : ContDiff ℝ ∞ (radiusSq v) :=
  (contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)

lemma cuts_removed (P : Polygon U) (s : Finset Plane) (q : s ⊆ P.vertices)
    (g : A.Good U) (b : Flat P A) (a : ∀ v ∈ P.vertices, A.Control U (radiusSq v))
    (h : ∀ v ∈ P.vertices, v ∉ s → A.Away U v) :
    (∫ x in U, A.div x) = 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    exact sides_removed P Finset.univ g b (fun x hx => h _ hx (by simp)) (by simp)
  | @insert v s hv ih =>
    have m := q (Finset.mem_insert_self v s)
    have p (x) (hx : x ∈ U) : 0 < radiusSq v x := by
      rw [radiusSq, ← dist_eq_norm]
      exact pow_pos (dist_pos_of_vertex m hx) _
    apply remove P.isOpen g (radius_smooth v) p (a _ m)
    intro k t
    refine ih (Finset.Subset.trans (Finset.subset_insert _ _) q) t
      (flat_times b fun _ => abs_θ _ _) (fun y hy => (a _ hy).times fun _ _ => abs_θ _ _) ?_
    intro y hy n
    by_cases e : y = v
    · subst y
      exact times_away k (radius_smooth _) (by simp [radiusSq])
    · exact (h y hy (by simp [e,n])).times _

theorem green_formula (P : Polygon U) (g : A.Good U) (b : Flat P A)
    (a : ∀ v ∈ P.vertices, A.Control U (radiusSq v)) :
    (∫ x in U, A.div x) = 0 :=
  cuts_removed P P.vertices (by rfl) g b a (fun _ m n => (n m).elim)

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Green
