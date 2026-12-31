import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Odd
import Arche.Lessons.Pde.WeylLemma

/-! Step 1. Vanishing smooth continuation across the open sides. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sides

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Mirror Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Odd
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


open Arche.Lessons.Pde.MeanValue

variable {U : Set Plane} {F u : Scalar} {p n a : Plane} {r : ℝ}

lemma smooth_harm (o : IsOpen U) (h : Harm U u) : Smooth U u := by
  have c : ContinuousOn u U := fun x hx => (h x hx).1.continuousAt.continuousWithinAt
  have m := meanValue o (u := u)
  exact fun x hx => (m.2 c (m.1 h).1).1.contDiffAt (o.mem_nhds hx)

lemma true_odd (hn : ‖n‖ = 1) (ha : height p n a = 0)
    {w : Scalar} (c : ContinuousOn w (ball a r))
    (e : odd U p n u =ᵐ[volume.restrict (ball a r)] w) :
    ∀ x ∈ ball a r, w (mirror p n x) = -w x := by
  have m : MapsTo (mirror p n) (ball a r) (ball a r) :=
    fun _ hx => (mirror_ball hn ha).mpr hx
  have t := (ae_restrict_iff' measurableSet_ball).mp e
  have b : w ∘ mirror p n =ᵐ[volume.restrict (ball a r)] -w := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [t, (mirror_pres p n).quasiMeasurePreserving.ae t] with x hx hy h
    rw [Function.comp_apply, ← hy (m h), Pi.neg_apply, ← hx h, odd_mirror hn]
  exact Measure.eqOn_open_of_ae_eq b isOpen_ball
    (c.comp (frame_smooth _ _).continuous.continuousOn m) c.neg

/-- Smooth local extensions, with the whole straight line as zero set
within the neighborhood. -/
def SideData (P : Polygon U) (u : Scalar) : Prop :=
  ∀ a ∈ frontier U, a ∉ P.vertices → ∀ i, height (P.p i) (P.n i) a = 0 →
    ∃ (r : ℝ) (w : Scalar), 0 < r ∧ Smooth (ball a r) w ∧
      EqOn w u (ball a r ∩ U) ∧
      (∀ x ∈ ball a r, height (P.p i) (P.n i) x = 0 → w x = 0) ∧
      (∀ x ∈ ball a r, x ∈ frontier U → height (P.p i) (P.n i) x = 0)

lemma height_closure (P : Polygon U) (i : Fin P.sides) {x : Plane} (hx : x ∈ closure U) :
    0 ≤ height (P.p i) (P.n i) x := by
  have a : U ⊆ {y | 0 ≤ height (P.p i) (P.n i) y} :=
    fun y hy => ((P.mem y).mp hy i).le
  exact closure_minimal a (isClosed_le continuous_const (height_cont _ _)) hx

lemma away_load (o : IsOpen U) (t : IsTest U F) (ha : a ∈ frontier U) :
    ∀ᶠ y in 𝓝 a, F y = 0 := by
  rw [o.frontier_eq] at ha
  exact notMem_tsupport_iff_eventuallyEq.mp (fun h => ha.2 (t.supp h))

lemma edge_ball (P : Polygon U) (t : IsTest U F) (ha : a ∈ frontier U)
    (hv : a ∉ P.vertices) (i : Fin P.sides) (hi : height (P.p i) (P.n i) a = 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ x ∈ ball a r, F x = 0) ∧
      ∀ x ∈ ball a r, x ∈ frontier U → height (P.p i) (P.n i) x = 0 := by
  obtain ⟨j,_,hj⟩ := P.edge a ha hv
  obtain rfl : j = i := by
    by_contra h
    exact (hj i (Ne.symm h)).ne hi.symm
  have g : ∀ᶠ x in 𝓝 a, ∀ k, k ≠ j → 0 < height (P.p k) (P.n k) x := by
    apply eventually_all.mpr
    intro k
    by_cases h : k = j
    · exact .of_forall fun _ h' => (h' h).elim
    exact ((height_cont _ _).continuousAt.eventually (lt_mem_nhds (hj k h))).mono
      fun _ hh _ => hh
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp ((away_load P.isOpen t ha).and g)
  refine ⟨r, hr, fun x hx => (h hx).1, fun x hx hfront => ?_⟩
  rw [P.isOpen.frontier_eq] at hfront
  symm
  exact (height_closure P j hfront.1).eq_or_lt.resolve_right fun a =>
    hfront.2 ((P.mem x).mpr fun k => by
      by_cases h' : k = j
      · rwa [h']
      · exact (h hx).2 k h')

theorem straight_sides (P : Polygon U) (t : IsTest U F) (h : ClassicalData U F u) :
    SideData P u := by
  intro a ha hv i hi
  obtain ⟨r,hr,l,b⟩ := edge_ball P t ha hv i hi
  have m := odd_mem P.isOpen h.zero (P.p i) (P.n i)
  have pos : ∀ x ∈ U, 0 < height (P.p i) (P.n i) x := fun x hx => (P.mem x).mp hx i
  obtain ⟨w, hw, e⟩ := Pde.WeylLemma.weyl (n := 2) (by decide)
    (show IsOpen (ball a r) from isOpen_ball)
    (fun K _ k => (m.locallyIntegrable (by norm_num)).integrableOn_isCompact k)
    (fun φ s k sub => odd_weak P.isOpen P.bounded h.zero h.eqn (P.normal i) hi pos b l
      (show IsTest (ball a r) φ from ⟨s,k,sub⟩))
  have s := smooth_harm isOpen_ball hw
  refine ⟨r,w,hr,s,?_,?_,b⟩
  · have eq : w =ᵐ[volume.restrict (ball a r ∩ U)] u := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left e,
        ae_restrict_mem (measurableSet_ball.inter P.isOpen.measurableSet)] with x he hx
      exact he.symm.trans (odd_inside (P.normal i) pos u hx.2)
    exact Measure.eqOn_open_of_ae_eq eq (isOpen_ball.inter P.isOpen)
      (s.cont.mono inter_subset_left) (h.smooth.cont.mono inter_subset_right)
  · intro x hx z
    have a' := true_odd (P.normal i) hi s.cont e x hx
    rw [mirror_fixed (P.normal i) z] at a'
    linarith

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sides
