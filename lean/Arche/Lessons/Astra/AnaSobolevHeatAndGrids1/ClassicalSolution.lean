import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Shared

/-! The interior representative, its gradient, and the pointwise equation. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ClassicalSolution

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {f u φ : Scalar} {g : Vector}

def Smooth (U : Set Plane) (u : Scalar) : Prop := ∀ x ∈ U, ContDiffAt ℝ ∞ u x

lemma Smooth.cont (h : Smooth U u) : ContinuousOn u U :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

lemma Smooth.pderiv (h : Smooth U u) (i : Fin 2) : Smooth U (partial' i u) :=
  fun x hx => ((h x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma Smooth.laplacian (h : Smooth U u) : Smooth U (lap u) := by
  unfold Smooth lap
  simp only [Fin.sum_univ_two]
  exact fun x hx => ((h.pderiv 0 |>.pderiv 0) x hx).add ((h.pderiv 1 |>.pderiv 1) x hx)

lemma Smooth.int_mul (h : Smooth U u) (t : IsTest U φ) : Integrable (fun x => u x * φ x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ t.compact.mul_left
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (h x hx).continuousAt.mul t.smooth.continuous.continuousAt
  have hn : x ∉ tsupport φ := fun h => hx (t.supp h)
  refine continuousAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

/-- Only need smoothness on the open set, even if the representative outside
it is arbitrary. -/
lemma Smooth.weak (h : Smooth U u) (i : Fin 2) : WeakDeriv U i u (partial' i u) := by
  intro φ t
  rw [(t.pderiv i).setIntegral, t.setIntegral]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h.pderiv i).int_mul t) (h.int_mul (t.pderiv i)) (h.int_mul t)
    (fun x hx => (h x (t.supp hx)).differentiableAt (by simp))
    (fun x _ => t.smooth.differentiable (by simp) x)

lemma gradient_ae (o : IsOpen U) (s : Smooth U u) (h : HasGrad U 2 u g) :
    g =ᵐ[volume.restrict U] ∇ u := by
  have c (i : Fin 2) : (fun x => g x i - partial' i u x) =ᵐ[volume.restrict U] 0 := by
    have li := locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_apply h.grad_mem i).locallyIntegrable (by norm_num))
    apply ae_zero_test o (li.sub ((s.pderiv i).cont.locallyIntegrableOn o.measurableSet))
    intro φ t
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_prod (memLp_apply h.grad_mem i) (t.memLp _))
      ((s.pderiv i).int_mul t).integrableOn]
    exact sub_eq_zero.mpr (neg_inj.mp ((h.weak i φ t).symm.trans (s.weak i φ t)))
  filter_upwards [ae_all_iff.mpr c] with x hx
  ext i
  rw [grad_apply]
  exact sub_eq_zero.mp (hx i)

lemma Smooth.move_lap (s : Smooth U u) (t : IsTest U φ) :
    (∫ x in U, u x * lap φ x) = ∫ x in U, lap u x * φ x := by
  simp only [lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (s.int_mul ((t.pderiv i).pderiv i)).integrableOn),
    integral_finsetSum _ (fun i _ => ((s.pderiv i |>.pderiv i).int_mul t).integrableOn)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [s.weak i _ (t.pderiv i), (s.pderiv i).weak i φ t, neg_neg]

lemma pointwise (o : IsOpen U) (t : IsTest U f) (s : Smooth U u) (e : Distr U f u) :
    ∀ x ∈ U, lap u x = -f x := by
  have r : Smooth U f := fun _ _ => t.smooth.contDiffAt
  have c := s.laplacian.cont.add r.cont
  have z : (fun x => lap u x + f x) =ᵐ[volume.restrict U] 0 := by
    apply ae_zero_test o (c.locallyIntegrableOn o.measurableSet)
    intro φ a
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (s.laplacian.int_mul a).integrableOn (r.int_mul a).integrableOn,
      ← s.move_lap a, ← e φ a, add_neg_cancel]
  exact fun x hx => eq_neg_of_add_eq_zero_left
    (Measure.eqOn_open_of_ae_eq z o c continuousOn_const hx)

structure ClassicalData (U : Set Plane) (f u : Scalar) : Prop where
  smooth : Smooth U u
  zero : HasGrad0 U 2 u (∇ u)
  eqn : WeakEq U f (∇ u)
  pde : ∀ x ∈ U, lap u x = -f x

lemma classical_of_ae {w : Scalar} (o : IsOpen U) (t : IsTest U f)
    (hu : HasGrad0 U 2 u g) (e : WeakEq U f g) (hw : Smooth U w)
    (a : u =ᵐ[volume.restrict U] w) :
    ClassicalData U f w ∧ g =ᵐ[volume.restrict U] ∇ w := by
  have b := gradient_ae o hw (hu.toHasGrad.congr a .rfl)
  have z := HasGrad0.congr hu a b
  have E' : WeakEq U f (∇ w) := by
    intro v k hv
    refine (integral_congr_ae ?_).trans (e v k hv)
    filter_upwards [b] with x hx
    rw [hx]
  exact ⟨⟨hw, z, E', pointwise o t hw ((weak_iff_distr (t.memLp _) z.toHasGrad).mp E')⟩, b⟩

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ClassicalSolution
