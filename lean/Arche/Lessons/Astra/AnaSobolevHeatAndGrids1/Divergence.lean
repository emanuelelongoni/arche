import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Cutoff

/-! Step 3. Green’s formula with smooth boundaries of the excised strips and discs. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Divergence

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Cutoff
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


structure Flow where
  x : Scalar
  y : Scalar

namespace Flow

def div (A : Flow) : Scalar := partial' 0 A.x + partial' 1 A.y

def times (A : Flow) (η : Scalar) : Flow := ⟨η * A.x, η * A.y⟩

def normal (A : Flow) (n : Plane) (x : Plane) : ℝ := A.x x * n 0 + A.y x * n 1

def flux (A : Flow) (d : Scalar) (x : Plane) :=
  A.x x * partial' 0 d x + A.y x * partial' 1 d x

structure Good (A : Flow) (U : Set Plane) : Prop where
  sx : Smooth U A.x
  sy : Smooth U A.y
  int : IntegrableOn A.div U

/-- An integrable bound on the normal component per unit distance. -/
def Control (A : Flow) (U : Set Plane) (d : Scalar) : Prop :=
  ∃ H : Scalar, IntegrableOn H U ∧ ∀ x ∈ U, |A.flux d x| ≤ |d x| * H x

variable {U : Set Plane} {A : Flow} {d η : Scalar} {x : Plane}

lemma Good.smooth (g : A.Good U) : Smooth U A.div :=
  fun x hx => (g.sx.pderiv 0 x hx).add (g.sy.pderiv 1 x hx)

lemma pd_mul {f : Scalar} (s : ContDiffAt ℝ ∞ f x) (t : ContDiffAt ℝ ∞ η x) (i : Fin 2) :
    partial' i (η * f) x = η x * partial' i f x + f x * partial' i η x := by
  rw [partial', fderiv_mul (t.differentiableAt (by simp)) (s.differentiableAt (by simp))]
  rfl

lemma div_times (g : A.Good U) (t : ContDiff ℝ ∞ η) (h : x ∈ U) :
    (A.times η).div x = η x * A.div x + A.flux η x := by
  simp only [times, div, flux, Pi.add_apply, pd_mul (g.sx x h) t.contDiffAt,
    pd_mul (g.sy x h) t.contDiffAt]
  ring

lemma flux_cut (k : ℕ) (s : ContDiff ℝ ∞ d) (x : Plane) :
    A.flux (cut k d) x = deriv (θ k) (d x) * A.flux d x := by
  simp only [flux, partial', cut_diff k s]
  ring

lemma flux_times (A : Flow) (η d : Scalar) (x : Plane) :
    (A.times η).flux d x = η x * A.flux d x := by
  simp only [times, flux, Pi.mul_apply]
  ring

lemma Control.times (c : A.Control U d) (h : ∀ x ∈ U, |η x| ≤ 1) :
    (A.times η).Control U d := by
  obtain ⟨H,j,k⟩ := c
  refine ⟨H,j,fun x hx => ?_⟩
  rw [flux_times, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h x hx)).trans (k x hx)

lemma smooth_times (g : A.Good U) (t : ContDiff ℝ ∞ η) : Smooth U (A.times η).div :=
  fun x hx =>
    (Smooth.pderiv (u := η * A.x) (fun y hy => t.contDiffAt.mul (g.sx y hy)) 0 x hx).add
      (Smooth.pderiv (u := η * A.y) (fun y hy => t.contDiffAt.mul (g.sy y hy)) 1 x hx)

/-- The cutoff derivative contributes no limiting boundary term if the
weighted normal component is integrable. This works also when d is
squared distance and its derivative is proportional to the radius. -/
lemma remove (o : IsOpen U) (g : A.Good U) (s : ContDiff ℝ ∞ d)
    (p : ∀ x ∈ U, 0 < d x) (c : A.Control U d)
    (h : ∀ k, (A.times (cut k d)).Good U → (∫ x in U, (A.times (cut k d)).div x) = 0) :
    (∫ x in U, A.div x) = 0 := by
  obtain ⟨C,c0,t⟩ := θ_bound
  obtain ⟨H,i,j⟩ := c
  let B : Scalar := fun x => |A.div x| + C * H x
  have bi : IntegrableOn B U := g.int.abs.add (i.const_mul C)
  have m (k) := (smooth_times g (cut_smooth k s)).cont.aestronglyMeasurable (μ := volume) o.measurableSet
  have b (k) : ∀ᵐ x ∂volume.restrict U, ‖(A.times (cut k d)).div x‖ ≤ B x := by
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    rw [Real.norm_eq_abs, div_times g (cut_smooth _ s) hx, flux_cut _ s]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_θ _ _)
    · have h0 := (abs_nonneg _).trans (j x hx)
      have h' : 0 ≤ H x := nonneg_of_mul_nonneg_right h0 (abs_pos.mpr (p x hx).ne')
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (j x hx) (abs_nonneg _)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (t _ _) h'
  have e (k) := h k ⟨fun y hy => (cut_smooth k s).contDiffAt.mul (g.sx y hy),
    fun y hy => (cut_smooth k s).contDiffAt.mul (g.sy y hy),
    Integrable.mono' bi (m k) (b k)⟩
  have l : ∀ᵐ x ∂volume.restrict U, Tendsto (fun k => (A.times (cut k d)).div x)
      atTop (𝓝 (A.div x)) := by
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_one s.continuous.continuousAt (p x hx)] with k hk
    have z : fderiv ℝ (cut k d) x = 0 := by rw [hk.fderiv_eq]; simp
    rw [div_times g (cut_smooth _ s) hx, hk.eq_of_nhds]
    simp [flux, partial', z]
  exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence B m bi b l)
    (tendsto_const_nhds.congr fun k => (e k).symm)

def Away (A : Flow) (U : Set Plane) (x : Plane) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ U → A.x y = 0 ∧ A.y y = 0

lemma Away.times (h : A.Away U x) (η : Scalar) : (A.times η).Away U x := by
  filter_upwards [h] with y hy m
  simp [Flow.times, (hy m).1, (hy m).2]

lemma times_away (k : ℕ) (s : ContDiff ℝ ∞ d) (h : d x = 0) : (A.times (cut k d)).Away U x := by
  filter_upwards [cut_zero k s.continuous.continuousAt h] with y hy _
  simp [times, hy]

lemma zero_partial (o : IsOpen U) (b : Bornology.IsBounded U) {f : Scalar}
    (s : Smooth U f) (h : ∀ x ∈ frontier U, ∀ᶠ y in 𝓝 x, y ∈ U → f y = 0)
    (i : Fin 2) : IntegrableOn (partial' i f) U ∧ (∫ x in U, partial' i f x) = 0 := by
  have t := inside_test o b s h
  have e : partial' i (U.indicator f) =ᵐ[volume.restrict U] partial' i f := by
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    rw [partial', partial', (indicator_inside o f hx).fderiv_eq]
  have z := weakDeriv_of_contDiff (contDiff_const (c := (1 : ℝ))) i _ t
  refine ⟨((t.pderiv i).smooth.continuous.integrable_of_hasCompactSupport
    (μ := volume) (t.pderiv i).compact).integrableOn.congr e, (integral_congr_ae e).symm.trans ?_⟩
  simpa [grad_apply, partial'] using z

lemma away_boundary (o : IsOpen U) (b : Bornology.IsBounded U) (g : A.Good U)
    (h : ∀ x ∈ frontier U, A.Away U x) : (∫ x in U, A.div x) = 0 := by
  have i := zero_partial o b g.sx (fun x hx => (h x hx).mono fun _ hy m => (hy m).1) 0
  have j := zero_partial o b g.sy (fun x hx => (h x hx).mono fun _ hy m => (hy m).2) 1
  simp only [div, Pi.add_apply]
  rw [integral_add i.1 j.1, i.2, j.2, add_zero]

end Flow

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Divergence
