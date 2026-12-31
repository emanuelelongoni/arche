import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ClassicalSolution
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Smooth truncation by distance. The same cutoff will remove strips and corner discs. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Cutoff

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def θ (k : ℕ) (t : ℝ) : ℝ := 1 - bump (k * t)

lemma smooth_θ (k : ℕ) : ContDiff ℝ ∞ (θ k) :=
  contDiff_const.sub (bump.contDiff.comp (contDiff_const.mul contDiff_id))

lemma abs_θ (k : ℕ) (t : ℝ) : |θ k t| ≤ 1 := by
  unfold θ
  rw [abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
  exact sub_le_self _ bump.nonneg

lemma θ_zero (k : ℕ) : θ k =ᶠ[𝓝 0] 0 := by
  have t : Tendsto (fun u : ℝ => k * u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0)).const_mul (k : ℝ)
  filter_upwards [t.eventually bump.eventuallyEq_one] with y hy
  exact sub_eq_zero.mpr hy.symm

lemma θ_one {t : ℝ} (ht : 0 < t) : ∀ᶠ k : ℕ in atTop, θ k =ᶠ[𝓝 t] 1 := by
  have a : Tendsto (fun k : ℕ => (k : ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  filter_upwards [a.eventually (eventually_gt_atTop 2)] with k hk
  have s : IsOpen {y : ℝ | (2 : ℝ) < k * y} := isOpen_lt continuous_const
    (show Continuous (fun x : ℝ => (k : ℝ) * x) by fun_prop)
  filter_upwards [s.mem_nhds (show t ∈ {y : ℝ | (2 : ℝ) < k * y} from hk)] with y hy
  have h : (2 : ℝ) < k * y := hy
  have z : bump (k * y) = 0 := bump.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact h.le.trans (le_abs_self _))
  simp [θ, z]

/-- The factor 1/ε from differentiating is compensated by distance. -/
lemma θ_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (t : ℝ), |deriv (θ k) t| * |t| ≤ C := by
  have c : Continuous (deriv bump) :=
    (show ContDiff ℝ 1 bump from bump.contDiff).continuous_deriv_one
  have h : HasCompactSupport (fun t => deriv bump t * t) := bump.hasCompactSupport.deriv.mul_right
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuous (c.mul continuous_id)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun k t => ?_⟩
  have d : HasDerivAt (θ k) (-(deriv bump (k * t) * (k : ℝ))) t := by
    simpa [θ] using! (((show ContDiff ℝ 1 bump from bump.contDiff).differentiable one_ne_zero
      (k * t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (k : ℝ))).const_sub 1
  rw [d.deriv, abs_neg, ← abs_mul, mul_assoc]
  exact hC _

def cut (k : ℕ) (d : Scalar) : Scalar := θ k ∘ d

lemma cut_smooth (k : ℕ) {d : Scalar} (h : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (cut k d) :=
  (smooth_θ k).comp h

lemma cut_zero (k : ℕ) {d : Scalar} {x : Plane} (c : ContinuousAt d x) (h : d x = 0) :
    cut k d =ᶠ[𝓝 x] 0 :=
  (θ_zero k).comp_tendsto (show Tendsto d (𝓝 x) (𝓝 0) by rw [← h]; exact c)

lemma cut_one {d : Scalar} {x : Plane} (c : ContinuousAt d x) (h : 0 < d x) :
    ∀ᶠ k : ℕ in atTop, cut k d =ᶠ[𝓝 x] 1 :=
  (θ_one h).mono fun _ e => e.comp_tendsto c

lemma cut_diff (k : ℕ) {d : Scalar} (h : ContDiff ℝ ∞ d) (x v : Plane) :
    fderiv ℝ (cut k d) x v = deriv (θ k) (d x) * fderiv ℝ d x v := by
  rw [cut, (((smooth_θ k).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
    ((h.differentiable (by simp) x).hasFDerivAt)).fderiv]
  rfl

lemma height_smooth (p n : Plane) : ContDiff ℝ ∞ (height p n) :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

lemma height_diff (p n x v : Plane) : fderiv ℝ (height p n) x v = ⟪v, n⟫ := by
  have eq : height p n = (innerSL ℝ n) ∘ (fun y => y - p) :=
    funext fun _ => real_inner_comm _ _
  have h : HasFDerivAt (fun y => y - p) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).sub_const p
  rw [eq, ((innerSL ℝ n).comp_hasFDerivAt h).fderiv]
  exact real_inner_comm v n


variable {U : Set Plane} {f : Scalar}

lemma indicator_inside (o : IsOpen U) (f : Scalar) {x : Plane} (hx : x ∈ U) :
    U.indicator f =ᶠ[𝓝 x] f := by
  filter_upwards [o.mem_nhds hx] with y hy using indicator_of_mem hy _

lemma inside_test (o : IsOpen U) (b : Bornology.IsBounded U) (s : Smooth U f)
    (h : ∀ x ∈ frontier U, ∀ᶠ y in 𝓝 x, y ∈ U → f y = 0) : IsTest U (U.indicator f) := by
  have a {x} (hx : x ∉ U) : U.indicator f =ᶠ[𝓝 x] 0 := by
    by_cases c : x ∈ closure U
    · have h' : x ∈ frontier U := ⟨c, fun k => hx (interior_subset k)⟩
      filter_upwards [h x h'] with y hy
      by_cases m : y ∈ U <;> simp [m, hy]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds c] with y hy
      exact indicator_of_notMem (fun m => hy (subset_closure m)) _
  have sub : tsupport (U.indicator f) ⊆ U := fun _ hx =>
    Classical.byContradiction fun hn => notMem_tsupport_iff_eventuallyEq.mpr (a hn) hx
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    b.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (sub.trans subset_closure), sub⟩
  by_cases hx : x ∈ U
  · exact (s x hx).congr_of_eventuallyEq (indicator_inside o _ hx)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (a hx)

/-- Restrict a test by the cutoff at one level set, and then by zero to the domain. -/
lemma strip_test (o : IsOpen U) (b : Bornology.IsBounded U) {d : Scalar}
    (hd : ContDiff ℝ ∞ d) (s : ContDiff ℝ ∞ f)
    (van : ∀ x ∈ frontier U, x ∈ tsupport f → d x = 0) (k : ℕ) :
    IsTest U (U.indicator (cut k d * f)) := by
  apply inside_test o b (fun _ _ => ((cut_smooth k hd).mul s).contDiffAt)
  intro x hx
  by_cases h : x ∈ tsupport f
  · filter_upwards [cut_zero k hd.continuous.continuousAt (van x hx h)] with y hy _
    simp [hy]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy _
    simp [hy]

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Cutoff
