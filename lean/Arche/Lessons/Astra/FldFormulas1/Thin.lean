import Arche.Lessons.Astra.FldFormulas1.Shared
import Arche.Lessons.SeveralComplex.Cauchy

/-! Thin sets. The balls are for the maximum norm on the coordinate space.
We use Archē's continuous, separately holomorphic functions, converting to
analytic maps on open sets by the cited several-variable Cauchy theorem. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Thin
open Metric Set Filter Topology
open Arche.Lessons.Astra.FldFormulas1.Shared (countableZeros)
open Arche.Lessons.SeveralComplex.Cauchy (Point holomorphic analytic_iff)

structure Patch (n : ℕ) where
  center : Point n
  radius : ℝ
  pos : 0 < radius
  f : Point n → ℂ
  hol : holomorphic (ball center radius) f
  nz : ¬ EqOn f 0 (ball center radius)

variable {n : ℕ}

def Patch.zeros (p : Patch n) := {z ∈ ball p.center p.radius | p.f z = 0}

def IsThin (T : Set (Point n)) : Prop :=
  ∃ S : Set (Patch n), S.Countable ∧ ∀ z ∈ T, ∃ p ∈ S, z ∈ p.zeros

theorem IsThin.mono {T V : Set (Point n)} (h : IsThin T) (sub : V ⊆ T) : IsThin V := by
  obtain ⟨S, c, cov⟩ := h
  exact ⟨S, c, fun z hz => cov z (sub hz)⟩

theorem thin_iUnion {ι : Type*} [Countable ι] {T : ι → Set (Point n)}
    (h : ∀ i, IsThin (T i)) : IsThin (⋃ i, T i) := by
  choose S c cov using h
  refine ⟨⋃ i, S i, countable_iUnion c, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨p, hp, hzp⟩ := cov i z hi
  exact ⟨p, mem_iUnion.mpr ⟨i,hp⟩, hzp⟩

abbrev RealPoint (n : ℕ) := Fin n → ℝ

/-- Coordinatewise inclusion of the real locus. -/
def realMap : RealPoint n →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- Step 2. First differentiate on the real slice, then use complex linearity.
The same reasoning applies to maps taking values in spaces of higher derivatives. -/
lemma derivative_real {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {f : Point n → F} {x : RealPoint n}
    (hf : DifferentiableAt ℂ f (realMap x)) (h : f ∘ realMap =ᶠ[𝓝 x] 0) :
    fderiv ℂ f (realMap x) = 0 := by
  have eq := ((hf.hasFDerivAt.restrictScalars ℝ).comp x realMap.hasFDerivAt).fderiv
  rw [h.fderiv_eq, fderiv_zero] at eq
  have vanish (v : RealPoint n) : fderiv ℂ f (realMap x) (realMap v) = 0 :=
    DFunLike.congr_fun eq.symm v
  apply ContinuousLinearMap.ext
  intro v
  have split : v = realMap (fun i => (v i).re) + Complex.I • realMap (fun i => (v i).im) := by
    funext i
    change v i = ((v i).re : ℂ) + Complex.I * (v i).im
    rw [mul_comm, Complex.re_add_im]
  rw [split, map_add, map_smul, vanish, vanish, smul_zero, zero_add]
  rfl

lemma derivatives_real {U : Set (Point n)} (o : IsOpen U) {f : Point n → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (m : ℕ) {x : RealPoint n} (hx : realMap x ∈ U)
    (h : f ∘ realMap =ᶠ[𝓝 x] 0) : iteratedFDeriv ℂ m f (realMap x) = 0 := by
  induction m generalizing x with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro v
    exact h.eq_of_nhds
  | succ m ih =>
    have zero : iteratedFDeriv ℂ m f ∘ realMap =ᶠ[𝓝 x] 0 := by
      filter_upwards [realMap.continuous.continuousAt.eventually (o.mem_nhds hx),
        h.eventuallyEq_nhds] with y hy ey
      exact ih hy ey
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_succ_apply_left,
      derivative_real (hf.iteratedFDeriv m _ hx).differentiableAt zero]
    rfl

lemma Patch.analytic (p : Patch n) : AnalyticOnNhd ℂ p.f (ball p.center p.radius) :=
  (analytic_iff isOpen_ball).mp p.hol

/-- All the Taylor coefficients vanish, then the identity theorem applies. -/
lemma Patch.real_zero (p : Patch n) {x : RealPoint n}
    (hx : realMap x ∈ ball p.center p.radius) (e : p.f ∘ realMap =ᶠ[𝓝 x] 0) : False := by
  obtain ⟨s, r, hr⟩ := p.analytic _ hx
  have coeff (m : ℕ) (v : Point n) : s m (fun _ => v) = 0 := by
    have d := hr.factorial_smul v m
    rw [derivatives_real isOpen_ball p.analytic m hx e] at d
    simpa [nsmul_eq_mul, Nat.factorial_ne_zero] using d
  apply p.nz
  refine p.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hx ?_
  filter_upwards [Metric.eball_mem_nhds (realMap x) hr.r_pos] with z hz
  have sum := hr.hasSum_sub hz
  simp only [coeff] at sum
  exact sum.unique hasSum_zero

/-- Step 3 for either inclusion. Inside the open ball, a point of the closure
of the zero set is still a zero, by continuity. -/
lemma Patch.nowhere (p : Patch n) {X : Type*} [TopologicalSpace X]
    (e : X → Point n) (he : Continuous e)
    (h : ∀ x, e x ∈ ball p.center p.radius → p.f ∘ e =ᶠ[𝓝 x] 0 → False) :
    IsNowhereDense (e ⁻¹' p.zeros) := by
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro x hx cl
  apply h x hx.1
  filter_upwards [cl, he.continuousAt.eventually (isOpen_ball.mem_nhds hx.1)] with y hy dy
  by_contra hn
  have cy : ContinuousAt (p.f ∘ e) y :=
    (p.analytic (e y) dy).continuousAt.comp he.continuousAt
  obtain ⟨z, ne, hz⟩ := mem_closure_iff_nhds.mp hy _ (cy.eventually_ne hn)
  exact ne hz.2

lemma Patch.complex_nowhere (p : Patch n) : IsNowhereDense p.zeros :=
  p.nowhere id continuous_id fun _ hx h => p.nz
    (p.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hx h)

lemma Patch.real_nowhere (p : Patch n) : IsNowhereDense (realMap ⁻¹' p.zeros) :=
  p.nowhere realMap realMap.continuous fun _ => p.real_zero

/-- Step 4. Baire's theorem for both complete spaces. -/
theorem IsThin.interiors {T : Set (Point n)} (ht : IsThin T) :
    interior T = ∅ ∧ interior (realMap ⁻¹' T) = ∅ ∧ Dense (realMap ⁻¹' T)ᶜ := by
  obtain ⟨S, cs, cov⟩ := ht
  have comp : IsMeagre T := (isMeagre_biUnion cs
    (fun p _ => p.complex_nowhere.isMeagre)).mono fun z hz => by
      obtain ⟨p,hp,hz⟩ := cov z hz
      exact mem_iUnion₂.mpr ⟨p,hp,hz⟩
  have real : IsMeagre (realMap ⁻¹' T) := (isMeagre_biUnion cs
    (fun p _ => p.real_nowhere.isMeagre)).mono fun z hz => by
      obtain ⟨p,hp,hz⟩ := cov _ hz
      exact mem_iUnion₂.mpr ⟨p,hp,hz⟩
  exact ⟨interior_eq_empty_iff_dense_compl.mpr (dense_of_mem_residual comp),
    interior_eq_empty_iff_dense_compl.mpr (dense_of_mem_residual real),
    dense_of_mem_residual real⟩

/-- Step 5, forward direction. In one variable we can use ordinary discs. -/
theorem one_countable (p : Patch 1) : p.zeros.Countable := by
  let v : ℂ → Point 1 := fun z _ => z
  have inv (x : Point 1) : v (x 0) = x := by
    funext j
    rw [Subsingleton.elim j 0]
  have mem (z : ℂ) : v z ∈ ball p.center p.radius ↔ z ∈ ball (p.center 0) p.radius := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← inv p.center]
    exact iff_of_eq (congrArg (· < p.radius) (pi_norm_const (ι := Fin 1) (z - p.center 0)))
  have an : AnalyticOnNhd ℂ (p.f ∘ v) (ball (p.center 0) p.radius) := by
    intro z hz
    exact (p.analytic _ ((mem z).mpr hz)).comp
      (AnalyticAt.pi (f := fun _ : Fin 1 => id) fun _ => analyticAt_id)
  have nz : ¬ EqOn (p.f ∘ v) 0 (ball (p.center 0) p.radius) := by
    intro e
    apply p.nz
    intro x hx
    have h := e ((mem (x 0)).mp (by rwa [inv]))
    simpa [Function.comp_apply, inv] using h
  apply ((countableZeros an nz).image v).mono
  rintro x ⟨hx, ex⟩
  exact ⟨x 0, ⟨(mem _).mp (by rwa [inv]), by rw [Function.comp_apply, inv]; exact ex⟩, inv x⟩

/-- Cut each coordinate hyperplane into a countable union of pieces on balls. -/
theorem coordinate (i : Fin n) {S : Set ℂ} (cs : S.Countable) :
    IsThin ((fun z : Point n => z i) ⁻¹' S) := by
  let P (a : ℂ) (k : ℕ) : Patch n :=
    { center := 0
      radius := k + 2
      pos := by positivity
      f := fun z => z i - a
      hol := (analytic_iff isOpen_ball).mpr fun z _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z).sub
          analyticAt_const
      nz := by
        intro e
        have h0 := e (mem_ball_self (show (0:ℝ) < k + 2 by positivity))
        have : Nonempty (Fin n) := ⟨i⟩
        have hi : (fun _ : Fin n => (1:ℂ)) ∈ ball (0 : Point n) ((k:ℝ)+2) := by
          rw [mem_ball_zero_iff, pi_norm_const, norm_one]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have h1 := e hi
        change 0 - a = 0 at h0
        change 1 - a = 0 at h1
        exact one_ne_zero ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm) }
  refine ⟨⋃ a ∈ S, range (P a), cs.biUnion (fun a _ => countable_range (P a)), fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
  exact ⟨P (z i) k, mem_iUnion₂.mpr ⟨z i, hz, mem_range_self k⟩,
    mem_ball_zero_iff.mpr (show ‖z‖ < (k : ℝ) + 2 by linarith), sub_self _⟩

theorem one_iff (T : Set (Point 1)) : IsThin T ↔ T.Countable := by
  constructor
  · rintro ⟨S, cs, cov⟩
    exact (cs.biUnion (t := fun p _ => p.zeros) fun p _ => one_countable p).mono
      fun z hz => by
        obtain ⟨p,hp,hz⟩ := cov z hz
        exact mem_iUnion₂.mpr ⟨p,hp,hz⟩
  · intro ct
    exact (coordinate (0 : Fin 1) (ct.image (fun z => z 0))).mono
      fun _ hz => mem_image_of_mem _ hz

theorem dense_thin (hn : 0 < n) : ∃ T : Set (Point n), IsThin T ∧ Dense T := by
  obtain ⟨S, cs, ds⟩ := TopologicalSpace.exists_countable_dense ℂ
  let i : Fin n := ⟨0, hn⟩
  exact ⟨_, coordinate i cs, ds.preimage (isOpenMap_eval i)⟩

/-- The full statement. The dense examples use at least one coordinate. -/
theorem certificate (n : ℕ) :
    (∀ T V : Set (Point n), IsThin T → V ⊆ T → IsThin V) ∧
    (∀ (ι : Type) [Countable ι] (T : ι → Set (Point n)), (∀ i, IsThin (T i)) → IsThin (⋃ i, T i)) ∧
    (∀ T : Set (Point n), IsThin T → interior T = ∅ ∧ interior (realMap ⁻¹' T) = ∅ ∧
      Dense (realMap ⁻¹' T)ᶜ) ∧
    (0 < n → ∃ T : Set (Point n), IsThin T ∧ Dense T) ∧
    ∀ T : Set (Point 1), IsThin T ↔ T.Countable :=
  ⟨fun _ _ h => h.mono, fun _ _ _ => thin_iUnion, fun _ h => h.interiors,
    dense_thin, one_iff⟩

end Arche.Lessons.Astra.FldFormulas1.Thin
