import Arche.Lessons.OperatorSemigroups.Semigroup
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! `ana.semigroups.ergodic.proof`: time means of a contraction semigroup in a Hilbert space. -/

open Filter Topology Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.Ergodic
open Basic Arche.Lessons.OperatorSemigroups.Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] (S : ContractionSemigroup 𝕜 H)

/-- `F = {x : T t x = x for all t ≥ 0}`. -/
def fixed : Submodule 𝕜 H where
  carrier := {x | ∀ t : ℝ, 0 ≤ t → S.T t x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy t ht => by rw [map_add, hx t ht, hy t ht]
  smul_mem' := fun c x hx t ht => by rw [map_smul, hx t ht]

lemma mem_fixed {x : H} : x ∈ fixed S ↔ ∀ t : ℝ, 0 ≤ t → S.T t x = x := Iff.rfl

/-- `F = {x ∈ D(A) : A x = 0}`. -/
lemma mem_fixed_iff (x : H) :
    x ∈ fixed S ↔ ∃ h : x ∈ (generator S).domain, generator S ⟨x, h⟩ = 0 := by
  constructor
  · intro hx
    have : HasGen S x 0 := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hx t (le_of_lt ht), sub_self, smul_zero]
    exact ⟨⟨0, this⟩, (generator_spec S _).unique this⟩
  · rintro ⟨h, e⟩ t ht
    have k := generator_spec S ⟨x, h⟩
    rw [e] at k
    have := sub_eq_integ k ht
    rw [map_zero] at this
    exact sub_eq_zero.1 this

/-- Step 1: for a contraction, `C x = x` implies `C* x = x`. -/
lemma adjoint_fixed {C : H →L[𝕜] H} (hC : ‖C‖ ≤ 1) {x : H} (h : C x = x) :
    ContinuousLinearMap.adjoint C x = x := by
  set D := ContinuousLinearMap.adjoint C
  have n : ‖D x‖ ≤ ‖x‖ := by
    simpa using D.le_of_opNorm_le (c := 1) (by rw [LinearIsometryEquiv.norm_map]; exact hC) x
  have e := @norm_sub_sq 𝕜 _ _ _ _ (D x) x
  rw [ContinuousLinearMap.adjoint_inner_left, h, inner_self_eq_norm_sq] at e
  have : ‖D x - x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (D x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm this (sq_nonneg _))))

lemma adjoint_fixed_iff {C : H →L[𝕜] H} (hC : ‖C‖ ≤ 1) (x : H) :
    ContinuousLinearMap.adjoint C x = x ↔ C x = x := by
  refine ⟨fun h => ?_, adjoint_fixed hC⟩
  have := adjoint_fixed (C := ContinuousLinearMap.adjoint C)
    (by rw [LinearIsometryEquiv.norm_map]; exact hC) h
  rwa [ContinuousLinearMap.adjoint_adjoint] at this

/-- The span of all `T r y - y`. -/
def diffs : Submodule 𝕜 H :=
  Submodule.span 𝕜 {z | ∃ (r : ℝ) (y : H), 0 ≤ r ∧ z = S.T r y - y}

/-- The complement of the differences is `F`. -/
lemma diffs_orthogonal : (diffs S)ᗮ = fixed S := by
  ext x
  have key (r : ℝ) (hr : 0 ≤ r) :
      (∀ y, inner 𝕜 (S.T r y - y) x = 0) ↔ S.T r x = x := by
    rw [← adjoint_fixed_iff (norm_T S hr) x]
    have e (y : H) : inner 𝕜 (S.T r y - y) x =
        inner 𝕜 y (ContinuousLinearMap.adjoint (S.T r) x - x) := by
      rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [e]
    exact ⟨fun h => sub_eq_zero.1 (inner_self_eq_zero.1 (h _)), fun h y => by simp [h]⟩
  rw [Submodule.mem_orthogonal, mem_fixed]
  constructor
  · intro h r hr
    exact (key r hr).1 fun y => h _ (Submodule.subset_span ⟨r, y, hr, rfl⟩)
  · intro h z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨r, y, hr, rfl⟩ := hz; exact (key r hr).2 (h r hr) y
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

instance : CompleteSpace (fixed S) := by
  have : IsClosed (fixed S : Set H) := by
    rw [← diffs_orthogonal]; exact Submodule.isClosed_orthogonal _
  exact this.completeSpace_coe

/-- Step 2: the complement of `F` is the closure of the differences. -/
lemma fixed_orthogonal : (fixed S)ᗮ = (diffs S).topologicalClosure := by
  rw [← diffs_orthogonal, Submodule.orthogonal_orthogonal_eq_closure]

/-- `M_t x`, the time mean. -/
def mean (t : ℝ) (x : H) : H := t⁻¹ • integ S t x

lemma norm_mean {t : ℝ} (ht : 0 < t) (x : H) : ‖mean S t x‖ ≤ ‖x‖ := by
  rw [mean, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
  exact norm_integ_le S ht.le x

lemma mean_fixed {x : H} (hx : x ∈ fixed S) {t : ℝ} (ht : 0 < t) : mean S t x = x := by
  have : integ S t x = t • x := by
    rw [integ_eq S ht.le, intervalIntegral.integral_congr (g := fun _ => x) fun s hs => ?_]
    · simp
    · rw [uIcc_of_le ht.le] at hs; exact hx s hs.1
  rw [mean, this, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- `‖M_t (T r y - y)‖ ≤ 2 r ‖y‖ / t`. -/
lemma norm_mean_diff {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (y : H) :
    ‖mean S t (S.T r y - y)‖ ≤ t⁻¹ * (2 * r * ‖y‖) := by
  have c : integ S t (S.T r y) = S.T r (integ S t y) := by
    rw [integ_apply, integ_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((orb_continuous S y).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ => T_comm S (le_max_right _ _) hr y
  have e : integ S t (S.T r y - y) = S.T t (integ S r y) - integ S r y := by
    rw [map_sub, c, T_integ S hr ht.le, T_integ S ht.le hr, add_comm r t]; abel
  rw [mean, e, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  linarith [S.contr ht.le (integ S r y), norm_integ_le S hr y]

/-- On the closure of the differences the means tend to zero. -/
lemma mean_tendsto_zero {x : H} (hx : x ∈ (diffs S).topologicalClosure) :
    Tendsto (fun t => mean S t x) atTop (𝓝 0) := by
  have span {z : H} (hz : z ∈ diffs S) : Tendsto (fun t => mean S t z) atTop (𝓝 0) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, y, hr, rfl⟩ := hz
      refine squeeze_zero_norm' (a := fun t => t⁻¹ * (2 * r * ‖y‖)) ?_
        (by simpa using tendsto_inv_atTop_zero.mul_const (2 * r * ‖y‖))
      filter_upwards [eventually_gt_atTop 0] with t ht using norm_mean_diff S hr ht y
    | zero => simp [mean]
    | add a b _ _ ha hb => simpa [mean, smul_add] using ha.add hb
    | smul c a _ ha => simpa [mean, smul_comm c] using ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, d⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (span hz) (ε / 2) (by positivity),
    eventually_gt_atTop 0] with t h1 ht
  rw [dist_zero_right] at h1 ⊢
  have h2 := norm_mean S ht (x - z)
  rw [dist_eq_norm] at d
  have e : mean S t x = mean S t (x - z) + mean S t z := by
    simp only [mean]; rw [← smul_add, ← map_add, sub_add_cancel]
  rw [e]
  linarith [norm_add_le (mean S t (x - z)) (mean S t z)]

/-- `ana.semigroups.ergodic.proof`. `F` is the kernel of the generator, and the time means converge
to the orthogonal projection to `F`. -/
theorem ergodic :
    (∀ x, x ∈ fixed S ↔ ∃ h : x ∈ (generator S).domain, generator S ⟨x, h⟩ = 0) ∧
    ∀ x : H, Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, S.T s x) atTop
      (𝓝 ((fixed S).starProjection x)) := by
  refine ⟨mem_fixed_iff S, fun x => ?_⟩
  set p := (fixed S).starProjection x
  have hp : p ∈ fixed S := Submodule.starProjection_apply_mem _ x
  have hq : x - p ∈ (diffs S).topologicalClosure := by
    rw [← fixed_orthogonal]; exact Submodule.sub_starProjection_mem_orthogonal x
  have h := (mean_tendsto_zero S hq).const_add p
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← integ_eq S ht.le]
  nth_rewrite 1 [← mean_fixed S hp ht]
  simp only [mean]
  rw [← smul_add, ← map_add, add_sub_cancel]

end Arche.Lessons.OperatorSemigroups.Ergodic
