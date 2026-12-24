import Mathlib
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import Arche.Lessons.Contractions.Gronwall
/-! The two facts about linear differential equations that `ana.forms.curvature.proof` uses: a
solution with the value `0` at the start is `0`, and the solutions along the rays from `0` exist on
the whole interval and depend smoothly on the end point. The prose quotes the second one. Here it is
proved: the integral equation is linear in the space of continuous functions on the interval, its
operator is invertible, and the operator depends smoothly on the end point. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace Arche.Lessons.Spacetime.LinearFlow

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev J : Set ℝ := Icc (0 : ℝ) 1
abbrev C (B : Type) [NormedRing B] := C(J, B)

/-- A solution of a linear equation with the value `0` at the start is `0`, by the theorem on
continuous dependence. -/
lemma unique {q f : ℝ → B} (hq : ContinuousOn q J) (hf : ∀ t ∈ J, HasDerivAt f (q t * f t) t)
    (h0 : f 0 = 0) : ∀ t ∈ J, f t = 0 := by
  intro t ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have h := Contractions.Gronwall.dependence (a := 0) (b := 1) (D := univ) (L := M)
    (F := fun p : ℝ × B => q p.1 * p.2) (x := f) (y := fun _ => 0)
    ((hq.comp continuousOn_fst fun (p : ℝ × B) (hp : p ∈ J ×ˢ univ) => hp.1).mul continuousOn_snd)
    (fun s hs p _ r _ => by
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _)))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun s hs => (hf s hs).hasDerivWithinAt)
    (fun s _ => by simpa using hasDerivWithinAt_const s (Icc 0 1) (0 : B)) ht
  simpa [h0] using h

/-- Extension of a function on the interval by constants. -/
def ext (u : C B) (s : ℝ) : B := u (projIcc 0 1 zero_le_one s)
omit [NormedAlgebra ℝ B] [CompleteSpace B] in
lemma ext_cont (u : C B) : Continuous (ext u) := u.continuous.comp continuous_projIcc
omit [NormedAlgebra ℝ B] [CompleteSpace B] in
lemma ext_eq (u : C B) (t : J) : ext u t = u t := by simp [ext]
omit [NormedAlgebra ℝ B] [CompleteSpace B] in
lemma ext_norm (u : C B) (s : ℝ) : ‖ext u s‖ ≤ ‖u‖ := u.norm_coe_le_norm _

/-- Integration from `0`. -/
def int : C B →L[ℝ] C B := LinearMap.mkContinuous
  { toFun u := ⟨fun t => ∫ s in (0 : ℝ)..t, ext u s,
      (intervalIntegral.continuous_primitive (fun _ _ => (ext_cont u).intervalIntegrable _ _) 0).comp
        continuous_subtypeVal⟩
    map_add' u v := by
      ext t
      exact intervalIntegral.integral_add ((ext_cont u).intervalIntegrable _ _)
        ((ext_cont v).intervalIntegrable _ _)
    map_smul' r u := by
      ext t
      exact intervalIntegral.integral_smul r (ext u) } 1 (by
    intro u
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t => ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
      fun s _ => ext_norm u s).trans ?_
    rw [sub_zero, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (norm_nonneg _) t.2.2)

omit [CompleteSpace B] in
lemma int_apply (u : C B) (t : J) : int u t = ∫ s in (0 : ℝ)..t, ext u s := rfl

/-- The operator `u ↦ ∫₀ᵗ c u`. -/
def N : C B →L[ℝ] (C B →L[ℝ] C B) :=
  (ContinuousLinearMap.compL ℝ (C B) (C B) (C B) int).comp (ContinuousLinearMap.mul ℝ (C B))

omit [CompleteSpace B] in
lemma N_apply (c u : C B) : N c u = int (c * u) := rfl

omit [CompleteSpace B] in
lemma power (c u : C B) (k : ℕ) (t : J) :
    ‖((N c) ^ k) u t‖ ≤ (‖c‖ * t) ^ k / k.factorial * ‖u‖ := by
  induction k generalizing t with
  | zero => simpa using u.norm_coe_le_norm t
  | succ k ih =>
    rw [pow_succ', show (N c * (N c) ^ k) u = int (c * ((N c) ^ k) u) from rfl, int_apply]
    have b : ∀ s ∈ Ioc (0 : ℝ) t, ‖ext (c * ((N c) ^ k) u) s‖ ≤
        ‖c‖ ^ (k + 1) / k.factorial * ‖u‖ * s ^ k := by
      intro s hs
      have sJ : s ∈ J := ⟨hs.1.le, hs.2.trans t.2.2⟩
      rw [show ext (c * ((N c) ^ k) u) s = (c * ((N c) ^ k) u) ⟨s, sJ⟩ from ext_eq _ ⟨s, sJ⟩,
        _root_.mul_apply]
      refine (norm_mul_le _ _).trans ((mul_le_mul (c.norm_coe_le_norm _) (ih ⟨s, sJ⟩)
        (norm_nonneg _) (norm_nonneg _)).trans_eq ?_)
      simp only [mul_pow]; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Filter.Eventually.of_forall b) ((by fun_prop : Continuous _).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    simp [mul_pow]; ring

/-- The bounded operators on the space of continuous functions. -/
abbrev Op (B : Type) [NormedRing B] [NormedAlgebra ℝ B] := C B →L[ℝ] C B

lemma unit_of_pow {R : Type*} [Ring R] (x : R) (k : ℕ) (h : IsUnit (1 - x ^ k)) :
    IsUnit (1 - x) := by
  rw [← mul_neg_geom_sum] at h
  have com : Commute (1 - x) (∑ i ∈ Finset.range k, x ^ i) :=
    (Commute.one_left _).sub_left (Commute.sum_right _ _ _ fun i _ => (Commute.refl _).pow_right i)
  exact (com.isUnit_mul_iff.mp h).1

/-- The operator `1 + N c` is invertible, because a power of `N c` has norm less than one. -/
lemma isUnit (c : C B) : IsUnit (1 + N c) := by
  have small : Tendsto (fun k : ℕ => ‖-c‖ ^ k / k.factorial) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop ‖-c‖
  obtain ⟨k, hk⟩ := (small.eventually (gt_mem_nhds one_pos)).exists
  have bound : ‖(N (-c) ^ k : Op B)‖ < 1 := by
    refine lt_of_le_of_lt ?_ hk
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    refine (power (-c) u k t).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := t.2.1
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg _) t.2.2) _) (by positivity)
  have h : IsUnit (1 - (N (-c) ^ k : Op B)) := isUnit_one_sub_of_norm_lt_one (R := Op B) bound
  have := unit_of_pow (R := Op B) (N (-c)) k h
  rwa [map_neg, sub_neg_eq_add] at this

/-- The solution of the integral equation. -/
def Z (c : C B) : C B := Ring.inverse (1 + N c) 1

lemma Z_eq (c : C B) : Z c + int (c * Z c) = 1 := by
  have h := congrArg (fun T : C B →L[ℝ] C B => T 1) (Ring.mul_inverse_cancel _ (isUnit c))
  exact h

lemma inverse_smooth (T : Op B) (h : IsUnit T) :
    ContDiffAt ℝ ∞ (Ring.inverse : Op B → Op B) T := by
  obtain ⟨v, rfl⟩ := h
  exact contDiffAt_ringInverse (R := Op B) ℝ v

lemma Z_smooth : ContDiff ℝ ∞ (Z : C B → C B) := by
  refine contDiff_iff_contDiffAt.mpr fun c => ?_
  have n : ContDiff ℝ ∞ (fun c : C B => (N c : Op B)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C B) (F := Op B) N
  have k : ContDiffAt ℝ ∞ (fun c : C B => (1 : Op B) + N c) c :=
    contDiffAt_const.add n.contDiffAt
  have h : ContDiffAt ℝ ∞ (fun c : C B => Ring.inverse ((1 : Op B) + N c)) c :=
    ContDiffAt.comp (g := (Ring.inverse : Op B → Op B)) c (inverse_smooth _ (isUnit c)) k
  exact h.clm_apply contDiffAt_const

/-- The ray to `x`, together with `x`. -/
def ray : E →L[ℝ] C(J, E × E) := LinearMap.mkContinuous
  { toFun x := ⟨fun t => ((t : ℝ) • x, x), by fun_prop⟩
    map_add' x y := by ext t <;> simp
    map_smul' r x := by ext t <;> simp [smul_comm (t : ℝ) r] } 1 (by
    intro x
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t => ?_
    refine max_le ?_ le_rfl
    change ‖(t : ℝ) • x‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2)

variable {U : Set E}

/-- The solutions of `Y' = -a(τx, x) Y`, `Y(0) = 1` along the rays, and their smooth dependence. -/
theorem rays (ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U) (a : E × E → B)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ univ)) :
    ∃ Y : E → ℝ → B, (∀ x ∈ U, Y x 0 = 1 ∧
      ∀ t ∈ J, HasDerivAt (Y x) (-a (t • x, x) * Y x t) t) ∧ ContDiffOn ℝ ∞ (fun x => Y x 1) U := by
  let c : E → C B := fun x => ContinuousMap.mkD (fun t : J => a (ray x t)) 0
  have mem (x : E) (hx : x ∈ U) (t : J) : ray x t ∈ U ×ˢ (univ : Set E) :=
    ⟨star x hx t t.2, mem_univ _⟩
  have open' : IsOpen (U ×ˢ (univ : Set E)) := ho.prod isOpen_univ
  have cval (x : E) (hx : x ∈ U) (t : J) : c x t = a ((t : ℝ) • x, x) :=
    ContinuousMap.mkD_apply_of_continuous
      (ha.continuousOn.comp_continuous (ray x).continuous (mem x hx))
  have csmooth (x : E) (hx : x ∈ U) : ContDiffAt ℝ ∞ c x :=
    ContDiffAt.comp (f := fun x => ray x) x
      (ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) ⊤ open' ha (mem x hx) 0)
      (ContinuousLinearMap.contDiff (ray (E := E))).contDiffAt
  let Y : E → ℝ → B := fun x t => 1 - ∫ s in (0 : ℝ)..t, ext (c x * Z (c x)) s
  have same (x : E) (t : J) : Y x t = Z (c x) t := by
    have h := congrArg (fun u : C B => u t) (Z_eq (c x))
    simp only [_root_.add_apply, _root_.one_apply, int_apply] at h
    exact (eq_sub_of_add_eq h).symm
  refine ⟨Y, fun x hx => ⟨by simp [Y], fun t ht => ?_⟩, fun x hx => ?_⟩
  · have h := ((ext_cont (c x * Z (c x))).integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub (1 : B)
    refine h.congr_deriv ?_
    rw [show ext (c x * Z (c x)) t = (c x * Z (c x)) ⟨t, ht⟩ from ext_eq _ ⟨t, ht⟩,
      _root_.mul_apply, cval x hx, neg_mul, same x ⟨t, ht⟩]
  · refine ContDiffAt.contDiffWithinAt ?_
    have e : (fun x => Y x 1) = fun x => ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : J) (Z (c x)) :=
      funext fun x => same x ⟨1, zero_le_one, le_rfl⟩
    rw [e]
    exact (ContinuousLinearMap.contDiff _).contDiffAt.comp x
      (Z_smooth.contDiffAt.comp x (csmooth x hx))

end Arche.Lessons.Spacetime.LinearFlow
