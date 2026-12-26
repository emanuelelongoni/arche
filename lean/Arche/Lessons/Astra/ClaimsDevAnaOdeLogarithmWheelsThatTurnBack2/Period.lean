import Arche.Lessons.LinearOde.Floquet
import Arche.Lessons.Positive.Powers

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Period

open Arche.Lessons.LinearOde Exponential Matrix NormedSpace Filter Set
open scoped Matrix.Norms.Operator Topology ComplexConjugate Real
noncomputable section

private lemma eigen {Y : M 2} {z : ℂ} (h : z ∈ spectrum ℂ Y) :
    z^2 - (Y 0 0 + Y 1 1) * z + Y.det = 0 := by
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, Algebra.algebraMap_eq_smul_one, det_fin_two, sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, if_true, Fin.zero_ne_one, if_false, Fin.one_ne_zero] at h
  rw [det_fin_two]
  linear_combination h

lemma data_Y {Y : M 2} (a : 1/2 ∈ spectrum ℂ Y) (b : -1/3 ∈ spectrum ℂ Y) :
    Y.det = -1/6 ∧ Tendsto (fun k : ℕ => Y ^ k) atTop (𝓝 0) := by
  have det : Y.det = -1/6 := by linear_combination 2/5 * eigen a + 3/5 * eigen b
  refine ⟨det, (Arche.Lessons.Positive.Powers.scaling Y).mpr ?_⟩
  intro z hz
  have tr : Y 0 0 + Y 1 1 = 1/6 := by linear_combination -2 * eigen a + 2 * det
  have e : (z-1/2)*(z- -1/3) = 0 := by linear_combination eigen hz + z * tr - det
  rcases mul_eq_zero.mp e with h|h <;> rw [sub_eq_zero.mp h] <;> norm_num

variable {A X : ℝ → M 2} {T : ℝ} (ha : Continuous A) (hT : 0 < T)
    (per : ∀ t, A (t + T) = A t) (zero : X 0 = 1) (dx : ∀ t, HasDerivAt X (A t * X t) t)

include ha per zero dx in
lemma steps (s : ℝ) (k : ℕ) : X (s + k*T) = X s * X T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Floquet.shift ha per zero dx, ih,
      pow_succ, mul_assoc]

include ha hT per zero dx in
lemma decay (pow : Tendsto (fun k : ℕ => X T ^ k) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 0) := by
  have c : Continuous X := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) c.continuousOn
  have lim := (pow.comp (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))).norm.const_mul C
  rw [norm_zero,mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 0] with t ht
  let k := ⌊t/T⌋₊
  let s := t - k*T
  have eq : t = s + k*T := by unfold s; ring
  have hs : s ∈ Icc 0 T := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (by positivity))),?_⟩
    have e := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
    unfold s k
    linarith
  change ‖X t‖ ≤ C * ‖X T ^ k‖
  rw [show X t = X s * X T ^ k from (congrArg X eq).trans (steps ha per zero dx s k)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (b s hs) (norm_nonneg _))

private def act : M 2 →L[ℝ] V 2 →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V 2) (F' := V 2)).toLinearMap.comp
      (mulVecBilin ℝ ℝ))

include ha zero dx in
lemma all_decay (lim : Tendsto X atTop (𝓝 0)) (x : ℝ → V 2)
    (d : ∀ t, HasDerivAt x (A t *ᵥ x t) t) : Tendsto x atTop (𝓝 0) := by
  let y := fun t => X t *ᵥ x 0
  have dy (t) : HasDerivAt y (A t *ᵥ y t) t := by
    have h := (act.hasFDerivAt.comp_hasDerivAt t (dx t)).clm_apply (hasDerivAt_const t (x 0))
    rw [map_zero, add_zero] at h
    unfold y
    rw [mulVec_mulVec]
    exact h
  have e : x = y := by
    ext1 t
    refine sub_eq_zero.mp (Shared.vanish (a := fun t => act (A t)) (act.continuous.comp ha)
      (u := fun t => x t - y t) (fun t => ?_) (s := 0) (by simp [y,zero]) t)
    rw [map_sub]
    exact (d t).sub (dy t)
  have h := ((act.continuous.tendsto 0).comp lim).clm_apply (tendsto_const_nhds (x := x 0))
  rw [map_zero,ContinuousLinearMap.zero_apply] at h
  rw [e]
  exact h
#check NormedSpace.exp_algebraMap
#check Complex.exp_two_pi_mul_I
#check Complex.conjCLE
#check RingHom.map_det
#check Complex.conj_eq_iff_im
#check Complex.conj_eq_iff_im_eq_zero
#check Complex.conj_eq_iff_re
#check Complex.conjAe
#check Complex.conjLIE
