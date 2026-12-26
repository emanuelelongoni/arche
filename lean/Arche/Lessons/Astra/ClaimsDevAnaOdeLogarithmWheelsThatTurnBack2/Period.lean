import Arche.Lessons.LinearOde.Floquet
import Arche.Lessons.Positive.Powers

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Period

open Arche.Lessons.LinearOde Exponential Matrix NormedSpace Filter Set
open scoped Matrix.Norms.Operator Topology ComplexConjugate Real
noncomputable section

private lemma eigen {Y : M 2} {z : ℂ} (h : z ∈ spectrum ℂ Y) :
    z^2 - (Y 0 0 + Y 1 1) * z + Y.det = 0 := by
  simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one, det_fin_two] at h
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
      (u := fun t => x t - y t) (fun t => ?_) (s := 0) (by simp only [y,zero,one_mulVec,sub_self]) t)
    rw [map_sub]
    exact (d t).sub (dy t)
  have c : Continuous fun Y => act Y (x 0) := act.continuous.clm_apply continuous_const
  have h := (c.tendsto 0).comp lim
  rw [map_zero] at h
  rw [e]
  exact h

include ha zero dx in
lemma nonreal (hdet : (X T).det = -1/6) : ∃ t i j, (A t i j).im ≠ 0 := by
  by_contra! real
  let J : M 2 →+* M 2 := (starRingEnd ℂ).mapMatrix
  let L : M 2 →L[ℝ] M 2 :=
    (Complex.conjCLE.toLinearEquiv.toLinearMap.mapMatrix : M 2 →ₗ[ℝ] M 2).toContinuousLinearMap
  have aj (t) : J (A t) = A t := by
    ext i j : 2
    exact Complex.conj_eq_iff_im.mpr (real t i j)
  have e (t) : J (X t) = X t := by
    refine Floquet.unique ha (X := fun s => J (X s)) (fun s => ?_) dx (by simp [zero]) t
    have d : HasDerivAt (fun s => J (X s)) (J (A s * X s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (dx s)
    rwa [map_mul,aj] at d
  have eq (t) : ((X t).det.re : ℂ) = (X t).det := by
    apply Complex.conj_eq_iff_re.mp
    rw [RingHom.map_det]
    exact congrArg Matrix.det (e t)
  have c : Continuous X := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have conn := isPreconnected_range c.matrix_det.re
  have l : (X T).det.re ∈ Set.range (fun t => (X t).det.re) := ⟨T,rfl⟩
  have r : (X 0).det.re ∈ Set.range (fun t => (X t).det.re) := ⟨0,rfl⟩
  obtain ⟨s,hs⟩ := conn.Icc_subset l r (show (0 : ℝ) ∈ Icc _ _ by
    rw [hdet,zero,det_one]
    norm_num [Set.mem_Icc,Complex.div_re])
  have h := eq s
  change (X s).det.re = 0 at hs
  rw [hs,Complex.ofReal_zero] at h
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (Floquet.invertible ha zero dx s))) h.symm

include hT in
lemma logs (Y : M 2) (hy : IsUnit Y) :
    ∃ B C : M 2, B ≠ C ∧ exp (T • B) = Y ∧ exp (T • C) = Y := by
  obtain ⟨D,hD⟩ := MatrixLogarithm.matrix_logarithm hy
  let z : ℂ := 2 * π * Complex.I
  let Z := algebraMap ℂ (M 2) z
  have e : exp Z = 1 := by
    have c : Continuous (algebraMap ℂ (M 2)) := by
      change Continuous (fun x => algebraMap ℂ (M 2) x)
      simp only [Algebra.algebraMap_eq_smul_one]; fun_prop
    rw [show exp Z = _ from (map_exp (algebraMap ℂ (M 2)) c z).symm,
      ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I, map_one]
  have nz : Z ≠ 0 := by
    apply (map_ne_zero_iff _ (algebraMap ℂ (M 2)).injective).mpr
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨T⁻¹ • D,T⁻¹ • (D+Z),?_,?_,?_⟩
  · intro he
    have := congrArg (T • ·) he
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hT.ne',one_smul,one_smul] at this
    exact nz (add_left_cancel (this.symm.trans (add_zero D).symm))
  · rwa [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    refine (addition D Z (Algebra.commutes z D).symm).trans ?_
    change exp D * exp Z = Y
    rw [e, mul_one,hD]

include ha hT per zero dx in
theorem certificate (a : 1/2 ∈ spectrum ℂ (X T)) (b : -1/3 ∈ spectrum ℂ (X T)) :
    X (5*T) = X T ^ 5 ∧
    (∀ k : ℕ, X (k*T) = X T ^ k) ∧
    Tendsto (fun k : ℕ => X T ^ k) atTop (𝓝 0) ∧
    (∀ x : ℝ → V 2, (∀ t, HasDerivAt x (A t *ᵥ x t) t) → Tendsto x atTop (𝓝 0)) ∧
    (∃ B C : M 2, B ≠ C ∧ exp (T • B) = X T ∧ exp (T • C) = X T) ∧
    (X T).det = -1/6 ∧ ∃ t i j, (A t i j).im ≠ 0 := by
  obtain ⟨det,pow⟩ := data_Y a b
  have h (k : ℕ) : X (k*T) = X T ^ k := by simpa [zero] using steps ha per zero dx 0 k
  exact ⟨by simpa using h 5, h, pow, all_decay ha zero dx (decay ha hT per zero dx pow),
    logs hT _ (Floquet.invertible ha zero dx T),det,nonreal ha zero dx det⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Period
