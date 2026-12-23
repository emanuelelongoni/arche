import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
The virial theorem: for a potential that is homogeneous of degree `k`, the average of `2K - kV`
along a motion tends to zero.
-/

open Set Filter Topology MeasureTheory

namespace Arche.Lessons.Mechanics.Virial

variable {n : ℕ} {m : Fin n → ℝ} {U : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} {k : ℝ}
  {q v : ℝ → Fin n → ℝ}

/-- The partial derivative `∂V/∂q_j`. -/
noncomputable def partialD (V : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  fderiv ℝ V x (Pi.single j 1)

/-- The kinetic energy for the velocity `v`. -/
noncomputable def kinetic (m v : Fin n → ℝ) : ℝ := 1 / 2 * ∑ j, m j * v j ^ 2

/-- Position times momentum. -/
def G (m : Fin n → ℝ) (q v : Fin n → ℝ) : ℝ := ∑ j, m j * q j * v j

/-- `q` is a motion on `[0, ∞)` with the velocity `v`: `m_j q_j'' = -∂V/∂q_j(q)`. -/
structure Motion (m : Fin n → ℝ) (U : Set (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ)
    (q v : ℝ → Fin n → ℝ) : Prop where
  mem : ∀ t ∈ Ici (0 : ℝ), q t ∈ U
  dq : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (v t) (Ici 0) t
  dv : ∀ t ∈ Ici (0 : ℝ), ∃ a : Fin n → ℝ, HasDerivWithinAt v a (Ici 0) t ∧
    ∀ j, m j * a j = -partialD V (q t) j

lemma fderiv_eq_sum (V : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    fderiv ℝ V x y = ∑ j, y j * partialD V x j := by
  conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
  simp [partialD]

/-- Euler's identity: differentiate `V(sq) = s^k V(q)` at `s = 1`. -/
lemma euler (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    (hom : ∀ s : ℝ, 0 < s → ∀ x ∈ U, V (s • x) = s ^ k * V x) {x : Fin n → ℝ} (hx : x ∈ U) :
    ∑ j, x j * partialD V x j = k * V x := by
  have dV : HasFDerivAt V (fderiv ℝ V x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((hV.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have line : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have d1 : HasDerivAt (fun s : ℝ => V (s • x)) (fderiv ℝ V x x) 1 := dV.comp_hasDerivAt 1 line
  have d2 : HasDerivAt (fun s : ℝ => s ^ k * V x) (k * V x) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := k) (Or.inl one_ne_zero)).mul_const (V x)
  have same : (fun s : ℝ => V (s • x)) =ᶠ[𝓝 1] fun s => s ^ k * V x := by
    filter_upwards [lt_mem_nhds one_pos] with s hs using hom s hs x hx
  rw [← fderiv_eq_sum]
  exact d1.unique (d2.congr_of_eventuallyEq same)

section
variable (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (h : Motion m U V q v)
include h

lemma Motion.deriv_q {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (j : Fin n) :
    HasDerivWithinAt (fun s => q s j) (v t j) (Ici 0) t := hasDerivWithinAt_pi.mp (h.dq t ht) j

lemma Motion.cont_v : ContinuousOn v (Ici 0) := fun t ht =>
  (h.dv t ht).choose_spec.1.continuousWithinAt

lemma Motion.cont_kinetic : ContinuousOn (fun t => kinetic m (v t)) (Ici 0) := by
  have c := continuousOn_pi.mp h.cont_v
  unfold kinetic
  fun_prop

include hU hV

/-- Step 1: `G' = 2K - kV`. -/
lemma Motion.deriv_G (hom : ∀ s : ℝ, 0 < s → ∀ x ∈ U, V (s • x) = s ^ k * V x) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun s => G m (q s) (v s))
      (2 * kinetic m (v t) - k * V (q t)) (Ici 0) t := by
  obtain ⟨a, da, eq⟩ := h.dv t ht
  have d : HasDerivWithinAt (fun s => G m (q s) (v s))
      (∑ j, (m j * v t j * v t j + m j * q t j * a j)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun j _ =>
      ((h.deriv_q ht j).const_mul (m j)).mul (hasDerivWithinAt_pi.mp da j)
  refine d.congr_deriv ?_
  rw [← euler hU hV hom (h.mem t ht), kinetic, Finset.sum_add_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by linear_combination q t j * eq j

/-- The energy `E = K + V` is constant. -/
lemma Motion.energy {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    kinetic m (v t) + V (q t) = kinetic m (v 0) + V (q 0) := by
  have d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => kinetic m (v s) + V (q s)) 0 (Ici 0) t := by
    intro t ht
    obtain ⟨a, da, eq⟩ := h.dv t ht
    have dV := ((hV.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (h.mem t ht))).hasFDerivAt.comp_hasDerivWithinAt t (h.dq t ht)
    have dK : HasDerivWithinAt (fun s => kinetic m (v s))
        (1 / 2 * ∑ j, m j * (2 * v t j * a j)) (Ici 0) t := by
      refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum fun j _ => ?_)
      have := ((hasDerivWithinAt_pi.mp da j).pow 2).const_mul (m j)
      simpa using this
    refine (dK.add dV).congr_deriv ?_
    rw [fderiv_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by linear_combination v t j * eq j
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (by simp)
    self_mem_Ici ht
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end

/-- The average over `[0, T]`. -/
noncomputable def average (f : ℝ → ℝ) (T : ℝ) : ℝ := 1 / T * ∫ t in (0 : ℝ)..T, f t

/-- geo.mechanics.virial.proof. If `G(T)/T → 0`, the average of `2K - kV` tends to 0; for `k ≠ -2`
the averages of `K` and `V` tend to `kE/(k+2)` and `2E/(k+2)`. The assumption holds if `q` and `q'`
stay bounded. -/
theorem virial (hm : ∀ j, 0 < m j) (hU : IsOpen U) (_h0 : (0 : Fin n → ℝ) ∉ U)
    (_cone : ∀ s : ℝ, 0 < s → ∀ x ∈ U, s • x ∈ U) (hV : ContDiffOn ℝ 1 V U)
    (hom : ∀ s : ℝ, 0 < s → ∀ x ∈ U, V (s • x) = s ^ k * V x) (h : Motion m U V q v) :
    (Tendsto (fun T => G m (q T) (v T) / T) atTop (𝓝 0) →
      Tendsto (average fun t => 2 * kinetic m (v t) - k * V (q t)) atTop (𝓝 0) ∧
      ∀ E, (∀ t ∈ Ici (0 : ℝ), E = kinetic m (v t) + V (q t)) → k ≠ -2 →
        Tendsto (average fun t => kinetic m (v t)) atTop (𝓝 (k * E / (k + 2))) ∧
        Tendsto (average fun t => V (q t)) atTop (𝓝 (2 * E / (k + 2)))) ∧
    (∃ E, ∀ t ∈ Ici (0 : ℝ), E = kinetic m (v t) + V (q t)) ∧
    ((∃ C, ∀ t ∈ Ici (0 : ℝ), ‖q t‖ ≤ C ∧ ‖v t‖ ≤ C) →
      Tendsto (fun T => G m (q T) (v T) / T) atTop (𝓝 0)) := by
  have cK := h.cont_kinetic
  have cV : ContinuousOn (fun t => V (q t)) (Ici 0) :=
    hV.continuousOn.comp (fun t ht => (h.dq t ht).continuousWithinAt) h.mem
  have integrable : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ∀ T, 0 < T →
      IntervalIntegrable f volume 0 T := fun cf T hT =>
    (cf.mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  refine ⟨fun growth => ?_, ⟨_, fun t ht => (h.energy hU hV ht).symm⟩, ?_⟩
  · -- the average of the derivative of `G`
    have avg : Tendsto (average fun t => 2 * kinetic m (v t) - k * V (q t)) atTop (𝓝 0) := by
      have lim : Tendsto (fun T => G m (q T) (v T) / T - G m (q 0) (v 0) / T) atTop (𝓝 0) := by
        simpa using growth.sub (tendsto_const_nhds.div_atTop tendsto_id)
      refine lim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      have ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le
        (f := fun t => G m (q t) (v t)) (f' := fun t => 2 * kinetic m (v t) - k * V (q t))
        (fun t ht => ((h.deriv_G hU hV hom ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
        (fun t ht => (h.deriv_G hU hV hom ht.1.le).mono
          (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht.1.le)))
        (integrable ((cK.const_mul 2).sub (cV.const_mul k)) T hT)
      rw [average, ftc]
      ring
    refine ⟨avg, fun E hE hk => ?_⟩
    have hk' : k + 2 ≠ 0 := fun e => hk (by linarith)
    -- `2K - kV = (k + 2)K - kE`
    have avgK : Tendsto (average fun t => kinetic m (v t)) atTop (𝓝 (k * E / (k + 2))) := by
      have lim : Tendsto (fun T => (average (fun t => 2 * kinetic m (v t) - k * V (q t)) T
          + k * E) / (k + 2)) atTop (𝓝 (k * E / (k + 2))) := by
        simpa using (avg.add_const (k * E)).div_const (k + 2)
      refine lim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      have e : ∫ t in (0 : ℝ)..T, (2 * kinetic m (v t) - k * V (q t)) =
          ∫ t in (0 : ℝ)..T, ((k + 2) * kinetic m (v t) - k * E) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hT.le] at ht
        simp only [hE t ht.1]
        ring
      rw [average, average, e, intervalIntegral.integral_sub
        ((integrable cK T hT).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      field_simp
      ring
    refine ⟨avgK, ?_⟩
    have lim : Tendsto (fun T => E - average (fun t => kinetic m (v t)) T) atTop
        (𝓝 (2 * E / (k + 2))) := by
      convert avgK.const_sub E using 2
      field_simp
      ring
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have e : ∫ t in (0 : ℝ)..T, V (q t) = ∫ t in (0 : ℝ)..T, (E - kinetic m (v t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT.le] at ht
      simp only [hE t ht.1]
      ring
    rw [average, average, e, intervalIntegral.integral_sub intervalIntegrable_const
      (integrable cK T hT), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp
  · rintro ⟨C, hC⟩
    have bound : ∀ t ∈ Ici (0 : ℝ), ‖G m (q t) (v t)‖ ≤ ∑ j, m j * C * C := by
      intro t ht
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hm j).le]
      have a := (norm_le_pi_norm (q t) j).trans (hC t ht).1
      have b := (norm_le_pi_norm (v t) j).trans (hC t ht).2
      have := (hm j).le
      have := (norm_nonneg _).trans a
      gcongr
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun T : ℝ => (∑ j, m j * C * C) / T) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_div, Real.norm_of_nonneg hT.le]
    gcongr
    exact bound T hT.le

end Arche.Lessons.Mechanics.Virial
