import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

open Set Metric Filter Topology
open scoped Pointwise
namespace Arche.Lessons.ConvexBodies.Distance

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The product `‖T‖ ‖T⁻¹‖` for a linear bijection `T`. In finite dimension every linear bijection
is continuous in both directions, so these are all linear bijections. -/
noncomputable def distortion (T : X ≃L[ℝ] Y) : ℝ := ‖(T : X →L[ℝ] Y)‖ * ‖(T.symm : Y →L[ℝ] X)‖

/-- geo.convex-bodies.distance. The Banach–Mazur distance. -/
noncomputable def d (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : ℝ := ⨅ T : X ≃L[ℝ] Y, distortion T

lemma distortion_nonneg (T : X ≃L[ℝ] Y) : 0 ≤ distortion T := by
  unfold distortion
  positivity

lemma bounded : BddBelow (range (distortion : (X ≃L[ℝ] Y) → ℝ)) :=
  ⟨0, by rintro _ ⟨T, rfl⟩; exact distortion_nonneg T⟩

lemma d_le (T : X ≃L[ℝ] Y) : d X Y ≤ distortion T := ciInf_le bounded T

/-! Step 1. -/

lemma bounds_of_norms (T : X ≃L[ℝ] Y) {c : ℝ} (hc : 0 < c) (h1 : ‖(T : X →L[ℝ] Y)‖ ≤ 1)
    (h2 : ‖(T.symm : Y →L[ℝ] X)‖ ≤ c) (x : X) : 1 / c * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ ‖x‖ := by
  constructor
  · have h : ‖x‖ ≤ c * ‖T x‖ := by
      simpa using (T.symm : Y →L[ℝ] X).le_of_opNorm_le h2 (T x)
    rw [one_div, inv_mul_le_iff₀ hc]
    exact h
  · simpa using (T : X →L[ℝ] Y).le_of_opNorm_le h1 x

lemma bijection_of_bounds [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (e : Module.finrank ℝ X = Module.finrank ℝ Y) (T : X →ₗ[ℝ] Y) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, 1 / c * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ ‖x‖) :
    ∃ S : X ≃L[ℝ] Y, (∀ x, S x = T x) ∧ ‖(S : X →L[ℝ] Y)‖ ≤ 1 ∧
      ‖(S.symm : Y →L[ℝ] X)‖ ≤ c ∧ distortion S ≤ c := by
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    have := (h x).1
    rw [hx, norm_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this (by positivity))
  let S : X ≃L[ℝ] Y := (T.linearEquivOfInjective inj e).toContinuousLinearEquiv
  have hS (x : X) : S x = T x := rfl
  have n1 : ‖(S : X →L[ℝ] Y)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (h x).2
  have n2 : ‖(S.symm : Y →L[ℝ] X)‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun y => ?_
    have := (h (S.symm y)).1
    rw [← hS, S.apply_symm_apply, one_div, inv_mul_le_iff₀ hc] at this
    exact this
  refine ⟨S, hS, n1, n2, ?_⟩
  calc distortion S ≤ 1 * c := mul_le_mul n1 n2 (norm_nonneg _) zero_le_one
    _ = c := one_mul c

/-! Step 2. -/

lemma one_le_distortion [Nontrivial X] (T : X ≃L[ℝ] Y) : 1 ≤ distortion T := by
  have h : ((T.symm : Y →L[ℝ] X).comp (T : X →L[ℝ] Y)) = ContinuousLinearMap.id ℝ X := by
    ext x
    simp
  calc (1 : ℝ) = ‖(T.symm : Y →L[ℝ] X).comp (T : X →L[ℝ] Y)‖ := by
        rw [h, ContinuousLinearMap.norm_id]
    _ ≤ ‖(T.symm : Y →L[ℝ] X)‖ * ‖(T : X →L[ℝ] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = distortion T := mul_comm _ _

lemma norm_pos_of_equiv [Nontrivial X] (T : X ≃L[ℝ] Y) : 0 < ‖(T : X →L[ℝ] Y)‖ := by
  by_contra! h
  have := one_le_distortion T
  rw [distortion, le_antisymm h (norm_nonneg _), zero_mul] at this
  norm_num at this

/-- A bijection can be multiplied by a number so that its norm is `1`. -/
lemma normalise [Nontrivial X] (T : X ≃L[ℝ] Y) : ∃ S : X ≃L[ℝ] Y,
    ‖(S : X →L[ℝ] Y)‖ = 1 ∧ ‖(S.symm : Y →L[ℝ] X)‖ = distortion T := by
  have hp := norm_pos_of_equiv T
  set a := ‖(T : X →L[ℝ] Y)‖ with ha
  let u : ℝˣ := Units.mk0 a⁻¹ (inv_ne_zero hp.ne')
  let S : X ≃L[ℝ] Y := T.trans (ContinuousLinearEquiv.smulLeft u)
  have h1 : (S : X →L[ℝ] Y) = a⁻¹ • (T : X →L[ℝ] Y) := by ext x; rfl
  have h2 : (S.symm : Y →L[ℝ] X) = a • (T.symm : Y →L[ℝ] X) := by
    ext y
    apply S.injective
    simp [S, u, Units.smul_def, smul_smul, hp.ne']
  refine ⟨S, ?_, ?_⟩
  · rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← ha, inv_mul_cancel₀ hp.ne']
  · rw [h2, norm_smul, Real.norm_of_nonneg hp.le, distortion]

lemma attained [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial X]
    (e : Module.finrank ℝ X = Module.finrank ℝ Y) :
    1 ≤ d X Y ∧ ∃ T : X ≃L[ℝ] Y, distortion T = d X Y ∧
      ∀ x, 1 / d X Y * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ ‖x‖ := by
  have : Nonempty (X ≃L[ℝ] Y) := ⟨ContinuousLinearEquiv.ofFinrankEq e⟩
  have hd : 1 ≤ d X Y := le_ciInf one_le_distortion
  refine ⟨hd, ?_⟩
  -- a minimising sequence, normalised
  have seq (k : ℕ) : ∃ T : X ≃L[ℝ] Y, ‖(T : X →L[ℝ] Y)‖ = 1 ∧
      ‖(T.symm : Y →L[ℝ] X)‖ ≤ d X Y + 1 / ((k : ℝ) + 1) := by
    obtain ⟨T, hT⟩ := exists_lt_of_ciInf_lt
      (show d X Y < d X Y + 1 / ((k : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    obtain ⟨S, h1, h2⟩ := normalise T
    exact ⟨S, h1, h2 ▸ hT.le⟩
  choose T h1 h2 using seq
  have : ProperSpace (X →L[ℝ] Y) := FiniteDimensional.proper ℝ _
  -- a convergent subsequence
  obtain ⟨S, _, φ, hφ, lim⟩ := (isCompact_closedBall (0 : X →L[ℝ] Y) 1).tendsto_subseq
    (x := fun k => (T k : X →L[ℝ] Y)) fun k => by simp [h1 k]
  have c_lim : Tendsto (fun k => d X Y + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (d X Y)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have pt (x : X) : Tendsto (fun k => ‖T (φ k) x‖) atTop (𝓝 ‖S x‖) :=
    (((ContinuousLinearMap.apply ℝ Y x).continuous.tendsto S).comp lim).norm
  have low (k : ℕ) (x : X) := bounds_of_norms (T k)
    (show 0 < d X Y + 1 / ((k : ℝ) + 1) by positivity) (h1 k).le (h2 k) x
  have hS (x : X) : 1 / d X Y * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ ‖x‖ :=
    ⟨le_of_tendsto_of_tendsto ((tendsto_const_nhds.div c_lim (by positivity)).mul_const _) (pt x)
      (Eventually.of_forall fun k => (low (φ k) x).1),
      le_of_tendsto (pt x) (Eventually.of_forall fun k => (low (φ k) x).2)⟩
  obtain ⟨B, hB, _, _, hc⟩ := bijection_of_bounds e S.toLinearMap (by positivity) hS
  exact ⟨B, le_antisymm hc (d_le B), fun x => by rw [hB]; exact hS x⟩

/-! Step 3. -/

lemma one_iff [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial X]
    (e : Module.finrank ℝ X = Module.finrank ℝ Y) :
    d X Y = 1 ↔ ∃ T : X ≃ₗ[ℝ] Y, ∀ x, ‖T x‖ = ‖x‖ := by
  obtain ⟨h1, T, _, hT⟩ := attained e
  constructor
  · intro h
    rw [h] at hT
    exact ⟨T.toLinearEquiv, fun x => le_antisymm (hT x).2 (by simpa using (hT x).1)⟩
  · rintro ⟨S, hS⟩
    obtain ⟨B, _, _, _, hB⟩ := bijection_of_bounds e S.toLinearMap one_pos
      fun x => by simp [hS]
    exact le_antisymm ((d_le B).trans hB) h1

/-! Step 4. -/

lemma distortion_symm (T : X ≃L[ℝ] Y) : distortion T.symm = distortion T := mul_comm _ _

lemma symmetric [Nonempty (X ≃L[ℝ] Y)] : d X Y = d Y X := by
  have : Nonempty (Y ≃L[ℝ] X) := ⟨(Classical.arbitrary (X ≃L[ℝ] Y)).symm⟩
  exact le_antisymm (le_ciInf fun T => distortion_symm T ▸ d_le T.symm)
    (le_ciInf fun T => distortion_symm T ▸ d_le T.symm)

lemma distortion_trans (T : X ≃L[ℝ] Y) (S : Y ≃L[ℝ] Z) :
    distortion (T.trans S) ≤ distortion T * distortion S := by
  have h1 : ‖((T.trans S : X ≃L[ℝ] Z) : X →L[ℝ] Z)‖ ≤
      ‖(S : Y →L[ℝ] Z)‖ * ‖(T : X →L[ℝ] Y)‖ :=
    ContinuousLinearMap.opNorm_comp_le (S : Y →L[ℝ] Z) (T : X →L[ℝ] Y)
  have h2 : ‖((T.trans S).symm : Z →L[ℝ] X)‖ ≤
      ‖(T.symm : Y →L[ℝ] X)‖ * ‖(S.symm : Z →L[ℝ] Y)‖ :=
    ContinuousLinearMap.opNorm_comp_le (T.symm : Y →L[ℝ] X) (S.symm : Z →L[ℝ] Y)
  calc distortion (T.trans S) ≤ _ := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = distortion T * distortion S := by unfold distortion; ring

lemma triangle [Nonempty (X ≃L[ℝ] Y)] [Nonempty (Y ≃L[ℝ] Z)] : d X Z ≤ d X Y * d Y Z := by
  have h0 : 0 ≤ d Y Z := Real.iInf_nonneg distortion_nonneg
  rw [show d X Y * d Y Z = ⨅ T : X ≃L[ℝ] Y, distortion T * d Y Z from
    Real.iInf_mul_of_nonneg h0 _]
  refine le_ciInf fun T => ?_
  rw [show distortion T * d Y Z = ⨅ S : Y ≃L[ℝ] Z, distortion T * distortion S from
    Real.mul_iInf_of_nonneg (distortion_nonneg T) _]
  exact le_ciInf fun S => (d_le (T.trans S)).trans (distortion_trans T S)

/-! The remarks after the definition. -/

lemma d_le_of_bounds [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial X]
    (T : X ≃ₗ[ℝ] Y) {c : ℝ} (h : ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ c * ‖x‖) : d X Y ≤ c := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx := norm_pos_iff.mpr hx
  have hc : 0 ≤ c := by
    by_contra! hc
    nlinarith [h x]
  let S := T.toContinuousLinearEquiv
  have n1 : ‖(S : X →L[ℝ] Y)‖ ≤ c :=
    ContinuousLinearMap.opNorm_le_bound _ hc fun x => (h x).2
  have n2 : ‖(S.symm : Y →L[ℝ] X)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      have := (h (T.symm y)).1
      rw [T.apply_symm_apply] at this
      rw [one_mul]
      exact this
  calc d X Y ≤ distortion S := d_le S
    _ ≤ c * 1 := mul_le_mul n1 n2 (norm_nonneg _) hc
    _ = c := mul_one c

lemma unit {v : X} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ closedBall (0 : X) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma balls_iff (T : X ≃ₗ[ℝ] Y) {c : ℝ} (hc : 0 < c) :
    (∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ c * ‖x‖) ↔
    closedBall (0 : Y) 1 ⊆ T '' closedBall 0 1 ∧
      T '' closedBall 0 1 ⊆ c • closedBall (0 : Y) 1 := by
  rw [smul_closedBall _ _ zero_le_one, smul_zero, mul_one, Real.norm_of_nonneg hc.le]
  constructor
  · refine fun h => ⟨fun y hy => ⟨T.symm y, ?_, T.apply_symm_apply y⟩, ?_⟩
    · rw [mem_closedBall_zero_iff] at hy ⊢
      have := (h (T.symm y)).1
      rw [T.apply_symm_apply] at this
      exact this.trans hy
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (h x).2.trans (mul_le_of_le_one_right hc.le hx)
  · rintro ⟨h1, h2⟩ x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hTx : T x ≠ 0 := (map_ne_zero_iff T T.injective).mpr hx
    constructor
    · obtain ⟨z, hz, e⟩ := h1 (unit hTx)
      obtain rfl : z = ‖T x‖⁻¹ • x := T.injective (by rw [e, map_smul])
      rwa [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_le_one₀ (norm_pos_iff.mpr hTx)] at hz
    · have := h2 (mem_image_of_mem T (unit hx))
      rwa [mem_closedBall_zero_iff, map_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_le_iff₀ (norm_pos_iff.mpr hx), mul_comm] at this

/-- geo.convex-bodies.distance.proof. The remarks after the definition and the parts (a), (b). -/
theorem banach_mazur {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (hn : 1 ≤ n) (hX : Module.finrank ℝ X = n) (hY : Module.finrank ℝ Y = n)
    (hZ : Module.finrank ℝ Z = n) :
    -- every linear bijection belongs to the maps of the infimum
    (∀ T : X ≃ₗ[ℝ] Y, ∃ S : X ≃L[ℝ] Y, ∀ x, S x = T x) ∧
    (∀ (T : X ≃ₗ[ℝ] Y) (c : ℝ), (∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ c * ‖x‖) → d X Y ≤ c) ∧
    (∀ (T : X ≃ₗ[ℝ] Y) (c : ℝ), 0 < c → ((∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ c * ‖x‖) ↔
      closedBall (0 : Y) 1 ⊆ T '' closedBall 0 1 ∧
        T '' closedBall 0 1 ⊆ c • closedBall (0 : Y) 1)) ∧
    -- (a)
    ((∃ T : X ≃L[ℝ] Y, ‖(T : X →L[ℝ] Y)‖ * ‖(T.symm : Y →L[ℝ] X)‖ = d X Y) ∧
      1 ≤ d X Y ∧ (d X Y = 1 ↔ ∃ T : X ≃ₗ[ℝ] Y, ∀ x, ‖T x‖ = ‖x‖)) ∧
    -- (b)
    (d X Y = d Y X ∧ d X Z ≤ d X Y * d Y Z) := by
  have : FiniteDimensional ℝ X := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ Y := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ Z := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have e : Module.finrank ℝ X = Module.finrank ℝ Y := hX.trans hY.symm
  have : Nonempty (X ≃L[ℝ] Y) := ⟨ContinuousLinearEquiv.ofFinrankEq e⟩
  have : Nonempty (Y ≃L[ℝ] Z) := ⟨ContinuousLinearEquiv.ofFinrankEq (hY.trans hZ.symm)⟩
  obtain ⟨h1, T, hT, _⟩ := attained e
  exact ⟨fun T => ⟨T.toContinuousLinearEquiv, fun _ => rfl⟩, fun T c h => d_le_of_bounds T h,
    fun T c hc => balls_iff T hc, ⟨⟨T, hT⟩, h1, one_iff e⟩, symmetric, triangle⟩

end Arche.Lessons.ConvexBodies.Distance
