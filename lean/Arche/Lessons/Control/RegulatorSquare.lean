import Arche.Lessons.Control.Shared
import Arche.Lessons.Contractions.Picard
/-! # Completing the square along the path

Steps 1 and 2 of `ana.control.regulator.proof`, for a symmetric solution on `[0,T]` of the
differential equation for `S`. -/
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.RegulatorSquare
open Shared
variable {n m : ℕ} {T : ℝ}

/-- The right side of the differential equation for `S`. -/
def Phi (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * S + S * A + Q - S * B * R⁻¹ * Bᵀ * S

/-- The cost of the control `u` on `[0,T]`. -/
def cost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q M : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℝ) (x₀ : V n) (u : ℝ → V m) : ℝ :=
  (∫ t in (0:ℝ)..T, (state A B u x₀ t ⬝ᵥ Q *ᵥ state A B u x₀ t + u t ⬝ᵥ R *ᵥ u t)) +
    state A B u x₀ T ⬝ᵥ M *ᵥ state A B u x₀ T

/-! ### Linear equations with continuous coefficients -/

lemma cont_mulVec {k l : ℕ} {M : ℝ → Matrix (Fin k) (Fin l) ℝ} {y : ℝ → V l} {S : Set ℝ}
    (hM : ContinuousOn M S) (h : ContinuousOn y S) : ContinuousOn (fun t => M t *ᵥ y t) S := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact Continuous.matrix_mulVec hM h

/-- `x' = N(t)x` has exactly one solution on `[0,T]` with a given starting point. -/
lemma linear (hT : 0 ≤ T) {N : ℝ → Matrix (Fin n) (Fin n) ℝ} (hN : ContinuousOn N (Icc 0 T))
    (x₀ : V n) : ∃ x : ℝ → V n, x 0 = x₀ ∧ VPrim T x (fun t => N t *ᵥ x t) ∧
      ∀ y : ℝ → V n, y 0 = x₀ → VPrim T y (fun t => N t *ᵥ y t) → EqOn y x (Icc 0 T) := by
  let π := projIcc 0 T hT
  let N' := fun s => N (π s)
  have cN : Continuous N' := (continuousOn_iff_continuous_domRestrict.mp hN).comp continuous_projIcc
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hN
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (left_mem_Icc.mpr hT))
  have cg : ∀ x : C(Icc 0 T, V n), Continuous fun s => N' s *ᵥ x (π s) := fun x =>
    cN.matrix_mulVec (x.continuous.comp continuous_projIcc)
  let F : C(Icc 0 T, V n) → C(Icc 0 T, V n) := fun x =>
    ⟨fun t => x₀ + ∫ s in (0:ℝ)..t, N' s *ᵥ x (π s), continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a b => (cg x).intervalIntegrable a b) 0).comp
        continuous_subtypeVal)⟩
  have step : ∀ x y t, dist (F x t) (F y t) ≤
      ∫ s in (0:ℝ)..t.val, L * dist (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s)) := by
    intro x y t
    change dist (x₀ + _) (x₀ + _) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      ((cg x).intervalIntegrable _ _) ((cg y).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    refine intervalIntegral.integral_mono_on t.property.1
      (((cg x).sub (cg y)).norm.intervalIntegrable _ _)
      ((continuous_const.mul ((x.continuous.comp continuous_projIcc).dist
        (y.continuous.comp continuous_projIcc))).intervalIntegrable _ _) fun s _ => ?_
    rw [← mulVec_sub, dist_eq_norm]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (hL _ (π s).property) (norm_nonneg _))
  obtain ⟨x, hx, uniq⟩ := Contractions.Picard.power hT hL0 F step
  have onI : ∀ {s}, s ∈ Icc 0 T → (π s : ℝ) = s := fun hs => by simp [π, projIcc_of_mem hT hs]
  have int : ∀ {y : ℝ → V n}, ContinuousOn y (Icc 0 T) →
      IntervalIntegrable (fun t => N t *ᵥ y t) volume 0 T := fun cy =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact cont_mulVec hN cy)
  have cx : ContinuousOn (fun t => x (π t)) (Icc 0 T) :=
    (x.continuous.comp continuous_projIcc).continuousOn
  have eq : ∀ t ∈ Icc 0 T, x (π t) = x₀ + ∫ s in (0:ℝ)..t, N s *ᵥ x (π s) := fun t ht => by
    have e : x (π t) = x₀ + ∫ s in (0:ℝ)..(π t : ℝ), N' s *ᵥ x (π s) :=
      (DFunLike.congr_fun hx (π t)).symm
    rw [e, onI ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [N', onI ⟨hs.1, hs.2.trans ht.2⟩]
  have x0 : x (π 0) = x₀ := by simpa using eq 0 (left_mem_Icc.mpr hT)
  refine ⟨fun t => x (π t), x0, (vprim_iff hT (int cx)).mpr (by simpa only [x0] using eq), ?_⟩
  intro y y0 hy
  let z : C(Icc 0 T, V n) := ⟨fun t => y t, continuousOn_iff_continuous_domRestrict.mp hy.continuousOn⟩
  have hz : Function.IsFixedPt F z := by
    ext1 t
    change x₀ + ∫ s in (0:ℝ)..t, N' s *ᵥ y (π s) = y t
    rw [(vprim_iff hT hy.int).mp hy t t.property, y0]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.property.1] at hs
    simp only [N', onI ⟨hs.1, hs.2.trans t.property.2⟩]
  intro t ht
  have := DFunLike.congr_fun (uniq z hz) (π t)
  change y (π t) = _ at this
  rwa [onI ht] at this

/-- A derivative may be changed on a set of measure zero. -/
lemma congr_ae {x x' y' : ℝ → V n} (h : VPrim T x x')
    (e : ∀ᵐ t, t ∈ Icc 0 T → x' t = y' t) : VPrim T x y' := by
  intro i
  have e' : ∀ t ∈ Icc 0 T, ∀ᵐ s, s ∈ uIoc 0 t → x' s i = y' s i := fun t ht => by
    filter_upwards [e] with s hs m
    rw [uIoc_of_le ht.1] at m
    exact congrFun (hs ⟨m.1.le, m.2.trans ht.2⟩) i
  have hT := (h i).nonneg
  refine ⟨hT, (h i).int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (e' T (right_mem_Icc.mpr hT))), fun t ht => ?_⟩
  rw [(h i).eq t ht, intervalIntegral.integral_congr_ae (e' t ht)]

/-! ### Step 1 -/
section
variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {Q M : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

lemma sym_dot {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : Pᵀ = P) (x y : V k) :
    x ⬝ᵥ P *ᵥ y = P *ᵥ x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP]

/-- The change of `xᵀPx` is a square minus the running cost. -/
lemma algebra (hR : Rᵀ = R) (uR : IsUnit R) {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P)
    (x : V n) (u : V m) :
    (A *ᵥ x + B *ᵥ u) ⬝ᵥ P *ᵥ x + x ⬝ᵥ ((-Phi A B Q R P) *ᵥ x + P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      (u + (R⁻¹ * Bᵀ * P) *ᵥ x) ⬝ᵥ R *ᵥ (u + (R⁻¹ * Bᵀ * P) *ᵥ x) -
        (x ⬝ᵥ Q *ᵥ x + u ⬝ᵥ R *ᵥ u) := by
  set p := P *ᵥ x with hp
  set w := Bᵀ *ᵥ p with hw
  set k := R⁻¹ *ᵥ w with hk
  have eK : (R⁻¹ * Bᵀ * P) *ᵥ x = k := by simp only [hk, hw, hp, mulVec_mulVec, Matrix.mul_assoc]
  have Rk : R *ᵥ k = w := by
    rw [hk, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp uR), one_mulVec]
  have t1 : x ⬝ᵥ (Phi A B Q R P) *ᵥ x = 2 * (A *ᵥ x ⬝ᵥ p) + x ⬝ᵥ Q *ᵥ x - w ⬝ᵥ k := by
    have a1 : x ⬝ᵥ (Aᵀ * P) *ᵥ x = A *ᵥ x ⬝ᵥ p := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have a2 : x ⬝ᵥ (P * A) *ᵥ x = A *ᵥ x ⬝ᵥ p := by
      rw [← mulVec_mulVec, sym_dot hP, dotProduct_comm]
    have a3 : x ⬝ᵥ (P * B * R⁻¹ * Bᵀ * P) *ᵥ x = w ⬝ᵥ k := by
      have : (P * B * R⁻¹ * Bᵀ * P) *ᵥ x = P *ᵥ B *ᵥ k := by
        simp only [hk, hw, hp, mulVec_mulVec, Matrix.mul_assoc]
      rw [this, sym_dot hP, dotProduct_mulVec, ← mulVec_transpose]
    rw [Phi, sub_mulVec, add_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, dotProduct_add,
      a1, a2, a3]
    ring
  have t2 : x ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ u) = A *ᵥ x ⬝ᵥ p + B *ᵥ u ⬝ᵥ p := by
    rw [sym_dot hP, dotProduct_comm, add_dotProduct]
  have t3 : B *ᵥ u ⬝ᵥ p = u ⬝ᵥ w := by
    rw [hw, dotProduct_mulVec u, vecMul_transpose]
  have t4 : k ⬝ᵥ R *ᵥ u = u ⬝ᵥ w := by rw [sym_dot hR, Rk, dotProduct_comm]
  rw [eK, dotProduct_add, neg_mulVec, dotProduct_neg, t1, t2, add_dotProduct, t3, mulVec_add, Rk,
    dotProduct_add, add_dotProduct, add_dotProduct, t4, dotProduct_comm w k]
  ring

variable (hT : 0 ≤ T) {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
  (dS : ∀ t ∈ Icc 0 T, HasDerivWithinAt S (Phi A B Q R (S t)) (Icc 0 T) t) (S0 : S 0 = M)
  (symS : ∀ t ∈ Icc 0 T, (S t)ᵀ = S t) (hR : Rᵀ = R) (uR : IsUnit R)

lemma flip_mem {t : ℝ} (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

lemma phi_continuous : Continuous (Phi A B Q R) := by
  unfold Phi
  fun_prop

include dS in
lemma S_cont : ContinuousOn S (Icc 0 T) := fun t ht => (dS t ht).continuousWithinAt

include dS in
lemma flip_cont : ContinuousOn (fun t => S (T - t)) (Icc 0 T) :=
  (S_cont dS).comp (by fun_prop) fun _ ht => flip_mem ht

include dS in
lemma K_cont : ContinuousOn (fun t => R⁻¹ * Bᵀ * S (T - t)) (Icc 0 T) :=
  Continuous.comp_continuousOn (g := fun X : Matrix (Fin n) (Fin n) ℝ => R⁻¹ * Bᵀ * X)
    (by fun_prop) (flip_cont dS)

include hT dS in
lemma flipPrim : MPrim T (fun t => S (T - t)) (fun t => -Phi A B Q R (S (T - t))) := by
  refine MPrim.of_deriv hT (fun t ht => ?_) ?_
  · have := (dS (T - t) (flip_mem ht)).scomp t (h := fun t => T - t)
      ((hasDerivWithinAt_id t (Icc 0 T)).const_sub T) fun s hs => flip_mem hs
    rw [neg_one_smul] at this
    exact this
  · exact (phi_continuous.comp_continuousOn (flip_cont dS)).neg

lemma quad_int {x : ℝ → V n} (hT : 0 ≤ T) (P : Matrix (Fin n) (Fin n) ℝ) (hx : ContinuousOn x (Icc 0 T)) :
    IntervalIntegrable (fun t => x t ⬝ᵥ P *ᵥ x t) volume 0 T :=
  (IsControl.of_continuousOn hx).dot hT ((IsControl.of_continuousOn hx).mulVec P)

include hT dS in
lemma sum_control (x₀ : V n) {u : ℝ → V m} (hu : IsControl T u) :
    IsControl T fun t => u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t :=
  hu.add (IsControl.of_continuousOn
    (cont_mulVec (K_cont dS) (statePrim A B x₀ hT hu).continuousOn))

include hT dS S0 symS hR uR in
/-- Step 1: the formula in (b). -/
lemma square (x₀ : V n) {u : ℝ → V m} (hu : IsControl T u) :
    cost A B Q M R T x₀ u = x₀ ⬝ᵥ S T *ᵥ x₀ +
      ∫ t in (0:ℝ)..T, (u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) ⬝ᵥ
        R *ᵥ (u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) := by
  have hx := statePrim A B x₀ hT hu
  have hc := sum_control hT dS x₀ hu
  have e := (hx.quadratic hT (flipPrim hT dS)).eq T (right_mem_Icc.mpr hT)
  rw [intervalIntegral.integral_congr (g := fun t =>
      (u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) ⬝ᵥ
        R *ᵥ (u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) -
      (state A B u x₀ t ⬝ᵥ Q *ᵥ state A B u x₀ t + u t ⬝ᵥ R *ᵥ u t))
      (fun t ht => algebra hR uR (symS _ (flip_mem (by rwa [uIcc_of_le hT] at ht))) _ _),
    intervalIntegral.integral_sub (hc.dot hT (hc.mulVec R))
      ((quad_int hT Q hx.continuousOn).add (hu.dot hT (hu.mulVec R)))] at e
  simp only [sub_self, S0, sub_zero, state_zero] at e
  rw [cost, e]
  ring

/-! ### Step 2 -/
variable (posR : ∀ v : V m, v ≠ 0 → 0 < v ⬝ᵥ R *ᵥ v)

include posR in
lemma R_nonneg (v : V m) : 0 ≤ v ⬝ᵥ R *ᵥ v := by
  by_cases h : v = 0
  · simp [h]
  · exact (posR v h).le

include posR in
lemma R_unit : IsUnit R := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra ne
  have := posR (x - y) (sub_ne_zero.mpr ne)
  rw [mulVec_sub, sub_eq_zero.mpr hxy, dotProduct_zero] at this
  exact lt_irrefl _ this

include hT dS S0 symS hR posR in
/-- Step 2: the least cost is `x₀ᵀS(T)x₀`, and it is attained exactly by the feedback. -/
lemma best (x₀ : V n) : ∃ x : ℝ → V n, x 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt x ((A - B * (R⁻¹ * Bᵀ * S (T - t))) *ᵥ x t) (Icc 0 T) t) ∧
    IsControl T (fun t => -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) ∧
    EqOn (state A B (fun t => -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) x₀) x (Icc 0 T) ∧
    cost A B Q M R T x₀ (fun t => -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) = x₀ ⬝ᵥ S T *ᵥ x₀ ∧
    ∀ u, IsControl T u → x₀ ⬝ᵥ S T *ᵥ x₀ ≤ cost A B Q M R T x₀ u ∧
      (cost A B Q M R T x₀ u = x₀ ⬝ᵥ S T *ᵥ x₀ ↔
        ∀ᵐ t, t ∈ Icc 0 T → u t = -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) := by
  have uR := R_unit posR
  have cN : ContinuousOn (fun t => A - B * (R⁻¹ * Bᵀ * S (T - t))) (Icc 0 T) :=
    Continuous.comp_continuousOn (g := fun X : Matrix (Fin m) (Fin n) ℝ => A - B * X)
      (by fun_prop) (K_cont dS)
  obtain ⟨x, x0, hx, uniq⟩ := linear hT cN x₀
  have cu : IsControl T (fun t => -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) :=
    IsControl.of_continuousOn (cont_mulVec (K_cont dS) hx.continuousOn).neg
  have same : EqOn (state A B (fun t => -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) x₀) x (Icc 0 T) := by
    intro t ht
    refine (state_unique A B x₀ hT cu x0 (hx.congr_deriv fun t => ?_) t ht).symm
    rw [sub_mulVec, mulVec_neg, mulVec_mulVec, ← sub_eq_add_neg]
  have value : cost A B Q M R T x₀ (fun t => -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ x t)) = x₀ ⬝ᵥ S T *ᵥ x₀ := by
    rw [square hT dS S0 symS hR uR x₀ cu, intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hT] at ht
      simp only [same ht, neg_add_cancel, zero_dotProduct]
  refine ⟨x, x0, fun t ht => hasDerivWithinAt_pi.mpr fun i => ?_, cu, same, value, fun u hu => ?_⟩
  · exact (hx i).deriv_of_continuousOn
      ((continuous_apply i).comp_continuousOn (cont_mulVec cN hx.continuousOn)) ht
  have hc := sum_control hT dS x₀ hu
  have nn : 0 ≤ ∫ t in (0:ℝ)..T, (u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) ⬝ᵥ
        R *ᵥ (u t + (R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) :=
    intervalIntegral.integral_nonneg hT fun t _ => R_nonneg posR _
  have sq := square hT dS S0 symS hR uR x₀ hu
  refine ⟨by rw [sq]; linarith, fun h => ?_, fun h => ?_⟩
  · -- the integral is zero, so `u = -Kx` almost everywhere, and the state is that of the feedback
    rw [sq, add_eq_left, intervalIntegral.integral_of_le hT,
      integral_eq_zero_iff_of_nonneg (fun t => R_nonneg posR _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hc.dot hT (hc.mulVec R)))] at h
    have ae : ∀ᵐ t, t ∈ Icc 0 T → u t = -((R⁻¹ * Bᵀ * S (T - t)) *ᵥ state A B u x₀ t) := by
      have h' := (ae_restrict_iff' measurableSet_Ioc).mp h
      filter_upwards [h', measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (0:ℝ))]
        with t ht t0 m
      have z := ht ⟨lt_of_le_of_ne m.1 (Ne.symm t0), m.2⟩
      by_contra ne
      exact (posR _ fun e => ne (eq_neg_of_add_eq_zero_left e)).ne' z
    have eq := uniq _ (state_zero A B x₀) (congr_ae (statePrim A B x₀ hT hu)
      (y' := fun t => (A - B * (R⁻¹ * Bᵀ * S (T - t))) *ᵥ state A B u x₀ t) (by
        filter_upwards [ae] with t ht m
        conv_lhs => rw [ht m]
        rw [sub_mulVec, mulVec_neg, mulVec_mulVec, ← sub_eq_add_neg]))
    filter_upwards [ae] with t ht m
    rw [ht m, eq m]
  · have eq : EqOn (state A B u x₀) x (Icc 0 T) := by
      intro t ht
      refine (state_unique A B x₀ hT hu x0 (congr_ae hx ?_) t ht).symm
      filter_upwards [h] with t ht m
      rw [ht m, sub_mulVec, mulVec_neg, mulVec_mulVec, ← sub_eq_add_neg]
    rw [sq, intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
    · simp
    · filter_upwards [h] with t ht m
      rw [uIoc_of_le hT] at m
      have m' : t ∈ Icc 0 T := Ioc_subset_Icc_self m
      rw [eq m', ht m', neg_add_cancel, zero_dotProduct]
end
end Arche.Lessons.Control.RegulatorSquare
