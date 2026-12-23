import Arche.Lessons.Distributions.Mollifier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.Mollifier
namespace Arche.Lessons.Distributions.Constant

variable {J : Opens ℝ}

/-- A compact subset of an open interval lies in a compact interval `[a, b] ⊆ J`. -/
lemma exists_Icc (hJ : (J : Set ℝ).OrdConnected) (hne : (J : Set ℝ).Nonempty) {K : Set ℝ}
    (hK : IsCompact K) (hU : K ⊆ (J : Set ℝ)) : ∃ a b, K ⊆ Icc a b ∧ Icc a b ⊆ (J : Set ℝ) := by
  obtain ⟨x, hx⟩ := hne
  have hc : IsCompact (insert x K) := hK.insert x
  have hn : (insert x K).Nonempty := insert_nonempty _ _
  have hs : insert x K ⊆ (J : Set ℝ) := insert_subset hx hU
  exact ⟨sInf (insert x K), sSup (insert x K),
    fun y hy => ⟨csInf_le hc.bddBelow (mem_insert_of_mem x hy),
      le_csSup hc.bddAbove (mem_insert_of_mem x hy)⟩,
    hJ.out (hs (hc.sInf_mem hn)) (hs (hc.sSup_mem hn))⟩

lemma integrable (φ : Test J) : Integrable φ :=
  φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact

/-- `φ - ρ ∫ φ`. -/
noncomputable def centre (ρ φ : Test J) : Test J := φ - (∫ t, φ t) • ρ

lemma centre_apply (ρ φ : Test J) (t : ℝ) : centre ρ φ t = φ t - (∫ t, φ t) * ρ t := rfl

lemma integral_centre {ρ : Test J} (h1 : ∫ x, ρ x = 1) (φ : Test J) : ∫ t, centre ρ φ t = 0 := by
  simp only [centre_apply]
  rw [integral_sub (integrable φ) ((integrable ρ).const_mul _), integral_const_mul, h1, mul_one,
    sub_self]

/-- `(Pφ)(x) = ∫_{-∞}^x (φ(t) - ρ(t) ∫ φ) dt`. -/
noncomputable def prim (ρ φ : Test J) (x : ℝ) : ℂ := ∫ t in Iic x, centre ρ φ t

lemma prim_hasDerivAt (ρ φ : Test J) (x : ℝ) : HasDerivAt (prim ρ φ) (centre ρ φ x) x := by
  have hc := (centre ρ φ).smooth.continuous
  have e : prim ρ φ = fun y => (∫ t in Iic (0 : ℝ), centre ρ φ t) + ∫ t in (0 : ℝ)..y, centre ρ φ t := by
    ext y
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrable _).integrableOn
      (integrable _).integrableOn, prim]
    ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

lemma prim_smooth (ρ φ : Test J) : ContDiff ℝ ∞ (prim ρ φ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (prim_hasDerivAt ρ φ x).differentiableAt, ?_⟩
  rw [show deriv (prim ρ φ) = centre ρ φ from funext fun x => (prim_hasDerivAt ρ φ x).deriv]
  exact (centre ρ φ).smooth

/-- `Pφ` is `0` outside of an interval `[a, b]` outside of which `φ` and `ρ` are `0`. For `x > b` the
whole integral is `∫ φ - ∫ φ = 0`. -/
lemma prim_zero {ρ φ : Test J} (h1 : ∫ x, ρ x = 1) {a b : ℝ} (hρ : ∀ x ∉ Icc a b, ρ x = 0)
    (hφ : ∀ x ∉ Icc a b, φ x = 0) : ∀ x ∉ Icc a b, prim ρ φ x = 0 := by
  have hc : ∀ x ∉ Icc a b, centre ρ φ x = 0 := fun x hx => by simp [centre_apply, hρ x hx, hφ x hx]
  intro x hx
  rcases lt_or_ge x a with h | h
  · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hc t fun H => ?_
    exact absurd (H.1.trans ht) (not_le.2 h)
  · have hb : b < x := by by_contra! H; exact hx ⟨h, H⟩
    rw [prim, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_centre h1]
    intro t ht
    exact hc t fun H => ht (H.2.trans hb.le)

variable (hJ : (J : Set ℝ).OrdConnected)

include hJ in
/-- Step 1. `Pφ` is a test function on `J`. -/
theorem prim_mem {ρ : Test J} (h1 : ∫ x, ρ x = 1) (φ : Test J) : prim ρ φ ∈ testSpace J := by
  have hne : (J : Set ℝ).Nonempty := by
    by_contra H
    rw [not_nonempty_iff_eq_empty] at H
    have : ∀ x, ρ x = 0 := fun x => ρ.zero_off x (by simp [H])
    simp [this] at h1
  obtain ⟨a, b, hK, hab⟩ := exists_Icc hJ hne (ρ.compact.union φ.compact)
    (union_subset ρ.support φ.support)
  refine mem_test.2 ⟨(prim_smooth ρ φ).contDiffOn, Icc a b, isCompact_Icc, hab, prim_zero h1 ?_ ?_⟩
  · exact fun x hx => image_eq_zero_of_notMem_tsupport fun H => hx (hK (Or.inl H))
  · exact fun x hx => image_eq_zero_of_notMem_tsupport fun H => hx (hK (Or.inr H))

/-- The linear map `P : 𝒟(J) → 𝒟(J)`. -/
noncomputable def P {ρ : Test J} (h1 : ∫ x, ρ x = 1) : Test J →ₗ[ℂ] Test J where
  toFun φ := ⟨prim ρ φ, prim_mem hJ h1 φ⟩
  map_add' φ ψ := Test.ext fun x => by
    change prim ρ (φ + ψ) x = prim ρ φ x + prim ρ ψ x
    unfold prim
    rw [← integral_add (integrable _).integrableOn (integrable _).integrableOn]
    congr 1; ext t
    simp only [centre_apply, Test.add_apply]
    rw [integral_add (integrable φ) (integrable ψ)]; ring
  map_smul' c φ := Test.ext fun x => by
    change prim ρ (c • φ) x = c * prim ρ φ x
    unfold prim
    rw [← integral_const_mul]
    congr 1; ext t
    simp only [centre_apply, Test.smul_apply]
    rw [integral_const_mul]; ring

lemma P_apply {ρ : Test J} (h1 : ∫ x, ρ x = 1) (φ : Test J) (x : ℝ) :
    P hJ h1 φ x = ∫ t in Iic x, (φ t - (∫ t, φ t) * ρ t) := rfl

/-- `(Pφ)' = φ - ρ ∫ φ`. -/
lemma deriv_P {ρ : Test J} (h1 : ∫ x, ρ x = 1) (φ : Test J) :
    dT 0 (P hJ h1 φ) = φ - (∫ t, φ t) • ρ := Test.ext fun x => by
  rw [dT_coe, pd_line]
  exact (prim_hasDerivAt ρ φ x).deriv

lemma dT_line (φ : Test J) (x : ℝ) : dT 0 φ x = deriv φ x := by rw [dT_coe, pd_line]

/-- `∫ φ' = 0`, so `P(φ') = φ`. -/
lemma P_deriv {ρ : Test J} (h1 : ∫ x, ρ x = 1) (φ : Test J) : P hJ h1 (dT 0 φ) = φ := by
  have h0 : ∫ t, dT 0 φ t = 0 := by
    simp only [dT_line]
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (φ.smooth.differentiable (by simp) x).hasDerivAt)
      ((integrable (dT 0 φ)).congr (.of_forall fun t => dT_line φ t)) (integrable φ)
  ext x
  rw [P_apply, h0]
  simp only [zero_mul, sub_zero, dT_line]
  exact φ.compact.integral_Iic_deriv_eq (φ.smooth.of_le (by simp)) x

/-- `‖Pφ‖_N ≤ C ‖φ‖_N` on `𝒟_K`. -/
lemma cnorm_P {ρ : Test J} (h1 : ∫ x, ρ x = 1) {K : Set ℝ} (hK : IsCompact K) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ φ : Test J, (∀ x ∉ K, φ x = 0) → cnorm N (P hJ h1 φ) ≤ C * cnorm N φ := by
  let V := (volume : Measure ℝ).real K
  let M := ∫ x, ‖ρ x‖
  have hV : 0 ≤ V := measureReal_nonneg
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hR : 0 ≤ cnorm N ρ := cnorm_nonneg _ _
  refine ⟨V * (1 + M) + (1 + V * cnorm N ρ), by positivity, fun φ hφ => cnorm_le fun α hα x => ?_⟩
  have hn : 0 ≤ cnorm N φ := cnorm_nonneg _ _
  have i1 : ∫ t, ‖φ t‖ ≤ V * cnorm N φ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by simp [hφ x hx],
      ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable φ).norm.integrableOn
      (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet fun t _ => apply_le φ N t
  have i2 : ‖∫ t, φ t‖ ≤ V * cnorm N φ := (norm_integral_le_integral_norm _).trans i1
  rcases Nat.eq_zero_or_pos (order α) with h | h
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
    subst hα0
    rw [D_zero]
    have b1 : ‖P hJ h1 φ x‖ ≤ ∫ t, (‖φ t‖ + ‖∫ t, φ t‖ * ‖ρ t‖) := by
      have hi : Integrable fun t => ‖φ t‖ + ‖∫ t, φ t‖ * ‖ρ t‖ :=
        (integrable φ).norm.add ((integrable ρ).norm.const_mul _)
      refine (norm_integral_le_of_norm_le hi.integrableOn (.of_forall fun t => ?_)).trans
        (setIntegral_le_integral hi (.of_forall fun t => by positivity))
      rw [centre_apply, ← norm_mul]
      exact norm_sub_le _ _
    rw [integral_add (integrable φ).norm ((integrable ρ).norm.const_mul _), integral_const_mul] at b1
    have b2 := mul_le_mul_of_nonneg_right i2 hM
    have b3 : 0 ≤ (1 + V * cnorm N ρ) * cnorm N φ := by positivity
    calc _ ≤ _ := b1
      _ ≤ V * cnorm N φ + V * cnorm N φ * M := add_le_add i1 b2
      _ ≤ _ := by linarith
  · obtain ⟨i, β, rfl, hβ⟩ := exists_pred (Nat.succ_pred_eq_of_pos h).symm
    have hβN : order β ≤ N := by rw [order_add_single] at hα; omega
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : D (β + Pi.single 0 1) (P hJ h1 φ) x = D β φ x - (∫ t, φ t) * D β ρ x := by
      rw [D_succ' (P hJ h1 φ).smooth, ← dT_coe, deriv_P, D, W_sub]
      congr 1
      exact congrFun (W_const_smul (∫ t, φ t) ρ _) x
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have b1 := D_le φ hβN x
    have b2 := mul_le_mul i2 (D_le ρ hβN x) (norm_nonneg _) (by positivity)
    have b3 : 0 ≤ V * (1 + M) * cnorm N φ := by positivity
    calc _ ≤ cnorm N φ + V * cnorm N φ * cnorm N ρ := add_le_add b1 b2
      _ ≤ _ := by linarith

/-- `ana.distributions.constant.proof`. Let `J ⊆ ℝ` be an open interval, bounded or not. (a) If `T`
is a distribution on `J` with `T' = 0`, there is a constant `c` with `T(φ) = c ∫_J φ`. (b) For each
distribution `S` on `J` there is a distribution `T` with `T' = S`. -/
theorem constant (J : Opens ℝ) (hJ : (J : Set ℝ).OrdConnected) :
    (∀ T : Distr J, dD 0 T = 0 → ∃ c : ℂ, ∀ φ : Test J, T φ = c * ∫ x in J, φ x) ∧
    ∀ S : Distr J, ∃ T : Distr J, dD 0 T = S := by
  rcases (J : Set ℝ).eq_empty_or_nonempty with hE | hne
  · -- On the empty set there is only the test function `0`.
    have h0 (φ : Test J) : φ = 0 := Test.ext fun x => φ.zero_off x (by simp [hE])
    refine ⟨fun T _ => ⟨0, fun φ => ?_⟩, fun S => ⟨0, Distr.ext fun φ => ?_⟩⟩
    · rw [h0 φ, map_zero, zero_mul]
    · rw [h0 φ, map_zero, map_zero]
  obtain ⟨ρ, h1⟩ := exists_test_one hne
  constructor
  · -- Step 2. `φ = (Pφ)' + ρ ∫ φ`.
    intro T hT
    refine ⟨T ρ, fun φ => ?_⟩
    have e : φ = dT 0 (P hJ h1 φ) + (∫ t, φ t) • ρ := by rw [deriv_P]; abel
    have h0 : T (dT 0 (P hJ h1 φ)) = 0 := by
      have : dD 0 T (P hJ h1 φ) = 0 := by rw [hT]; rfl
      simpa using this
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero φ.zero_off]
    conv_lhs => rw [e]
    rw [map_add, h0, map_smul, zero_add, smul_eq_mul, mul_comm]
  · -- Step 3. `T(φ) = -S(Pφ)`.
    intro S
    refine ⟨⟨-(S.1 ∘ₗ P hJ h1), fun K hK hU => ?_⟩, Distr.ext fun φ => ?_⟩
    · obtain ⟨a, b, hs, hab⟩ := exists_Icc hJ hne (ρ.compact.union hK) (union_subset ρ.support hU)
      obtain ⟨N, C, hC, hS⟩ := S.estimate isCompact_Icc hab
      obtain ⟨B, _, hB⟩ := cnorm_P hJ h1 hK N
      refine ⟨N, C * B, fun φ hφ => ?_⟩
      rw [LinearMap.neg_apply, norm_neg, LinearMap.comp_apply, mul_assoc]
      refine (hS _ (prim_zero h1 ?_ ?_)).trans (mul_le_mul_of_nonneg_left (hB φ hφ) hC.le)
      · exact fun x hx => image_eq_zero_of_notMem_tsupport fun H => hx (hs (Or.inl H))
      · exact fun x hx => hφ x fun H => hx (hs (Or.inr H))
    · change -(-S (P hJ h1 (dT 0 φ))) = S φ
      rw [P_deriv, neg_neg]

end Arche.Lessons.Distributions.Constant
