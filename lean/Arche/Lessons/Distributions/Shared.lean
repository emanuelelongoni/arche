import Arche.Lessons.Distributions.TestFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
namespace Arche.Lessons.Distributions.Shared

/-!
# Distributions

The definitions of `ana.distributions.distribution`: distributions as linear maps with an estimate on
each `𝒟_K`, their derivatives, their products with smooth functions, limits, `T_f` and `δ_a`.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

/-- The estimate `|T(φ)| ≤ C ‖φ‖_N` on `𝒟_K`. -/
def Estimate (T : Test U →ₗ[ℂ] ℂ) (K : Set E) (N : ℕ) (C : ℝ) : Prop :=
  ∀ φ : Test U, (∀ x ∉ K, φ x = 0) → ‖T φ‖ ≤ C * cnorm N φ

/-- The estimate also holds with a larger `N` and a larger `C`. -/
lemma Estimate.mono {T : Test U →ₗ[ℂ] ℂ} {K : Set E} {M N : ℕ} {B C : ℝ} (h : Estimate T K M B)
    (hN : M ≤ N) (hC : B ≤ C) (h0 : 0 ≤ C) : Estimate T K N C := fun φ hφ =>
  (h φ hφ).trans ((mul_le_mul_of_nonneg_right hC (cnorm_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left (cnorm_mono φ hN) h0))

/-- A distribution on `U` is a linear map `T : 𝒟(U) → ℂ` such that for each compact `K ⊆ U` there are
`N` and `C` with `|T(φ)| ≤ C ‖φ‖_N` for all `φ ∈ 𝒟_K`. They form a vector space. -/
def distrSpace (U : Opens E) : Submodule ℂ (Test U →ₗ[ℂ] ℂ) where
  carrier := {T | ∀ K, IsCompact K → K ⊆ (U : Set E) → ∃ N C, Estimate T K N C}
  zero_mem' := fun K _ _ => ⟨0, 0, fun φ _ => by simp⟩
  add_mem' := fun {S T} hS hT K hK hU => by
    obtain ⟨M, B, h1⟩ := hS K hK hU
    obtain ⟨N, C, h2⟩ := hT K hK hU
    refine ⟨max M N, |B| + |C|, fun φ hφ => ?_⟩
    have a := h1.mono (le_max_left M N) (le_abs_self B) (abs_nonneg B) φ hφ
    have b := h2.mono (le_max_right M N) (le_abs_self C) (abs_nonneg C) φ hφ
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add a b)
  smul_mem' := fun c T hT K hK hU => by
    obtain ⟨N, C, h⟩ := hT K hK hU
    refine ⟨N, ‖c‖ * C, fun φ hφ => ?_⟩
    rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h φ hφ) (norm_nonneg _)

/-- The type of the distributions on `U`. -/
abbrev Distr (U : Opens E) : Type _ := distrSpace U

instance : CoeFun (Distr U) (fun _ => Test U → ℂ) := ⟨fun T => T.1⟩

@[ext] lemma Distr.ext {S T : Distr U} (h : ∀ φ, S φ = T φ) : S = T :=
  Subtype.ext (LinearMap.ext h)
@[simp] lemma Distr.add_apply (S T : Distr U) (φ) : (S + T) φ = S φ + T φ := rfl
@[simp] lemma Distr.sub_apply (S T : Distr U) (φ) : (S - T) φ = S φ - T φ := rfl
@[simp] lemma Distr.smul_apply (c : ℂ) (T : Distr U) (φ) : (c • T) φ = c * T φ := rfl
@[simp] lemma Distr.zero_apply (φ) : (0 : Distr U) φ = 0 := rfl
lemma Distr.sum_apply {ι : Type*} (s : Finset ι) (T : ι → Distr U) (φ) :
    (∑ i ∈ s, T i) φ = ∑ i ∈ s, T i φ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.sum_cons, Distr.add_apply, ih]

/-- An estimate with a positive constant. -/
lemma Distr.estimate (T : Distr U) {K : Set E} (hK : IsCompact K) (hU : K ⊆ (U : Set E)) :
    ∃ N C, 0 < C ∧ Estimate T.1 K N C := by
  obtain ⟨N, C, h⟩ := T.2 K hK hU
  exact ⟨N, |C| + 1, by positivity, h.mono le_rfl (by linarith [le_abs_self C]) (by positivity)⟩

/-- The derivative `(∂_i T)(φ) = -T(∂_i φ)`. -/
noncomputable def dD (i : Fin n) : Distr U →ₗ[ℂ] Distr U where
  toFun T := ⟨-(T.1 ∘ₗ dT i), fun K hK hU => by
    obtain ⟨N, C, hC, h⟩ := T.estimate hK hU
    refine ⟨N + 1, C, fun φ hφ => ?_⟩
    rw [LinearMap.neg_apply, norm_neg, LinearMap.comp_apply]
    exact (h _ (dT_zero hK hφ i)).trans (mul_le_mul_of_nonneg_left (cnorm_dT i φ N) hC.le)⟩
  map_add' S T := Distr.ext fun φ => neg_add (S (dT i φ)) (T (dT i φ))
  map_smul' c T := Distr.ext fun φ => (mul_neg c (T (dT i φ))).symm

@[simp] lemma dD_apply (i : Fin n) (T : Distr U) (φ : Test U) : dD i T φ = -T (dT i φ) := rfl

/-- The product `(aT)(φ) = T(aφ)` with a function `a` that is smooth on `U`. -/
noncomputable def mD (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) : Distr U →ₗ[ℂ] Distr U where
  toFun T := ⟨T.1 ∘ₗ mT a ha, fun K hK hU => by
    obtain ⟨N, C, hC, h⟩ := T.estimate hK hU
    obtain ⟨B, _, h2⟩ := cnorm_mT a ha hK hU N
    refine ⟨N, C * B, fun φ hφ => ?_⟩
    rw [LinearMap.comp_apply, mul_assoc]
    exact (h _ (mT_zero hφ a ha)).trans (mul_le_mul_of_nonneg_left (h2 φ hφ) hC.le)⟩
  map_add' S T := Distr.ext fun φ => rfl
  map_smul' c T := Distr.ext fun φ => rfl

@[simp] lemma mD_apply (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (T : Distr U) (φ : Test U) :
    mD a ha T φ = T (mT a ha φ) := rfl

/-- The delta distribution `δ_a(φ) = φ(a)`. -/
def delta (a : E) : Distr U :=
  ⟨{ toFun := fun φ => φ a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun _ _ _ => ⟨0, 1, fun φ _ => by simpa using apply_le φ 0 a⟩⟩

@[simp] lemma delta_apply (a : E) (φ : Test U) : delta a φ = φ a := rfl

/-- `T_j → T` if `T_j(φ) → T(φ)` for each test function. -/
def Conv {ι : Type*} (l : Filter ι) (T : ι → Distr U) (S : Distr U) : Prop :=
  ∀ φ, Tendsto (fun j => T j φ) l (𝓝 (S φ))

section integral
variable [MeasureSpace E]

/-- `f` is measurable and integrable over each compact subset of `U`. -/
def LocInt (U : Opens E) (f : E → ℂ) : Prop :=
  ∀ K, IsCompact K → K ⊆ (U : Set E) → IntegrableOn f K

variable [BorelSpace E]

lemma integrable_mul {f : E → ℂ} (hf : LocInt U f) (φ : Test U) :
    Integrable fun x => f x * φ x := by
  have h1 : IntegrableOn (fun x => f x * φ x) (tsupport φ) :=
    (hf _ φ.compact φ.support).mul_continuousOn φ.smooth.continuous.continuousOn φ.compact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  exact subset_tsupport _ fun h => hx (by simp [h])

omit [BorelSpace E] in
lemma integral_eq (f : E → ℂ) (φ : Test U) {S : Set E} (h : ∀ x ∉ S, φ x = 0) :
    ∫ x in S, f x * φ x = ∫ x, f x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [h x hx]

/-- The distribution `T_f(φ) = ∫_U f φ` of a locally integrable function. -/
noncomputable def ofFun (f : E → ℂ) (hf : LocInt U f) : Distr U :=
  ⟨{ toFun := fun φ => ∫ x in U, f x * φ x
     map_add' := fun φ ψ => by
      simp only [Test.add_apply, mul_add]
      exact integral_add (integrable_mul hf φ).integrableOn (integrable_mul hf ψ).integrableOn
     map_smul' := fun c φ => by
      simp only [Test.smul_apply, RingHom.id_apply, smul_eq_mul]
      rw [← integral_const_mul]; congr 1; ext x; ring },
    fun K hK hU => ⟨0, ∫ x in K, ‖f x‖, fun φ hφ => by
      change ‖∫ x in U, f x * φ x‖ ≤ _
      rw [integral_eq f φ φ.zero_off, ← integral_eq f φ hφ, ← integral_mul_const]
      refine norm_integral_le_of_norm_le ((hf K hK hU).norm.mul_const _) (.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (apply_le φ 0 x) (norm_nonneg _)⟩⟩

lemma ofFun_apply (f : E → ℂ) (hf : LocInt U f) (φ : Test U) :
    ofFun f hf φ = ∫ x in U, f x * φ x := rfl

lemma ofFun_eq (f : E → ℂ) (hf : LocInt U f) (φ : Test U) : ofFun f hf φ = ∫ x, f x * φ x :=
  integral_eq f φ φ.zero_off

omit [NormedSpace ℝ E] [Coord n E] in
lemma locInt_of_continuousOn [IsFiniteMeasureOnCompacts (volume : Measure E)] {f : E → ℂ}
    (h : ContinuousOn f U) : LocInt U f := fun _ hK hU => (h.mono hU).integrableOn_compact hK

end integral
end Arche.Lessons.Distributions.Shared
