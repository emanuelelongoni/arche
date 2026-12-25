import Arche.Developments.WithoutARuler.Claim6
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.affine.thales.without-a-ruler`, stated in the problem "What
are sixty kilometres per hour?". Times and distances are real vector spaces `T` and `D` of dimension 1.
-/

namespace Arche.Developments.WithoutARuler.Claim8

open Lessons.First.G1Affine.Thales (IsRatio)

section
variable {T D : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]

/-- The speed `d/τ`: the linear map from times to distances that sends `τ` to `d`. For `τ ≠ 0` there is
exactly one such map (`per_iff`). -/
noncomputable def per (d : D) (τ : T) : T →ₗ[ℝ] D := Classical.epsilon fun L => L τ = d

theorem per_apply {τ : T} (hτ : τ ≠ 0) (d : D) : per d τ τ = d := by
  obtain ⟨L, -, hL⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule ℝ T) →ₗ[ℝ] D)
    (fun h => hτ ((Submodule.mem_bot ℝ).1 h)) d
  exact Classical.epsilon_spec (p := fun L : T →ₗ[ℝ] D => L τ = d) ⟨L, hL⟩

/-- A linear map is known from its value at one time `τ ≠ 0`. -/
theorem ext_time (hT : Module.finrank ℝ T = 1) {τ : T} (hτ : τ ≠ 0) {L M : T →ₗ[ℝ] D}
    (h : L τ = M τ) : L = M := by
  ext σ
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' τ hτ).1 hT σ
  rw [map_smul, map_smul, h]

theorem per_iff (hT : Module.finrank ℝ T = 1) {τ : T} (hτ : τ ≠ 0) (d : D) (L : T →ₗ[ℝ] D) :
    L τ = d ↔ L = per d τ :=
  ⟨fun h => ext_time hT hτ (h.trans (per_apply hτ d).symm), fun h => h ▸ per_apply hτ d⟩

theorem per_smul_smul (hT : Module.finrank ℝ T = 1) {τ : T} (hτ : τ ≠ 0) (d : D) {t : ℝ}
    (ht : t ≠ 0) : per (t • d) (t • τ) = per d τ :=
  ((per_iff hT (smul_ne_zero ht hτ) (t • d) (per d τ)).1 (by rw [map_smul, per_apply hτ])).symm

end

/-- The claim `m8`. -/
theorem certificate (T D : Type*) [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    (hT : Module.finrank ℝ T = 1) (hD : Module.finrank ℝ D = 1) :
    -- exactly one linear map sends `τ` to `d`, and it is called `d/τ`
    (∀ (τ : T) (d : D), τ ≠ 0 →
      (∃! L : T →ₗ[ℝ] D, L τ = d) ∧ ∀ L : T →ₗ[ℝ] D, L τ = d ↔ L = per d τ) ∧
    -- `(td)/(tτ) = d/τ` and `d/τ + d'/τ = (d + d')/τ`
    (∀ (τ : T) (d : D) (t : ℝ), τ ≠ 0 → t ≠ 0 → per (t • d) (t • τ) = per d τ) ∧
    (∀ (τ : T) (d d' : D), τ ≠ 0 → per d τ + per d' τ = per (d + d') τ) ∧
    -- the speeds have dimension 1, and so they have ratios
    Module.finrank ℝ (T →ₗ[ℝ] D) = 1 ∧
    (∀ p q : T →ₗ[ℝ] D, q ≠ 0 → ∃! r : ℝ, p = r • q) ∧
    -- the ratio of 60 km in an hour to 100 m in a minute is 10
    (∀ (hour min : T) (km m : D), min ≠ 0 → m ≠ 0 → hour = (60 : ℝ) • min → km = (1000 : ℝ) • m →
      IsRatio (per ((60 : ℝ) • km) hour) (per ((100 : ℝ) • m) min) (10 : ℝ)) ∧
    -- the sun: `u` is an upright shift and `s` its shadow
    (∀ (u u' : T) (s s' : D) (t : ℝ), t ≠ 0 → u ≠ 0 → u' = t • u → s' = t • s →
      per s' u' = per s u) := by
  have : FiniteDimensional ℝ T := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ D := Module.finite_of_finrank_pos (by omega)
  have hTD : Module.finrank ℝ (T →ₗ[ℝ] D) = 1 := by rw [Module.finrank_linearMap, hT, hD]
  refine ⟨fun τ d hτ => ⟨⟨per d τ, per_apply hτ d, fun L => (per_iff hT hτ d L).1⟩,
    per_iff hT hτ d⟩, fun τ d t hτ ht => per_smul_smul hT hτ d ht, fun τ d d' hτ => ?_, hTD,
    fun p q hq => ?_, ?_, ?_⟩
  · rw [← per_iff hT hτ, LinearMap.add_apply, per_apply hτ, per_apply hτ]
  · obtain ⟨r, hr⟩ := Claim6.exists_ratio hTD hq p
    exact ⟨r, hr.2, fun s hs => IsRatio.unique ⟨hq, hs⟩ hr⟩
  · rintro hour min km m h0 h1 rfl rfl
    refine ⟨fun h => ?_, ?_⟩
    · have h2 := per_apply h0 ((100 : ℝ) • m)
      rw [h, LinearMap.zero_apply] at h2
      exact smul_ne_zero (by norm_num) h1 h2.symm
    · -- both maps send a minute to 1000 m
      rw [per_smul_smul hT h0 _ (by norm_num)]
      refine ((per_iff hT h0 _ _).1 ?_).symm
      rw [LinearMap.smul_apply, per_apply h0]
      module
  · rintro u u' s s' t ht hu rfl rfl
    exact per_smul_smul hT hu s ht

end Arche.Developments.WithoutARuler.Claim8
