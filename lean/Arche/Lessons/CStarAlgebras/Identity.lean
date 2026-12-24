import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-!
# The algebra determines the norm

`ana.cstar.identity`. A C*-algebra is complex, unital and not `0`. Mathlib's results that star
homomorphisms are contractive or isometric are not used.
-/

namespace Arche.Lessons.CStarAlgebras.Identity

open Polynomial

/-- `N` is a norm that makes the complex *-algebra `A` a C*-algebra (`ana.banach-algebras.c-star`).
Completeness is said with Cauchy sequences. -/
structure IsCStarNorm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (N : A → ℝ) : Prop where
  add_le : ∀ a b, N (a + b) ≤ N a + N b
  smul : ∀ (z : ℂ) a, N (z • a) = ‖z‖ * N a
  eq_zero : ∀ a, N a = 0 → a = 0
  mul_le : ∀ a b, N (a * b) ≤ N a * N b
  one : N 1 = 1
  star_mul_self : ∀ a, N (star a * a) = N a ^ 2
  complete : ∀ u : ℕ → A, (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, N (u m - u n) < ε) →
    ∃ a, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, N (u n - a) < ε

section Norm

variable {A : Type*} [CStarAlgebra A]

/-- Step 1. The formula for the norm. -/
theorem norm_sq_isGreatest [Nontrivial A] (a : A) :
    IsGreatest {r : ℝ | ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ A z - star a * a) ∧ r = ‖z‖}
      (‖a‖ ^ 2) := by
  have hh : IsSelfAdjoint (star a * a) := .star_mul_self a
  have e : ‖star a * a‖ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  have hr : spectralRadius ℂ (star a * a) = ‖star a * a‖ₑ := hh.spectralRadius_eq_nnNorm
  constructor
  · obtain ⟨z, hz, h⟩ := spectrum.exists_eNorm_eq_spectralRadius (star a * a)
    refine ⟨z, hz, ?_⟩
    rw [hr] at h
    rw [← e]
    simpa using (congrArg ENNReal.toReal h).symm
  · rintro r ⟨z, hz, rfl⟩
    rw [← e]
    exact spectrum.norm_le_norm_of_mem hz

/-- Every compact set of real numbers: continuous functions are uniform limits of polynomials. -/
theorem exists_polynomial {s : Set ℝ} (hs : IsCompact s) {f : ℝ → ℝ} (hf : ContinuousOn f s)
    {ε : ℝ} (hε : 0 < ε) : ∃ p : ℝ[X], ∀ x ∈ s, ‖p.eval x - f x‖ ≤ ε := by
  have := isCompact_iff_compactSpace.mp hs
  obtain ⟨⟨g, hg⟩, h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (polynomialFunctions s) (polynomialFunctions_separatesPoints s) ⟨_, hf.domRestrict⟩ ε hε
  rw [← SetLike.mem_coe, polynomialFunctions_coe] at hg
  obtain ⟨p, rfl⟩ := hg
  refine ⟨p, fun x hx => ?_⟩
  exact ((ContinuousMap.norm_coe_le_norm _ (⟨x, hx⟩ : s)).trans h.le)

end Norm

section Unique

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The C*-algebra with the norm `N`. -/
@[reducible] noncomputable def IsCStarNorm.toCStarAlgebra {N : A → ℝ} (h : IsCStarNorm N) :
    CStarAlgebra A :=
  let R : RingNorm A :=
    { toFun := N
      map_zero' := by simpa using h.smul 0 0
      add_le' := h.add_le
      neg' := fun a => by simpa using h.smul (-1) a
      mul_le' := h.mul_le
      eq_zero_of_map_eq_zero' := h.eq_zero }
  let i1 : NormedRing A := R.toNormedRing
  have hN : ∀ a : A, ‖a‖ = N a := fun _ => rfl
  let i2 : NormedAlgebra ℂ A :=
    { (inferInstance : Algebra ℂ A) with norm_smul_le := fun z a => (h.smul z a).le }
  have i3 : CStarRing A := ⟨fun a => by rw [hN, hN, h.star_mul_self, sq]⟩
  have i4 : CompleteSpace A := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨a, ha⟩ := h.complete u fun ε hε => by
      obtain ⟨n₀, hn⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨n₀, fun m hm n hn' => by simpa [dist_eq_norm, hN] using hn m hm n hn'⟩
    refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨n₀, hn⟩ := ha ε hε
    exact ⟨n₀, fun n hn' => by simpa [dist_eq_norm, hN] using hn n hn'⟩
  { i1, i2, i3, i4, (inferInstance : StarRing A), (inferInstance : StarModule ℂ A) with }

/-- The formula of the first step for a norm given as a function. -/
theorem IsCStarNorm.isGreatest [Nontrivial A] {N : A → ℝ} (h : IsCStarNorm N) (a : A) :
    IsGreatest {r : ℝ | ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ A z - star a * a) ∧ r = ‖z‖}
      (N a ^ 2) :=
  @norm_sq_isGreatest A h.toCStarAlgebra _ a

/-- Two norms that make one complex *-algebra a C*-algebra are equal. -/
theorem IsCStarNorm.unique [Nontrivial A] {N M : A → ℝ} (hN : IsCStarNorm N)
    (hM : IsCStarNorm M) : N = M := by
  have pos : ∀ {L : A → ℝ}, IsCStarNorm L → ∀ a, 0 ≤ L a := fun {L} h a => by
    have h0 : L 0 = 0 := by simpa using h.smul 0 0
    have hn : L (-a) = L a := by simpa using h.smul (-1) a
    have := h.add_le a (-a)
    rw [add_neg_cancel, h0, hn] at this
    linarith
  funext a
  exact (sq_eq_sq₀ (pos hN a) (pos hM a)).mp ((hN.isGreatest a).unique (hM.isGreatest a))

end Unique

section Homs

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (π : A →⋆ₐ[ℂ] B)

/-- Step 2, first half. A homomorphism makes the spectrum smaller. -/
theorem spectrum_subset (a : A) : spectrum ℂ (π a) ⊆ spectrum ℂ a := by
  intro z hz hu
  refine hz ?_
  have := IsUnit.map π hu
  rwa [map_sub, AlgHomClass.commutes] at this

/-- Step 2, second half. A homomorphism does not increase the norm. -/
theorem norm_le [Nontrivial A] [Nontrivial B] (a : A) : ‖π a‖ ≤ ‖a‖ := by
  obtain ⟨z, hz, h⟩ := (norm_sq_isGreatest (π a)).1
  rw [← map_star, ← map_mul] at hz
  have := (norm_sq_isGreatest a).2 ⟨z, spectrum_subset π _ hz, rfl⟩
  rw [← h] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem real_spectrum_subset (a : A) : spectrum ℝ (π a) ⊆ spectrum ℝ a := by
  intro z hz hu
  refine hz ?_
  have := IsUnit.map π hu
  rwa [map_sub, IsScalarTower.algebraMap_apply ℝ ℂ A, AlgHomClass.commutes,
    ← IsScalarTower.algebraMap_apply ℝ ℂ B] at this

theorem map_polynomial (h : A) (p : ℝ[X]) : π (aeval h p) = aeval (π h) p :=
  (Polynomial.aeval_algHom_apply (π.toAlgHom.restrictScalars ℝ) h p).symm

/-- Step 3. A homomorphism respects continuous functions of a self-adjoint element. -/
theorem map_function [Nontrivial A] [Nontrivial B] {h : A} (hh : IsSelfAdjoint h) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ h)) : π (cfc f h) = cfc f (π h) := by
  have hh' : IsSelfAdjoint (π h) := hh.map π
  have hs := real_spectrum_subset π h
  have key : ∀ ε > 0, ‖π (cfc f h) - cfc f (π h)‖ ≤ 2 * ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) h) hf hε
    have h1 : ‖aeval h p - cfc f h‖ ≤ ε := by
      rw [← cfc_polynomial p h, ← cfc_sub p.eval f h]
      exact norm_cfc_le hε.le hp
    have h2 : ‖aeval (π h) p - cfc f (π h)‖ ≤ ε := by
      have := hf.mono hs
      rw [← cfc_polynomial p (π h), ← cfc_sub p.eval f (π h)]
      exact norm_cfc_le hε.le fun x hx => hp x (hs hx)
    have h3 : ‖π (cfc f h) - aeval (π h) p‖ ≤ ε := by
      rw [← map_polynomial, ← map_sub]
      exact (norm_le π _).trans (by rwa [norm_sub_rev])
    calc _ ≤ ‖π (cfc f h) - aeval (π h) p‖ + ‖aeval (π h) p - cfc f (π h)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ε := by linarith
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  linarith [key (ε / 2) (by positivity)]

/-- An injective homomorphism does not change the spectrum of a self-adjoint element. -/
theorem spectrum_eq [Nontrivial A] [Nontrivial B] (hπ : Function.Injective π) {h : A}
    (hh : IsSelfAdjoint h) : spectrum ℂ (π h) = spectrum ℂ h := by
  have hh' : IsSelfAdjoint (π h) := hh.map π
  have real : spectrum ℝ (π h) = spectrum ℝ h := by
    refine (real_spectrum_subset π h).antisymm fun l hl => ?_
    by_contra hn
    have hc := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (π h)).isClosed
    have hne : (spectrum ℝ (π h)).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty _ hh'
    set d := Metric.infDist l (spectrum ℝ (π h)) with hd
    have hd0 : 0 < d := (hc.notMem_iff_infDist_pos hne).mp hn
    let f : ℝ → ℝ := fun x => Metric.infDist x (spectrum ℝ (π h)) / d
    have hf : Continuous f := (Metric.continuous_infDist_pt _).div_const _
    have h0 : cfc f (π h) = 0 := by
      rw [← cfc_const_zero ℝ (π h)]
      exact cfc_congr fun x hx => by simp [f, Metric.infDist_zero_of_mem hx]
    have h1 : cfc f h = 0 := hπ (by rw [map_function π hh hf.continuousOn, h0, map_zero])
    have h2 := norm_apply_le_norm_cfc f h hl hf.continuousOn
    rw [h1, norm_zero] at h2
    have : f l = 1 := div_self hd0.ne'
    rw [this] at h2
    norm_num at h2
  rw [← hh.spectrumRestricts.algebraMap_image, ← hh'.spectrumRestricts.algebraMap_image, real]

/-- Step 4. An injective homomorphism keeps the norm. -/
theorem norm_eq [Nontrivial A] [Nontrivial B] (hπ : Function.Injective π) (a : A) :
    ‖π a‖ = ‖a‖ := by
  have h1 := norm_sq_isGreatest (π a)
  have h2 := norm_sq_isGreatest a
  have hs := spectrum_eq π hπ (IsSelfAdjoint.star_mul_self a)
  rw [map_mul, map_star] at hs
  have : {r : ℝ | ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ B z - star (π a) * π a) ∧ r = ‖z‖} =
      {r : ℝ | ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ A z - star a * a) ∧ r = ‖z‖} := by
    ext r
    exact exists_congr fun z => and_congr_left fun _ => Set.ext_iff.mp hs z
  rw [this] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.unique h2)

theorem isClosed_range_of_norm_eq (h : ∀ a, ‖π a‖ = ‖a‖) : IsClosed (Set.range π) :=
  (AddMonoidHomClass.isometry_of_norm π h).isClosedEmbedding.isClosed_range

end Homs

/-- `ana.cstar.identity.proof`, parts (a), (b) and (c). -/
theorem identity :
    (∀ (A : Type*) [CStarAlgebra A] [Nontrivial A] (a : A),
      IsGreatest {r : ℝ | ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ A z - star a * a) ∧ r = ‖z‖}
        (‖a‖ ^ 2)) ∧
    (∀ (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Nontrivial A]
      (N M : A → ℝ), IsCStarNorm N → IsCStarNorm M → N = M) ∧
    (∀ (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] [Nontrivial A] [Nontrivial B]
      (π : A →⋆ₐ[ℂ] B), (∀ a, ‖π a‖ ≤ ‖a‖) ∧
        (Function.Injective π → (∀ a, ‖π a‖ = ‖a‖) ∧ IsClosed (Set.range π))) :=
  ⟨fun _ _ _ => norm_sq_isGreatest, fun _ _ _ _ _ _ _ _ => IsCStarNorm.unique,
    fun _ _ _ _ _ _ π => ⟨norm_le π, fun h =>
      ⟨norm_eq π h, isClosed_range_of_norm_eq π (norm_eq π h)⟩⟩⟩

end Arche.Lessons.CStarAlgebras.Identity
