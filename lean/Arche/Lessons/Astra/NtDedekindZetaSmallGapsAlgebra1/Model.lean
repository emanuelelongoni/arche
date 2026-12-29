import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Genus

/-! Pass between the actual ring of integers and its oriented quadratic-algebra presentation.
The map on ideals respects both class and absolute norm. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Model

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Arche.Lessons.GenusTheory.Shared
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

lemma model (h₂ : finrank ℚ K = 2) (hD : discr K < 0) :
    ∃ d k : ℤ, Disc d k ∧ discr K = d^2 - 4*k ∧ Nonempty (𝓞 K ≃+* R d k) := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨h₂⟩
  obtain ⟨a, b, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  have he : discr K = b^2 - 4*(-a) := by
    rw [NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr e.toRingEquiv,
      QuadraticAlgebra.discr_def]; ring
  refine ⟨b, -a, ⟨?_, he ▸ hD⟩, he, ?_⟩
  · rw [← he]
    exact NumberField.QuadraticField.isFundamentalDiscr_discr K
  · unfold R
    rw [neg_neg]
    exact ⟨e.toRingEquiv⟩

section Change
variable {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  (e : A ≃+* B)

def image (I : (Ideal A)⁰) : (Ideal B)⁰ :=
  ⟨I.val.map (e : A →+* B), mem_nonZeroDivisors_iff_ne_zero.mpr <|
    (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr (nonZeroDivisors.coe_ne_zero I)⟩

lemma image_class (I : (Ideal A)⁰) :
    ClassGroup.mk0 (image e I) = ClassGroup.mulEquiv e (ClassGroup.mk0 I) :=
  (ClassGroup.mulEquiv_mk0 e I).symm

lemma image_norm [Infinite A] [Infinite B] (I : (Ideal A)⁰) : absNorm (image e I).val = absNorm I.val := by
  rw [absNorm_apply, absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I.val (image e I).val e rfl).toEquiv).symm

lemma image_back (I : (Ideal B)⁰) : image e (image e.symm I) = I := by
  apply Subtype.ext
  change Ideal.map (e : A →+* B) (Ideal.map (e.symm : B →+* A) I.val) = I.val
  rw [Ideal.map_map]
  simp

end Change

lemma coprime_class (h₂ : finrank ℚ K = 2) (hD : discr K < 0) (c : Cl K) :
    ∃ I : Ideals K, ClassGroup.mk0 I = c ∧ (absNorm I.val).Coprime (discr K).natAbs := by
  obtain ⟨d,k,hd,he,⟨e⟩⟩ := model h₂ hD
  obtain ⟨J,hJ,hN⟩ := Genus.coprime_ideal (ClassGroup.mulEquiv e c)
  refine ⟨image e.symm J, (ClassGroup.mulEquiv e).injective ?_, ?_⟩
  · rw [← image_class, image_back, hJ]
  · rw [image_norm, he]
    exact hN

/-- A real character is unchanged under inversion, and hence is induced by a
quadratic Dirichlet character on every ideal of norm coprime to D. -/
theorem induce (h₂ : finrank ℚ K = 2) (hD : discr K < 0) (χ : X K) (hr : χ⁻¹ = χ) :
    ∃ ψ : DirichletCharacter ℂ (discr K).natAbs,
      (∀ n : ℕ, n.Coprime (discr K).natAbs → (ψ n)^2 = 1) ∧
      ∀ I : Ideals K, (absNorm I.val).Coprime (discr K).natAbs →
        ψ (absNorm I.val) = ev χ (ClassGroup.mk0 I) := by
  obtain ⟨d,k,hd,he,⟨e⟩⟩ := model h₂ hD
  let ρ := χ.comp (ClassGroup.mulEquiv e).symm.toMonoidHom
  have hρ : ρ⁻¹ = ρ := MonoidHom.ext fun c => DFunLike.congr_fun hr ((ClassGroup.mulEquiv e).symm c)
  obtain ⟨ψ, hs, hp, _⟩ := Genus.induce ρ hρ
  rw [he]
  refine ⟨ψ, hs, fun I hi => ?_⟩
  have h := hp (image e I) (by rwa [image_norm])
  rw [image_norm, image_class, show ρ (ClassGroup.mulEquiv e (ClassGroup.mk0 I)) = χ (ClassGroup.mk0 I)
    by exact congrArg χ ((ClassGroup.mulEquiv e).symm_apply_apply _)] at h
  exact h

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Model
