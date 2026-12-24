import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic

/-!
# The universal property of a derivation, and derivations of a quotient ring
-/

namespace Arche.Lessons.Differentials

open KaehlerDifferential

universe u v w m

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The universal property of `ring.differentials.kaehler` (a) for a derivation `d : B → W`:
every `A`-derivation `D : B → M` is `l ∘ d` for exactly one linear map `l`. -/
def IsUniversal {W : Type w} [AddCommGroup W] [Module A W] [Module B W]
    (d : Derivation A B W) : Prop :=
  ∀ (M : Type m) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (D : Derivation A B M), ∃! l : W →ₗ[B] M, ∀ b, l (d b) = D b

/-- Two universal derivations: exactly one isomorphism of the modules respects them. -/
theorem IsUniversal.existsUnique_equiv {W W' : Type w} [AddCommGroup W] [Module A W] [Module B W]
    [IsScalarTower A B W] [AddCommGroup W'] [Module A W'] [Module B W'] [IsScalarTower A B W']
    {d : Derivation A B W} {d' : Derivation A B W'}
    (h : IsUniversal.{u, v, w, w} d) (h' : IsUniversal.{u, v, w, w} d') :
    ∃! e : W ≃ₗ[B] W', ∀ b, e (d b) = d' b := by
  obtain ⟨l, hl, hlu⟩ := h W' d'
  obtain ⟨l', hl', -⟩ := h' W d
  have h1 : l'.comp l = LinearMap.id :=
    (h W d).unique (fun b => by rw [LinearMap.comp_apply, hl, hl']) (fun b => rfl)
  have h2 : l.comp l' = LinearMap.id :=
    (h' W' d').unique (fun b => by rw [LinearMap.comp_apply, hl', hl]) (fun b => rfl)
  exact ⟨LinearEquiv.ofLinearMap l l' h2 h1, hl, fun e he =>
    LinearEquiv.toLinearMap_injective (hlu e.toLinearMap he)⟩

/-- Mathlib's module `Ω[B⁄A]` has the universal property. -/
theorem isUniversal_D : IsUniversal.{u, v, v, m} (KaehlerDifferential.D A B) := fun _ _ _ _ _ D =>
  ⟨D.liftKaehlerDifferential, fun b => D.liftKaehlerDifferential_comp_D b, fun _ hl =>
    Derivation.liftKaehlerDifferential_unique _ _
      (Derivation.ext fun b => (hl b).trans (D.liftKaehlerDifferential_comp_D b).symm)⟩

/-- A module with a universal derivation is `Ω[B⁄A]`. -/
theorem IsUniversal.equiv {W : Type v} [AddCommGroup W] [Module A W] [Module B W]
    [IsScalarTower A B W] {d : Derivation A B W} (h : IsUniversal.{u, v, v, v} d) :
    ∃ e : Ω[B⁄A] ≃ₗ[B] W, ∀ b, e (KaehlerDifferential.D A B b) = d b :=
  (isUniversal_D.existsUnique_equiv h).exists

/-- A derivation of `B` that is `0` on `I` is a derivation of `B/I`. -/
theorem exists_quotient_derivation {I : Ideal B} {M : Type m} [AddCommGroup M] [Module A M]
    [Module B M] [Module (B ⧸ I) M] [IsScalarTower B (B ⧸ I) M]
    (D : Derivation A B M) (h : ∀ f ∈ I, D f = 0) :
    ∃ D' : Derivation A (B ⧸ I) M, ∀ b, D' (Ideal.Quotient.mk I b) = D b := by
  have hs (b : B) (m : M) : Ideal.Quotient.mk I b • m = b • m := algebraMap_smul (B ⧸ I) b m
  let l : (B ⧸ I) →ₗ[A] M :=
    ((I.restrictScalars A).liftQ D.toLinearMap fun f hf => h f hf)
  have hl (b : B) : l (Ideal.Quotient.mk I b) = D b := rfl
  refine ⟨Derivation.mk' l fun x y => ?_, hl⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, hl, hl, hl, hs, hs, D.leibniz]

/-- A derivation of `B/I`, regarded as a derivation of `B`. -/
theorem exists_comp_quotient {I : Ideal B} {M : Type m} [AddCommGroup M] [Module A M]
    [Module B M] [Module (B ⧸ I) M] [IsScalarTower B (B ⧸ I) M]
    (D : Derivation A (B ⧸ I) M) :
    ∃ D' : Derivation A B M, ∀ b, D' b = D (Ideal.Quotient.mk I b) := by
  have hs (b : B) (m : M) : Ideal.Quotient.mk I b • m = b • m := algebraMap_smul (B ⧸ I) b m
  refine ⟨Derivation.mk' (D.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ A I).toLinearMap) fun x y => ?_,
    fun b => rfl⟩
  change D (Ideal.Quotient.mk I (x * y)) = x • D (Ideal.Quotient.mk I y) + y • D (Ideal.Quotient.mk I x)
  rw [map_mul, D.leibniz, hs, hs]

end Arche.Lessons.Differentials
