import Arche.Lessons.Schemes.SharedB
import Arche.Lessons.Schemes.Functor
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Real.Cardinality

/-!
Different schemes with one point, for the atom `geo.schemes.false-points.witness`.
-/

namespace Arche.Lessons.Schemes.FalsePoints

open AlgebraicGeometry CategoryTheory TopologicalSpace SharedB DualNumber

universe u

/-- The claim `geo.schemes.false-points`. -/
def Claim : Prop := ∀ X Y : Scheme.{u}, Nonempty (X ≃ₜ Y) → Nonempty (X ≅ Y)

/-- A field has only one prime ideal. -/
@[instance_reducible] noncomputable def pointOfField (K : Type u) [Field K] : Unique (Spec (.of K)) where
  default := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  uniq p := PrimeSpectrum.ext ((Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top)

/-- The dual numbers have only one prime ideal, namely `(ε)`. -/
@[instance_reducible] noncomputable def pointOfDual (K : Type u) [Field K] : Unique (Spec (.of K[ε])) :=
  have := dual_isLocalRing (K := K)
  { default := (IsLocalRing.closedPoint K[ε] : PrimeSpectrum K[ε])
    uniq := fun p => PrimeSpectrum.ext
      ((dual_prime _ p.isPrime).1.trans (dual_prime _ (IsLocalRing.closedPoint K[ε]).isPrime).1.symm) }

/-- Two spaces with one point are homeomorphic. -/
theorem homeomorphic {X Y : Scheme.{u}} (hX : Unique X) (hY : Unique Y) : Nonempty (X ≃ₜ Y) :=
  ⟨{ toEquiv := Equiv.ofUnique X Y
     continuous_toFun := continuous_of_const fun _ _ => Subsingleton.elim _ _
     continuous_invFun := continuous_of_const fun _ _ => Subsingleton.elim _ _ }⟩

/-- An isomorphism of schemes gives an isomorphism of the rings of global sections. -/
noncomputable def ringsOfIso {A B : CommRingCat.{u}} (e : Spec A ≅ Spec B) : A ≃+* B :=
  (globalSections A).symm.trans
    ((Scheme.Γ.mapIso e.symm.op).commRingCatIsoToRingEquiv.trans (globalSections B))

/-- A countable and an uncountable field have spectra that are not isomorphic. -/
theorem not_iso (K L : Type u) [Field K] [Field L] [Countable K] [Uncountable L] :
    ¬ Nonempty (Spec (.of K) ≅ Spec (.of L)) := fun ⟨e⟩ =>
  not_countable (α := L) (ringsOfIso e).symm.injective.countable

/-- The dual numbers have the nilpotent element `ε ≠ 0`, and a field has none. -/
theorem dual_not_iso (K L : Type u) [Field K] [Field L] :
    ¬ Nonempty (Spec (.of K[ε]) ≅ Spec (.of L)) := by
  rintro ⟨e⟩
  let r : K[ε] ≃+* L := ringsOfIso e
  have : r ε * r ε = 0 := by rw [← map_mul, eps_mul_eps, map_zero]
  have zero : (ε : K[ε]) = 0 := (map_eq_zero_iff r r.injective).mp (mul_self_eq_zero.mp this)
  exact one_ne_zero (congrArg TrivSqZeroExt.snd zero : (1 : K) = 0)

/-- What is true: affine schemes with isomorphic rings of global sections are isomorphic. -/
theorem affine_determined (X Y : Scheme.{u}) (hX : ∃ A : CommRingCat.{u}, Nonempty (X ≅ Spec A))
    (hY : ∃ A : CommRingCat.{u}, Nonempty (Y ≅ Spec A)) (r : Γ(X, ⊤) ≃+* Γ(Y, ⊤)) :
    Nonempty (X ≅ Y) := by
  have := (Functor.isAffine_iff X).mp hX
  have := (Functor.isAffine_iff Y).mp hY
  exact ⟨asIso (Functor.ofRingHom (𝟙 Γ(X, ⊤))) ≪≫ Scheme.Spec.mapIso r.toCommRingCatIso.symm.op ≪≫
    (asIso (Functor.ofRingHom (𝟙 Γ(Y, ⊤)))).symm⟩

/-- geo.schemes.false-points.witness. -/
theorem witness :
    (Nonempty (Unique (Spec (.of ℚ))) ∧ Nonempty (Unique (Spec (.of ℝ))) ∧
      Nonempty (Spec (.of ℚ) ≃ₜ Spec (.of ℝ)) ∧ ¬ Nonempty (Spec (.of ℚ) ≅ Spec (.of ℝ))) ∧
    (Nonempty (Unique (Spec (.of ℚ[ε]))) ∧
      (∀ p : Spec (.of ℚ[ε]), p.asIdeal = Ideal.span {ε}) ∧
      ∀ (L : Type) [Field L], Nonempty (Spec (.of ℚ[ε]) ≃ₜ Spec (.of L)) ∧
        ¬ Nonempty (Spec (.of ℚ[ε]) ≅ Spec (.of L))) ∧
    ¬ Claim.{u} ∧
    ∀ X Y : Scheme.{u}, (∃ A : CommRingCat.{u}, Nonempty (X ≅ Spec A)) →
      (∃ A : CommRingCat.{u}, Nonempty (Y ≅ Spec A)) →
      Nonempty (Γ(X, ⊤) ≃+* Γ(Y, ⊤)) → Nonempty (X ≅ Y) := by
  refine ⟨⟨⟨pointOfField ℚ⟩, ⟨pointOfField ℝ⟩, homeomorphic (pointOfField ℚ) (pointOfField ℝ),
    not_iso ℚ ℝ⟩, ⟨⟨pointOfDual ℚ⟩, fun p => (dual_prime _ p.isPrime).1, fun L _ =>
      ⟨homeomorphic (pointOfDual ℚ) (pointOfField L), dual_not_iso ℚ L⟩⟩, fun claim => ?_,
    fun X Y hX hY ⟨r⟩ => affine_determined X Y hX hY r⟩
  exact not_iso (ULift.{u} ℚ) (ULift.{u} ℝ)
    (claim _ _ (homeomorphic (pointOfField _) (pointOfField _)))

end Arche.Lessons.Schemes.FalsePoints
