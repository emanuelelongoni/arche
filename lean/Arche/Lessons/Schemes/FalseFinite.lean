import Arche.Lessons.Schemes.Finite
import Arche.Lessons.Schemes.Reduced
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Field.ULift

/-!
The line without its origin, for the atom `geo.schemes.false-finite.witness`.
-/

namespace Arche.Lessons.Schemes.FalseFinite

open AlgebraicGeometry CategoryTheory TopologicalSpace SharedB Polynomial LaurentPolynomial

universe u

/-- The claim `geo.schemes.false-finite`. -/
def Claim : Prop := ∀ {X Y : Scheme.{u}} (F : Y ⟶ X), IsAffine X → IsAffine Y →
  (∀ x : X, (F ⁻¹' {x}).Finite) → ∀ Z : Set Y, IsClosed Z → IsClosed (F '' Z)

variable (K : Type u) [Field K]

/-- The ring map `K[x] → K[x, x⁻¹]`. -/
noncomputable abbrev incl : CommRingCat.of K[X] ⟶ CommRingCat.of K[T;T⁻¹] :=
  CommRingCat.ofHom (algebraMap K[X] K[T;T⁻¹])

/-- The morphism `F : Spec K[x, x⁻¹] → Spec K[x]`. -/
noncomputable abbrev F : Spec (.of K[T;T⁻¹]) ⟶ Spec (.of K[X]) := Spec.map (incl K)

/-- `F` is the inclusion of an open subset. -/
theorem openImmersion : IsOpenImmersion (F K) :=
  IsOpenImmersion.of_isLocalization (X : K[X])

/-- `F` is injective. -/
theorem injective : Function.Injective (F K) :=
  PrimeSpectrum.localization_comap_injective K[T;T⁻¹] (Submonoid.powers (X : K[X]))

/-- The image of `F` is `D(x)`. -/
theorem image : F K '' Set.univ = (PrimeSpectrum.basicOpen (X : K[X]) : Set (PrimeSpectrum K[X])) := by
  rw [Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range K[T;T⁻¹] (X : K[X])

/-- The point `(x)`. -/
noncomputable def origin : PrimeSpectrum K[X] := ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩

/-- The image of `F` is not closed, because the line is irreducible. -/
theorem image_not_closed : ¬ IsClosed (F K '' Set.univ) := by
  intro closed
  have irr : Irreducible (Spec (.of K[X])) :=
    ((Reduced.partB _).mp ((Reduced.spec_integral (.of K[X])).mpr
      (inferInstanceAs (IsDomain K[X])))).2
  let D : (Spec (.of K[X])).Opens := PrimeSpectrum.basicOpen (X : K[X])
  let C : (Spec (.of K[X])).Opens := ⟨(F K '' Set.univ)ᶜ, closed.isOpen_compl⟩
  have hD : ∃ p, p ∈ D := by
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K[X]), fun h => X_ne_zero (R := K) h⟩
  have hC : ∃ p, p ∈ C := by
    refine ⟨origin K, fun h => ?_⟩
    rw [image] at h
    exact h (Ideal.mem_span_singleton_self X)
  obtain ⟨p, hp, hp'⟩ := irr.2 D C hD hC
  exact hp' ((image K).ge hp)

/-- The powers of `x⁻¹` have no common denominator, so `K[x, x⁻¹]` is not finitely generated. -/
theorem not_finite_module : ¬ Module.Finite K[X] K[T;T⁻¹] := by
  rintro ⟨s, hs⟩
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers (X : K[X])) s
  -- `x ^ n` is a common denominator of all elements
  have all (f : K[T;T⁻¹]) : ∃ p : K[X], toLaurent p = T n * f := by
    have mem : f ∈ Submodule.span K[X] (s : Set K[T;T⁻¹]) := hs ▸ Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p, hp⟩ := hn f hf
      refine ⟨p, ?_⟩
      have : toLaurent p = toLaurent (X ^ n) * f :=
        hp.trans (Algebra.smul_def (X ^ n : K[X]) f)
      rw [this, toLaurent_X_pow]
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, hp⟩ := hf
      obtain ⟨q, hq⟩ := hg
      exact ⟨p + q, by rw [map_add, hp, hq, mul_add]⟩
    | smul a f _ hf =>
      obtain ⟨p, hp⟩ := hf
      refine ⟨a * p, ?_⟩
      rw [map_mul, hp, Algebra.smul_def, algebraMap_eq_toLaurent]; ring
  obtain ⟨p, hp⟩ := all (T (-(n + 1 : ℤ)))
  have inv : p * X = 1 := by
    apply toLaurent_injective
    rw [map_mul, hp, toLaurent_X, ← T_add, ← T_add, map_one, ← T_zero]
    congr 1; ring
  have := congrArg (Polynomial.eval 0) inv
  simp at this

/-- geo.schemes.false-finite.witness. -/
theorem witness :
    (∀ (K : Type u) [Field K],
      (IsOpenImmersion (F K) ∧ Function.Injective (F K) ∧ ∀ x, (F K ⁻¹' {x}).Finite) ∧
      (F K '' Set.univ = (PrimeSpectrum.basicOpen (X : K[X]) : Set (PrimeSpectrum K[X])) ∧
        ¬ IsClosed (F K '' Set.univ)) ∧
      ¬ Finite.IsFiniteMorphism (F K) ∧ ¬ Module.Finite K[X] K[T;T⁻¹]) ∧
    ¬ Claim.{u} := by
  have fib (K : Type u) [Field K] (x) : (F K ⁻¹' {x}).Finite :=
    Set.Subsingleton.finite fun _ ha _ hb => injective K (ha.trans hb.symm)
  refine ⟨fun K _ => ⟨⟨openImmersion K, injective K, fib K⟩, ⟨image K, image_not_closed K⟩, fun fin => ?_,
    not_finite_module K⟩, fun claim => ?_⟩
  · exact image_not_closed K ((Finite.finite_morphisms.1 (F K) fin).1 _ isClosed_univ)
  · exact image_not_closed (ULift.{u} ℚ)
      (claim (F _) inferInstance inferInstance (fib _) _ isClosed_univ)

end Arche.Lessons.Schemes.FalseFinite
