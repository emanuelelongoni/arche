import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.ULift

set_option autoImplicit false

namespace Arche.Developments.RuleForEveryone.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.natural.power-maps.a-rule-for-everyone`, stated in the answer to
"The same for rings". The rings are commutative, with `1`, in any universe `u`, and the homomorphisms send
`1` to `1`. `ℤ[t]` is Mathlib's `Polynomial ℤ`, with `t = X`, and `p(x)` is `Polynomial.aeval x p`.
-/

open CategoryTheory Polynomial

universe u

/-- The functor that sends a commutative ring to the set of its elements. -/
abbrev U : CommRingCat.{u} ⥤ Type u := forget CommRingCat.{u}

/-- The homomorphism `ℤ[t] → R` that puts `x` in the place of `t`. -/
noncomputable def put {R : Type u} [CommRing R] (x : R) : ℤ[X] →+* R := (aeval x).toRingHom

theorem put_X {R : Type u} [CommRing R] (x : R) : put x X = x := aeval_X x

/-- It is the only one that sends `t` to `x`. -/
theorem put_unique {R : Type u} [CommRing R] {x : R} (h : ℤ[X] →+* R) (hx : h X = x) : h = put x :=
  Polynomial.ringHom_ext' (RingHom.ext_int _ _) (hx.trans (put_X x).symm)

/-- The rule `x ↦ p(x)`. It is natural because `f(p(x)) = p(f(x))`. -/
noncomputable def rule (p : ℤ[X]) : U.{u} ⟶ U.{u} where
  app R := TypeCat.ofHom fun x : R => put x p
  naturality R S f := by
    ext x
    have h : f.hom.comp (put x) = put (f x) := put_unique _ (congrArg f (put_X x))
    exact (DFunLike.congr_fun h p).symm

/-- The ring `ℤ[t]` in the universe `u`. -/
noncomputable abbrev Poly : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ[X])

/-- The answer for `t`. -/
noncomputable def answer (α : U.{u} ⟶ U.{u}) : ℤ[X] := ULift.down (α.app Poly (⟨X⟩ : ULift.{u} ℤ[X]))

/-- If the answer for `t` is `p`, the answer for `x` is `p(x)`. -/
theorem decided (α : U.{u} ⟶ U.{u}) (R : CommRingCat.{u}) (x : R) : α.app R x = put x (answer α) := by
  let h : Poly.{u} ⟶ R := CommRingCat.ofHom ((put x).comp ULift.ringEquiv.toRingHom)
  have natural : α.app R (put x X) = put x (answer α) :=
    ConcreteCategory.congr_hom (α.naturality h) (⟨X⟩ : ULift.{u} ℤ[X])
  rwa [put_X] at natural

/-- The answer of `p` for `t` is `p` itself. -/
theorem answer_rule (p : ℤ[X]) : answer (rule.{u} p) = p := by
  let up : ℤ[X] →+* ULift.{u} ℤ[X] := ULift.ringEquiv.symm.toRingHom
  have h : up = put ⟨X⟩ := put_unique up rfl
  exact congrArg ULift.down (DFunLike.congr_fun h p).symm

/-- Claim `m6`. For each `x` in a commutative ring `R` exactly one homomorphism `ℤ[t] → R` sends `t` to `x`,
and it sends `p` to `p(x)`. The rules `x ↦ p(x)` are natural, and each natural transformation from `U` to
`U` is of this form for exactly one `p`, namely its answer for `t`. -/
theorem certificate :
    (∀ (R : Type u) [CommRing R] (x : R),
      (∃! h : ℤ[X] →+* R, h X = x) ∧ ∀ h : ℤ[X] →+* R, h X = x → ∀ p, h p = aeval x p) ∧
    (∀ (p : ℤ[X]) (R : CommRingCat.{u}) (x : R), (rule p).app R x = aeval x p) ∧
    Function.Bijective (rule.{u}) ∧
    (∀ α : U.{u} ⟶ U.{u}, ∃! p : ℤ[X], ∀ (R : CommRingCat.{u}) (x : R), α.app R x = aeval x p) ∧
    ∀ (α : U.{u} ⟶ U.{u}) (R : CommRingCat.{u}) (x : R), α.app R x = aeval x (answer α) := by
  have ext (α : U.{u} ⟶ U.{u}) (p : ℤ[X])
      (h : ∀ (R : CommRingCat.{u}) (x : R), α.app R x = aeval x p) : rule p = α := by
    ext R x
    exact (h R x).symm
  refine ⟨fun R _ x => ⟨⟨put x, put_X x, fun h hh => put_unique h hh⟩,
      fun h hh p => DFunLike.congr_fun (put_unique h hh) p⟩, fun _ _ _ => rfl,
    ⟨Function.LeftInverse.injective answer_rule, fun α => ⟨answer α, ext α _ (decided α)⟩⟩,
    fun α => ⟨answer α, decided α, fun p hp => ?_⟩, decided⟩
  rw [← ext α p hp, answer_rule]

end Arche.Developments.RuleForEveryone.Claim6
