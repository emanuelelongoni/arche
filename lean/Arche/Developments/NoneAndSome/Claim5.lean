import Arche.Lessons.First.W2Laws.WhichClasses
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.Rat

set_option autoImplicit false

namespace Arche.Developments.NoneAndSome.Claim5
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Laws.Preserved
open Arche.Lessons.First.W2Laws.WhichClasses (DescribedBy IsB)

/-!
Certificate for the claim `m5` of `dev.alg.laws.preserved.none-and-some`, the pause on fields.

`ringAlg R` is the ring `R` as an algebra with the keys `+`, `-`, `0`, `·`, `1`. `IsB A` says that the algebra
`A` with these keys is a field, that is `A = ringAlg F` for a field `F`. `DescribedBy E IsB` says that an
algebra is a field exactly if all identities of the set `E` hold in it.
-/

universe u x

/-- A homomorphism of rings respects the five keys. -/
def homOf {R S : Type u} [Ring R] [Ring S] (f : R →+* S) : Hom (ringAlg R) (ringAlg S) where
  toFun := f
  map_op
    | .add, _ => map_add f _ _
    | .neg, _ => map_neg f _
    | .zero, _ => map_zero f
    | .mul, _ => map_mul f _ _
    | .one, _ => map_one f

/-- An identity of `K` holds in `K × K`, since it holds in each component. -/
theorem holds_square {K : Type u} [Ring K] {X : Type x} {t t' : Term ringSig X}
    (h : Holds (ringAlg K) t t') : Holds (ringAlg (K × K)) t t' := by
  intro a
  have c (f : K × K →+* K) : f (value a t) = f (value a t') :=
    ((homOf f).map_value a t).trans ((h _).trans ((homOf f).map_value a t').symm)
  exact Prod.ext (c (RingHom.fst K K)) (c (RingHom.snd K K))

/-- In an algebra that is a field, a product is `0` only if a factor is. -/
theorem field_mul {A : Alg.{0, u} ringSig} (h : IsB A) (x y : A)
    (e : A.op .mul ![x, y] = A.op .zero Fin.elim0) :
    x = A.op .zero Fin.elim0 ∨ y = A.op .zero Fin.elim0 := by
  obtain ⟨F, _, rfl⟩ := h
  exact mul_eq_zero (M₀ := F).mp e

theorem square_not_field (K : Type u) [Field K] : ¬ IsB (ringAlg (K × K)) := by
  intro h
  have e : ((1, 0) : K × K) * (0, 1) = 0 := by simp
  rcases field_mul h ((1, 0) : K × K) ((0, 1) : K × K) e with e | e
  · exact one_ne_zero (α := K) (congrArg Prod.fst e)
  · exact one_ne_zero (α := K) (congrArg Prod.snd e)

/-- The integers in the rational numbers. -/
def integers : Subalg (ringAlg ℚ) where
  set := Set.range ((↑) : ℤ → ℚ)
  closed := by
    rintro (_ | _ | _ | _ | _) a h
    · obtain ⟨m, hm⟩ := h (0 : Fin 2)
      obtain ⟨n, hn⟩ := h (1 : Fin 2)
      exact ⟨m + n, (Int.cast_add m n).trans (congrArg₂ (fun x y : ℚ => x + y) hm hn)⟩
    · obtain ⟨m, hm⟩ := h (0 : Fin 1)
      exact ⟨-m, (Int.cast_neg m).trans (congrArg (fun x : ℚ => -x) hm)⟩
    · exact ⟨0, Int.cast_zero (R := ℚ)⟩
    · obtain ⟨m, hm⟩ := h (0 : Fin 2)
      obtain ⟨n, hn⟩ := h (1 : Fin 2)
      exact ⟨m * n, (Int.cast_mul m n).trans (congrArg₂ (fun x y : ℚ => x * y) hm hn)⟩
    · exact ⟨1, Int.cast_one (R := ℚ)⟩

/-- In a field to each `x ≠ 0` there is a `y` with `xy = 1`; for `2` there is none in the integers. -/
theorem integers_not_field : ¬ IsB integers.alg := by
  have key : ∀ A : Alg.{0, 0} ringSig, IsB A → ∀ x : A, x ≠ A.op .zero Fin.elim0 →
      ∃ y, A.op .mul ![x, y] = A.op .one Fin.elim0 := by
    rintro _ ⟨F, _, rfl⟩ x hx
    exact ⟨(x⁻¹ : F), mul_inv_cancel₀ (G₀ := F) hx⟩
  intro h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := key _ h ⟨(2 : ℚ), 2, rfl⟩
    fun e => two_ne_zero (α := ℚ) (congrArg Subtype.val e)
  have e : (2 : ℚ) * n = 1 := congrArg Subtype.val hn
  have e' : (2 : ℤ) * n = 1 := by exact_mod_cast e
  omega

/-- The claim `m5`. -/
theorem certificate :
    (∀ (K : Type u) [Field K],
      -- `K × K` satisfies every identity in `+`, `-`, `0`, `·`, `1` that holds in `K`
      (∀ (X : Type x) (t t' : Term ringSig X), Holds (ringAlg K) t t' →
        Holds (ringAlg (K × K)) t t') ∧
      -- `(1, 0)(0, 1) = (0, 0)`, and neither factor is `(0, 0)`
      (((1, 0) : K × K) * (0, 1) = (0, 0) ∧ ((1, 0) : K × K) ≠ (0, 0) ∧
        ((0, 1) : K × K) ≠ (0, 0)) ∧
      -- in a field a product is `0` only if a factor is, so `K × K` is not a field
      (∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) ∧
      ¬ IsField (K × K) ∧ ¬ IsB (ringAlg (K × K))) ∧
    -- no set of identities, finite or infinite, over any set of variables, has exactly the fields as its
    -- algebras
    (∀ (X : Type x) (E : Set (Term ringSig X × Term ringSig X)), ¬ DescribedBy E IsB.{u}) ∧
    -- the integers are a subalgebra of the rational numbers, which are a field, and are not a field
    (integers.set = Set.range ((↑) : ℤ → ℚ) ∧ IsB (ringAlg ℚ) ∧ ¬ IsB integers.alg ∧ ¬ IsField ℤ) := by
  refine ⟨fun K _ => ⟨fun X t t' => holds_square, ⟨by simp, by simp, by simp⟩,
    fun a b => mul_eq_zero.mp, fun h => ?_, square_not_field K⟩, fun X E h => ?_,
    rfl, ⟨ℚ, inferInstance, rfl⟩, integers_not_field, Int.not_isField⟩
  · let _ := h.toField
    rcases mul_eq_zero.mp (show ((1, 0) : K × K) * (0, 1) = 0 by simp) with e | e
    · exact one_ne_zero (α := K) (congrArg Prod.fst e)
    · exact one_ne_zero (α := K) (congrArg Prod.snd e)
  · refine square_not_field (ULift.{u} ℚ) ((h _).mpr fun e he => holds_square ?_)
    exact (h _).mp ⟨ULift.{u} ℚ, inferInstance, rfl⟩ e he

end Arche.Developments.NoneAndSome.Claim5
