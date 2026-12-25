import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.WholeEuros.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.universal.unique.whole-euros`, the problem "Best groups on
both sides". `→*` are the homomorphisms of monoids: they keep products and the neutral element. `Mˣ` is
the group of the invertible elements of the monoid `M` and `Units.coeHom M` its inclusion in `M`.
`Multiplicative ℕ` is the monoid of the numbers `0, 1, 2, …` with addition, and `Multiplicative ℤ` the
group of the integers.
-/

universe u v

/-- The pair `(X, u)` is the best homomorphism from `M` to a group: every homomorphism from `M` to a
group is `u`, followed by exactly one homomorphism. -/
def BestTo {M : Type u} [Monoid M] {X : Type u} [Group X] (i : M →* X) : Prop :=
  ∀ (B : Type v) [Group B] (f : M →* B), ∃! h : X →* B, f = h.comp i

/-- The pair `(Y, v)` is the best homomorphism from a group to `M`: every homomorphism from a group to
`M` is exactly one homomorphism to `Y`, followed by `v`. -/
def BestFrom {M : Type u} [Monoid M] {Y : Type u} [Group Y] (i : Y →* M) : Prop :=
  ∀ (B : Type v) [Group B] (f : B →* M), ∃! h : B →* Y, f = i.comp h

/-- The inclusion of `0, 1, 2, …` in the integers. -/
def inclusion : Multiplicative ℕ →* Multiplicative ℤ := (Nat.castAddMonoidHom ℤ).toMultiplicative

/-- Part 3: a homomorphism to a group sends every matrix to the neutral element, because `S O = O` for
the zero matrix `O`. -/
theorem matrices_trivial {B : Type v} [Group B] (f : Matrix (Fin 2) (Fin 2) ℝ →* B)
    (S : Matrix (Fin 2) (Fin 2) ℝ) : f S = 1 := by
  have h : f S * f 0 = f 0 := by rw [← map_mul, Matrix.mul_zero]
  exact mul_eq_right.1 h

/-- The claim `m5`. -/
theorem certificate :
    -- for every monoid `M` the inclusion of the group of the invertible elements is the best
    -- homomorphism from a group to `M`; it is injective, and its image are the elements with an inverse
    (∀ (M : Type u) [Monoid M], BestFrom.{u, v} (Units.coeHom M) ∧
      Function.Injective (Units.coeHom M) ∧
      ∀ a : M, a ∈ Set.range (Units.coeHom M) ↔ ∃ b, a * b = 1 ∧ b * a = 1) ∧
    -- for `0, 1, 2, …` with addition this is the group with one element
    Nat.card (Multiplicative ℕ)ˣ = 1 ∧
    -- and the inclusion in the integers is the best homomorphism to a group
    (∀ n : ℕ, inclusion (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n : ℤ)) ∧
    BestTo.{0, v} inclusion ∧
    -- every homomorphism from the real matrices with two rows and columns to a group is trivial
    (∀ (B : Type v) [Group B] (f : Matrix (Fin 2) (Fin 2) ℝ →* B), f = 1) ∧
    -- and the best homomorphism to a group is the one to the group with one element
    BestTo.{0, v} (1 : Matrix (Fin 2) (Fin 2) ℝ →* PUnit.{1}) := by
  have trivial : ∀ (B : Type v) [Group B] (f : Matrix (Fin 2) (Fin 2) ℝ →* B), f = 1 :=
    fun B _ f => MonoidHom.ext (matrices_trivial f)
  refine ⟨fun M _ => ⟨fun B _ f => ?_, Units.val_injective, fun a => ?_⟩, ?_, fun _ => rfl,
    fun B _ f => ?_, trivial, fun B _ f => ?_⟩
  · refine ⟨f.toHomUnits, rfl, fun h hh => ?_⟩
    ext g
    exact (DFunLike.congr_fun hh g).symm
  · constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, a.mul_inv, a.inv_mul⟩
    · rintro ⟨b, h, h'⟩
      exact ⟨⟨a, b, h, h'⟩, rfl⟩
  · have : Subsingleton (Multiplicative ℕ)ˣ := by
      refine subsingleton_of_forall_eq 1 fun a => Units.ext ?_
      have h : Multiplicative.toAdd (a : Multiplicative ℕ) +
        Multiplicative.toAdd ((a⁻¹ : (Multiplicative ℕ)ˣ) : Multiplicative ℕ) = 0 := a.mul_inv
      exact (Nat.add_eq_zero_iff.1 h).1
    exact Nat.card_of_subsingleton 1
  · refine ⟨zpowersHom B (f (Multiplicative.ofAdd 1)), ?_, fun h hh => ?_⟩
    · ext
      simp [inclusion]
    · ext
      rw [hh]
      simp [inclusion]
  · refine ⟨1, trivial B f, fun h _ => ?_⟩
    ext x
    exact map_one h

end Arche.Developments.WholeEuros.Claim5
