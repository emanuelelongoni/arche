import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check05

universe u

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- `K` is exactly the set of elements that `f` sends to `0`. -/
def IsZeroSet {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (K : Set R) : Prop :=
  ∀ x, x ∈ K ↔ f x = 0

def fourOrSix : Set ℤ := {x | 4 ∣ x ∨ 6 ∣ x}
def integers : Set ℚ := Set.range ((↑) : ℤ → ℚ)
def firstColumnZero : Set M := {A | A 0 0 = 0 ∧ A 1 0 = 0}
def allEven : Set M := {A | ∀ i j, Even (A i j)}

theorem not_empty (S : Type u) [Ring S] (f : ℤ →+* S) : ¬ IsZeroSet f ∅ :=
  fun h => (h 0).mpr (map_zero f)

theorem not_fourOrSix (S : Type u) [Ring S] (f : ℤ →+* S) : ¬ IsZeroSet f fourOrSix := by
  intro h
  have h4 : f 4 = 0 := (h 4).mp (Or.inl (by norm_num))
  have h6 : f 6 = 0 := (h 6).mp (Or.inr (by norm_num))
  have h10 : f 10 = 0 := by
    rw [show (10 : ℤ) = 4 + 6 by norm_num, map_add, h4, h6, add_zero]
  have := (h 10).mpr h10
  simp only [fourOrSix, Set.mem_ofPred_eq] at this
  omega

theorem not_integers (S : Type u) [Ring S] (f : ℚ →+* S) : ¬ IsZeroSet f integers := by
  intro h
  have h1 : f 1 = 0 := (h 1).mp ⟨1, by norm_num⟩
  have hhalf : f (1 / 2) = 0 := by
    rw [← mul_one (1 / 2 : ℚ), map_mul, h1, mul_zero]
  obtain ⟨k, hk⟩ := (h _).mpr hhalf
  have : (2 : ℚ) * k = 1 := by rw [hk]; norm_num
  have : (2 : ℤ) * k = 1 := by exact_mod_cast this
  omega

theorem not_firstColumnZero (S : Type u) [Ring S] (f : M →+* S) :
    ¬ IsZeroSet f firstColumnZero := by
  intro h
  have hA : f !![0, 1; 0, 0] = 0 := (h _).mp (by simp [firstColumnZero])
  have hAB : f (!![0, 1; 0, 0] * !![0, 0; 1, 0]) = 0 := by rw [map_mul, hA, zero_mul]
  have := (h _).mpr hAB
  simp [firstColumnZero] at this

theorem yes_allEven : ∃ (S : Type) (_ : Ring S) (f : M →+* S), IsZeroSet f allEven := by
  refine ⟨Matrix (Fin 2) (Fin 2) (ZMod 2), inferInstance,
    (Int.castRingHom (ZMod 2)).mapMatrix, fun A => ?_⟩
  simp only [allEven, Set.mem_ofPred_eq, ← Matrix.ext_iff, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.zero_apply, Int.coe_castRingHom, ZMod.intCast_eq_zero_iff_even]

theorem yes_zero : ∃ (S : Type) (_ : Ring S) (f : ℤ →+* S), IsZeroSet f {0} :=
  ⟨ℤ, inferInstance, RingHom.id ℤ, fun x => by simp⟩

/-- The first four subsets are the zero set of no ring map; the last two are zero sets. -/
theorem certificate :
    (∀ (S : Type u) [Ring S] (f : ℤ →+* S), ¬ IsZeroSet f ∅) ∧
    (∀ (S : Type u) [Ring S] (f : ℤ →+* S), ¬ IsZeroSet f fourOrSix) ∧
    (∀ (S : Type u) [Ring S] (f : ℚ →+* S), ¬ IsZeroSet f integers) ∧
    (∀ (S : Type u) [Ring S] (f : M →+* S), ¬ IsZeroSet f firstColumnZero) ∧
    (∃ (S : Type) (_ : Ring S) (f : M →+* S), IsZeroSet f allEven) ∧
    (∃ (S : Type) (_ : Ring S) (f : ℤ →+* S), IsZeroSet f {0}) :=
  ⟨not_empty, not_fourOrSix, not_integers, not_firstColumnZero, yes_allEven, yes_zero⟩

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check05
