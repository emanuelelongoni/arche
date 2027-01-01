import Mathlib
import Arche.Developments.NothingEqual.Claim1

namespace Arche.Lessons.Astra.ClaimsDevAlgLawsFreeUniqueNothingEqualWithoutReason1.Meet

open Arche.Developments.NothingEqual.Claim1

/-- Start the fold at the first letter. No identity element is assumed. -/
def eval {α M : Type} [Mul M] (a : α → M) (u : List α) (hu : u ≠ []) : M :=
  value a (u.head hu) u.tail

/-- The two-element meet semilattice also has an identity, namely one. -/
@[reducible] def minMonoid : CommMonoid (Fin 2) where
  npow := @npowRec (Fin 2) ⟨1⟩ ⟨min⟩
  mul := min
  one := 1
  mul_assoc := min_assoc
  one_mul := by decide
  mul_one := by decide
  mul_comm := min_comm

def assign {α : Type} [DecidableEq α] (x y : α) : Fin 2 := if y = x then 0 else 1

def test {α : Type} [DecidableEq α] (x : α) (u : List α) (hu : u ≠ []) : Fin 2 :=
  @eval α (Fin 2) minMonoid.toMul (assign x) u hu

lemma test_eq {α : Type} [DecidableEq α] (x : α) (u : List α) (hu : u ≠ []) :
    test x u hu = if x ∈ u then 0 else 1 := by
  let : Mul (Fin 2) := minMonoid.toMul
  cases u with
  | nil => contradiction
  | cons y l =>
    change value (assign x) y l = if x ∈ y :: l then 0 else 1
    clear hu
    induction l using List.reverseRecOn with
    | nil => simp [value, assign, eq_comm]
    | append_singleton l z ih =>
      rw [value_append, ih]
      change min (if x ∈ y :: l then 0 else 1) (assign x z) = _
      simp only [← List.cons_append, List.mem_append, List.mem_singleton]
      by_cases h : x ∈ y :: l <;> by_cases k : z = x <;>
        simp only [assign,h,k,eq_comm (a := x) (b := z), ite_true, ite_false, true_or,
          false_or] <;> decide

def claim (α : Type) [DecidableEq α] (u v : List α) (hu : u ≠ []) (hv : v ≠ []) : Prop :=
  ((∀ (M : Type) [CommSemigroup M], (∀ m : M, m * m = m) →
      ∀ a : α → M, eval a u hu = eval a v hv) ↔ ∀ x, x ∈ u ↔ x ∈ v) ∧
  (minMonoid.one = 1 ∧ (∀ i j, minMonoid.mul i j = min i j) ∧
    ∀ i, minMonoid.mul i i = i) ∧
  ∀ x : α, (x ∈ u ∧ x ∉ v ∨ x ∈ v ∧ x ∉ u) → test x u hu ≠ test x v hv

theorem verified (α : Type) [DecidableEq α] (u v : List α) (hu : u ≠ []) (hv : v ≠ []) :
    claim α u v hu hv := by
  refine ⟨?_, ⟨rfl, fun _ _ => rfl, fun i => min_self i⟩, ?_⟩
  · cases u with
    | nil => contradiction
    | cons x l =>
      cases v with
      | nil => contradiction
      | cons y m =>
        have same : (x :: l).toFinset = (y :: m).toFinset ↔
            ∀ z, z ∈ x :: l ↔ z ∈ y :: m := by
          simp only [Finset.ext_iff, List.mem_toFinset]
        exact (letters_iff_semilattices x y l m).symm.trans same
  · intro x h
    rw [test_eq, test_eq]
    rcases h with ⟨p,q⟩ | ⟨p,q⟩ <;> simp [p,q]

end Arche.Lessons.Astra.ClaimsDevAlgLawsFreeUniqueNothingEqualWithoutReason1.Meet
