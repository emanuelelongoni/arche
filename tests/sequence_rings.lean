import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

namespace Arche.SequenceRings

variable (K : Type*) [RCLike K]

example (x : ℕ → K) : x ∈ sparse K ↔ {i | x i ≠ 0}.Finite := Iff.rfl
example (x : ℕ → K) : x ∈ fades K ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖x n‖ < ε := Iff.rfl
example (x : ℕ → K) : x ∈ limited K ↔
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖x n‖ ≤ M := Iff.rfl

example (S : Set (ℕ → K)) : LinearPart K S ↔
    0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ a : K, ∀ x ∈ S, a • x ∈ S) := Iff.rfl
example (S : Set (ℕ → K)) : RingPart S ↔
    0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
    (∀ x ∈ S, -x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) := Iff.rfl
example (S : Set (ℕ → K)) : Internal S ↔
    ∃ e ∈ S, ∀ x ∈ S, e * x = x ∧ x * e = x := Iff.rfl

example (i : ℕ) (e : ℕ → K) :
    {n | pulse K i n ≠ 0} = {i} ∧ (∀ n ≥ i + 1, pulse K i n = 0) ∧
    (∀ n, ‖pulse K i n‖ ≤ 1) ∧ (∀ n, (e * pulse K i) n = if n = i then e i else 0) ∧
    pulse K i ∈ sparse K ∧ pulse K i ∈ fades K ∧ pulse K i ∈ limited K :=
  single K i e

example (S : Set (ℕ → K)) (h : ∀ i, pulse K i ∈ S) (e : ℕ → K)
    (left : ∀ x ∈ S, e * x = x) : e = 1 := forced K S h e left

example :
    (LinearPart K (sparse K) ∧ RingPart (sparse K) ∧ 1 ∉ sparse K ∧ ¬ Internal (sparse K)) ∧
    (LinearPart K (fades K) ∧ RingPart (fades K) ∧ 1 ∉ fades K ∧ ¬ Internal (fades K)) ∧
    (LinearPart K (limited K) ∧ RingPart (limited K) ∧ 1 ∈ limited K ∧ Internal (limited K) ∧
      ∀ x ∈ limited K, 1 * x = x ∧ x * 1 = x) :=
  classify K

#check classify ℝ
#check classify ℂ
#print axioms sparseClosure
#print axioms fadesClosure
#print axioms limitedClosure
#print axioms single
#print axioms forced
#print axioms sparseIdentity
#print axioms fadesIdentity
#print axioms limitedIdentity
#print axioms classify

example {R : Type*} [AddCommGroup R] [Module K R] (S : Set R) (h : LinearPart K S) :
    ∀ x ∈ S, -x ∈ S := negatives K S h
example : LinearPart K (sparse K) ∧ RingPart (sparse K) := sparseClosure K
example : LinearPart K (fades K) ∧ RingPart (fades K) := fadesClosure K
example : LinearPart K (limited K) ∧ RingPart (limited K) := limitedClosure K
example : 1 ∉ sparse K ∧ ¬ Internal (sparse K) := sparseIdentity K
example : 1 ∉ fades K ∧ ¬ Internal (fades K) := fadesIdentity K
example : 1 ∈ limited K ∧ Internal (limited K) ∧
    ∀ x ∈ limited K, 1 * x = x ∧ x * 1 = x := limitedIdentity K
example : RingPart (sparse K) ∧ ¬ (RingPart (sparse K) ∧ 1 ∈ sparse K) := printedCounter K
#print axioms printedCounter
#print axioms negatives

example (x : K × K) : x ∈ axis K ↔ x.2 = 0 := Iff.rfl
example (x : K × K) : x ∈ reverseLine K ↔ x.2 = -x.1 := Iff.rfl
example : LinearPart K (axis K) ∧ LinearPart K (reverseLine K) ∧
    (∀ x ∈ axis K, -x ∈ axis K) ∧ (∀ x ∈ reverseLine K, -x ∈ reverseLine K) :=
  twoLines K
example : (1, -1) ∈ reverseLine K ∧
    ((1, -1) : K × K) * (1, -1) = (1, 1) ∧ (1, 1) ∉ reverseLine K ∧
    ¬ RingPart (reverseLine K) := square K
example : RingPart (axis K) ∧ (1, 0) ∈ axis K ∧
    (∀ x ∈ axis K, (1, 0) * x = x ∧ x * (1, 0) = x) ∧
    Internal (axis K) ∧ 1 ∉ axis K ∧ (0, 1) ∉ axis K := own K
example : (LinearPart K (axis K) ∧ RingPart (axis K) ∧ Internal (axis K) ∧ 1 ∉ axis K) ∧
    (LinearPart K (reverseLine K) ∧ ¬ RingPart (reverseLine K)) := pairs K
#check pairs ℝ
#check pairs ℂ
#print axioms twoLines
#print axioms square
#print axioms own
#print axioms pairs

example : LinearPart K (reverseLine K) ∧
    ¬ (∀ x ∈ reverseLine K, ∀ y ∈ reverseLine K, x * y ∈ reverseLine K) :=
  productCounter K
#print axioms productCounter

end Arche.SequenceRings
