import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Basic.Nontrivial.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Denumerable

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.DiagonalArgument

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]

/-- The diagonal family: for a sequence `f` of families and non-identity elements `a n` of `G (e n)`,
there is a family that differs from `f n` in the place `e n`, for every `n`. -/
theorem diagonal (e : ℕ ≃ I) (a : ∀ n, G (e n)) (ha : ∀ n, a n ≠ 1) (f : ℕ → ∀ i, G i) :
    ∃ d : ∀ i, G i, ∀ n, d (e n) ≠ f n (e n) := by
  classical
  let d' : ∀ n, G (e n) := fun n => if f n (e n) ≠ 1 then 1 else a n
  have differs (n : ℕ) : d' n ≠ f n (e n) := by
    by_cases h : f n (e n) ≠ 1
    · simpa only [d', ite_eq_left h] using h.symm
    · have h' : f n (e n) = 1 := not_not.mp h
      simpa only [d', ite_eq_right h, h'] using ha n
  refine ⟨(Equiv.piCongrLeft G e) d', fun n => ?_⟩
  rw [Equiv.piCongrLeft_apply_apply]
  exact differs n

/-- `grp.products.cardinality-of-products.proof-diagonal-argument`: the direct product of a
countably infinite family of groups, each with at least two elements, is uncountable; and no
sequence of its elements has every element among its terms. -/
theorem product_uncountable [Countable I] [Infinite I] [∀ i, Nontrivial (G i)] :
    (∀ f : ℕ → ∀ i, G i, ∃ d : ∀ i, G i, ∀ n, d ≠ f n) ∧ Uncountable (∀ i, G i) := by
  obtain ⟨_⟩ := nonempty_denumerable I
  let e : ℕ ≃ I := (Denumerable.eqv I).symm
  choose a ha using fun n => exists_ne (1 : G (e n))
  have missed (f : ℕ → ∀ i, G i) : ∃ d : ∀ i, G i, ∀ n, d ≠ f n := by
    obtain ⟨d, hd⟩ := diagonal G e a ha f
    exact ⟨d, fun n h => hd n (congrFun h (e n))⟩
  refine ⟨missed, not_countable_iff.mp fun hc => ?_⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (∀ i, G i)
  obtain ⟨d, hd⟩ := missed f
  obtain ⟨n, hn⟩ := hf d
  exact hd n hn.symm

end Arche.Lessons.GroupProofs.ProductsDirect2.DiagonalArgument
