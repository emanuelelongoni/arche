import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.WhatIsReached.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.spaces.span.what-is-reached`: the three lamps, with
dials (a field in which `1 + 1` is not `0`) and with switches (the field with two elements).
-/

/-- The connection of the first two lamps, `(1, 1, 0)`. -/
def a (K : Type*) [Field K] : Fin 3 → K := ![1, 1, 0]

/-- The connection of the last two lamps, `(0, 1, 1)`. -/
def b (K : Type*) [Field K] : Fin 3 → K := ![0, 1, 1]

/-- The connection of the first and the third lamp, `(1, 0, 1)`. -/
def c (K : Type*) [Field K] : Fin 3 → K := ![1, 0, 1]

/-- The number of entries of a state that are 1. -/
def ones (v : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun i => v i = 1).card

/-- Half of `a + c - b`, of `a + b - c` and of `b + c - a`: one lamp alone. -/
theorem halves {K : Type*} [Field K] (h2 : (1 : K) + 1 ≠ 0) :
    ((1 : K) + 1)⁻¹ • (a K + c K - b K) = ![1, 0, 0] ∧
    ((1 : K) + 1)⁻¹ • (a K + b K - c K) = ![0, 1, 0] ∧
    ((1 : K) + 1)⁻¹ • (b K + c K - a K) = ![0, 0, 1] := by
  have h := inv_mul_cancel₀ h2
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [a, b, c, h]

/-- If `1 + 1` is not `0`, the three vectors span the whole space. -/
theorem span_eq_top {K : Type*} [Field K] (h2 : (1 : K) + 1 ≠ 0) :
    Submodule.span K {a K, b K, c K} = ⊤ := by
  obtain ⟨h0, h1, h3⟩ := halves h2
  have ha : a K ∈ Submodule.span K {a K, b K, c K} := Submodule.subset_span (by simp)
  have hb : b K ∈ Submodule.span K {a K, b K, c K} := Submodule.subset_span (by simp)
  have hc : c K ∈ Submodule.span K {a K, b K, c K} := Submodule.subset_span (by simp)
  have e0 := Submodule.smul_mem _ ((1 : K) + 1)⁻¹ (sub_mem (add_mem ha hc) hb)
  have e1 := Submodule.smul_mem _ ((1 : K) + 1)⁻¹ (sub_mem (add_mem ha hb) hc)
  have e2 := Submodule.smul_mem _ ((1 : K) + 1)⁻¹ (sub_mem (add_mem hb hc) ha)
  rw [h0] at e0
  rw [h1] at e1
  rw [h3] at e2
  refine (Submodule.eq_top_iff').2 fun v => ?_
  have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  exact add_mem (add_mem (Submodule.smul_mem _ _ e0) (Submodule.smul_mem _ _ e1))
    (Submodule.smul_mem _ _ e2)

/-- With two elements in the field, the combinations are `0, a, b, c` and nothing else. -/
theorem mem_span_iff (v : Fin 3 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {a (ZMod 2), b (ZMod 2), c (ZMod 2)} ↔
      v = 0 ∨ v = a (ZMod 2) ∨ v = b (ZMod 2) ∨ v = c (ZMod 2) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Or.inr (by simpa using hx)
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      revert x y
      rintro x y - - (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    | smul r x _ hx =>
      revert r
      rcases hx with rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact zero_mem _
    all_goals exact Submodule.subset_span (by simp)

/-- The claim `m1`. -/
theorem certificate :
    -- any field in which `1 + 1` is not `0`: half of three sums, and the span is everything
    (∀ (K : Type*) [Field K], (1 : K) + 1 ≠ 0 →
      (((1 : K) + 1)⁻¹ • (a K + c K - b K) = ![1, 0, 0] ∧
        ((1 : K) + 1)⁻¹ • (a K + b K - c K) = ![0, 1, 0] ∧
        ((1 : K) + 1)⁻¹ • (b K + c K - a K) = ![0, 0, 1]) ∧
      Submodule.span K {a K, b K, c K} = ⊤) ∧
    -- the field with two elements: the third switch does what the other two do together
    a (ZMod 2) + b (ZMod 2) = c (ZMod 2) ∧
    -- the span is `{0, a, b, c}`
    (Submodule.span (ZMod 2) {a (ZMod 2), b (ZMod 2), c (ZMod 2)} : Set (Fin 3 → ZMod 2)) =
      {0, a (ZMod 2), b (ZMod 2), c (ZMod 2)} ∧
    -- it consists of the states with an even number of ones
    (∀ v : Fin 3 → ZMod 2,
      v ∈ Submodule.span (ZMod 2) {a (ZMod 2), b (ZMod 2), c (ZMod 2)} ↔ Even (ones v)) ∧
    -- these are four of the eight vectors
    (({0, a (ZMod 2), b (ZMod 2), c (ZMod 2)} : Finset (Fin 3 → ZMod 2)).card = 4 ∧
      Fintype.card (Fin 3 → ZMod 2) = 8) ∧
    -- however often one presses, no lamp or two are lit
    (∀ l : List (Fin 3 → ZMod 2),
      (∀ x ∈ l, x = a (ZMod 2) ∨ x = b (ZMod 2) ∨ x = c (ZMod 2)) →
      ones l.sum = 0 ∨ ones l.sum = 2) ∧
    -- the empty set has the span `{0}`, in every vector space
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V],
      (Submodule.span K (∅ : Set V) : Set V) = {0}) := by
  refine ⟨fun K _ h2 => ⟨halves h2, span_eq_top h2⟩, by decide, ?_, fun v => ?_,
    ⟨by decide, by decide⟩, fun l hl => ?_, fun K V _ _ _ => by simp⟩
  · ext v
    simpa using mem_span_iff v
  · rw [mem_span_iff]
    revert v
    decide
  · have h : l.sum ∈ Submodule.span (ZMod 2) {a (ZMod 2), b (ZMod 2), c (ZMod 2)} :=
      list_sum_mem fun x hx => Submodule.subset_span (by simpa using hl x hx)
    rcases (mem_span_iff _).1 h with h | h | h | h <;> rw [h] <;> decide

end Arche.Developments.WhatIsReached.Claim1
