import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check02

universe u

/-- `x` has both properties: `x - r ∈ I` and `x - s ∈ J`. -/
def Both {R : Type*} [Ring R] (I J : Ideal R) (r s x : R) : Prop :=
  x - r ∈ I ∧ x - s ∈ J

/-- The keyed blanks, for every ring and all two-sided ideals. -/
theorem keyed (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (r s i j : R) (hi : i ∈ I) (hj : j ∈ J) (h : r - s = i + j) :
    Both I J r s (r - i) ∧ (r - i) - s = j ∧
    ∀ x0, Both I J r s x0 → ∀ x, Both I J r s x ↔ x - x0 ∈ I ⊓ J := by
  have e : (r - i) - s = j := by
    rw [sub_right_comm, h]; abel
  refine ⟨⟨?_, ?_⟩, e, ?_⟩
  · have : (r - i) - r = -i := by abel
    rw [this]; exact neg_mem hi
  · rw [e]; exact hj
  · rintro x0 ⟨h1, h2⟩ x
    rw [Submodule.mem_inf]
    constructor
    · rintro ⟨k1, k2⟩
      constructor
      · have : x - x0 = (x - r) - (x0 - r) := by abel
        rw [this]; exact sub_mem k1 h1
      · have : x - x0 = (x - s) - (x0 - s) := by abel
        rw [this]; exact sub_mem k2 h2
    · rintro ⟨k1, k2⟩
      constructor
      · have : x - r = (x - x0) + (x0 - r) := by abel
        rw [this]; exact add_mem k1 h1
      · have : x - s = (x - x0) + (x0 - s) := by abel
        rw [this]; exact add_mem k2 h2

/-- The ideals `(3)` and `(5)` of `ℤ`. -/
abbrev I3 : Ideal ℤ := Ideal.span {3}
abbrev J5 : Ideal ℤ := Ideal.span {5}

/-- With `I = (3)`, `J = (5)`, `r = 1`, `s = 0`, `i = 6`, `j = -5` the hypotheses hold and
each of the other options fails. -/
theorem others :
    (6 : ℤ) ∈ I3 ∧ (-5 : ℤ) ∈ J5 ∧ (1 : ℤ) - 0 = 6 + (-5) ∧
    -- blank 1: `r + i` and `s - j`
    ¬ Both I3 J5 1 0 (1 + 6) ∧ ¬ Both I3 J5 1 0 (0 - (-5)) ∧
    -- blank 2: `-j` and `i`, for the element `x0 = r - i`
    ((1 : ℤ) - 6) - 0 ≠ -(-5) ∧ ((1 : ℤ) - 6) - 0 ≠ 6 ∧
    -- blank 3: `I + J`, `I` and `J`
    ¬ (∀ x : ℤ, Both I3 J5 1 0 x ↔ x - (1 - 6) ∈ I3 ⊔ J5) ∧
    ¬ (∀ x : ℤ, Both I3 J5 1 0 x ↔ x - (1 - 6) ∈ I3) ∧
    ¬ (∀ x : ℤ, Both I3 J5 1 0 x ↔ x - (1 - 6) ∈ J5) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact Ideal.mem_span_singleton.mpr (by norm_num)
  · exact Ideal.mem_span_singleton.mpr (by norm_num)
  · simp only [Both, Ideal.mem_span_singleton]; omega
  · simp only [Both, Ideal.mem_span_singleton]; omega
  · intro h
    have hm : (-4 : ℤ) - (1 - 6) ∈ I3 ⊔ J5 := by
      refine Submodule.mem_sup.mpr ⟨6, ?_, -5, ?_, by norm_num⟩
      · exact Ideal.mem_span_singleton.mpr (by norm_num)
      · exact Ideal.mem_span_singleton.mpr (by norm_num)
    have := (h (-4)).mpr hm
    simp only [Both, Ideal.mem_span_singleton] at this
    omega
  · intro h
    have := h (-2)
    simp only [Both, Ideal.mem_span_singleton] at this
    omega
  · intro h
    have := h 0
    simp only [Both, Ideal.mem_span_singleton] at this
    omega

/-- The three blanks are correct for all rings and two-sided ideals, and each other option
fails in an example in `ℤ`. -/
theorem certificate :
    (∀ (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
      (r s i j : R), i ∈ I → j ∈ J → r - s = i + j →
        ((r - i) - r ∈ I ∧ (r - i) - s ∈ J) ∧ (r - i) - s = j ∧
        ∀ x0 : R, x0 - r ∈ I → x0 - s ∈ J →
          ∀ x : R, (x - r ∈ I ∧ x - s ∈ J) ↔ x - x0 ∈ I ⊓ J) ∧
    ((6 : ℤ) ∈ I3 ∧ (-5 : ℤ) ∈ J5 ∧ (1 : ℤ) - 0 = 6 + (-5) ∧
      ¬ Both I3 J5 1 0 (1 + 6) ∧ ¬ Both I3 J5 1 0 (0 - (-5)) ∧
      ((1 : ℤ) - 6) - 0 ≠ -(-5) ∧ ((1 : ℤ) - 6) - 0 ≠ 6 ∧
      ¬ (∀ x : ℤ, Both I3 J5 1 0 x ↔ x - (1 - 6) ∈ I3 ⊔ J5) ∧
      ¬ (∀ x : ℤ, Both I3 J5 1 0 x ↔ x - (1 - 6) ∈ I3) ∧
      ¬ (∀ x : ℤ, Both I3 J5 1 0 x ↔ x - (1 - 6) ∈ J5)) := by
  refine ⟨?_, others⟩
  intro R _ I J _ _ r s i j hi hj h
  obtain ⟨h1, h2, h3⟩ := keyed R I J r s i j hi hj h
  exact ⟨h1, h2, fun x0 a b x => h3 x0 ⟨a, b⟩ x⟩

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check02
