import Arche.Lessons.OrdinalSets.ErdosRado
import Arche.Lessons.Ramsey.Infinite

/-! The colouring of the pairs of 0-1-sequences by the first place where they differ
(`logic.ordinals.eg-first-difference`). -/

namespace Arche.Lessons.Next.N8Ordinals.FirstDifference

open Set
open scoped Cardinal

/-- The set of all infinite sequences of zeros and ones. -/
abbrev R : Type := ℕ → Fin 2

/-- The colour of a pair: the number of the first place where the two sequences differ. -/
noncomputable def colour (x y : R) : ℕ := sInf {n | x n ≠ y n}

lemma colour_isLeast {x y : R} (h : x ≠ y) : IsLeast {n | x n ≠ y n} (colour x y) :=
  ⟨Nat.sInf_mem (Function.ne_iff.mp h), fun _ hn => Nat.sInf_le hn⟩

lemma colour_symm (x y : R) : colour x y = colour y x := by
  simp only [colour, ne_comm]

/-- Three members of `{0, 1}` are not pairwise different. -/
lemma only_two (a b c : Fin 2) : ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by omega

/-- No three different sequences have the same colour on all three pairs. -/
lemma no_triangle {x y z : R} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (n : ℕ) :
    ¬ (colour x y = n ∧ colour y z = n ∧ colour x z = n) := by
  rintro ⟨h₁, h₂, h₃⟩
  -- the three members at the place `n` would be pairwise different
  have d₁ : x n ≠ y n := h₁ ▸ (colour_isLeast xy).1
  have d₂ : y n ≠ z n := h₂ ▸ (colour_isLeast yz).1
  have d₃ : x n ≠ z n := h₃ ▸ (colour_isLeast xz).1
  exact only_two _ _ _ ⟨d₁, d₂, d₃⟩

/-- **logic.ordinals.eg-first-difference**. The first place where two sequences differ is a colouring of
the pairs of different elements of `R` with countably many colours (the natural numbers), and no three
different elements have the same colour on all three pairs. The set `R` has the size of `ℝ`. With two
colours on the pairs of an infinite set there is always an infinite part with one colour. With countably
many colours on the pairs of a set larger than `ℝ` there is an uncountable part with one colour. -/
theorem first_difference :
    (∃ c : R → R → ℕ, (∀ x y, c x y = c y x) ∧
      (∀ x y, x ≠ y → IsLeast {n | x n ≠ y n} (c x y)) ∧
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ ∃ n, c x y = n ∧ c y z = n ∧ c x z = n) ∧
    #R = #ℝ ∧
    (∀ (X : Type) (c : X → X → Fin 2), Infinite X → (∀ x y, c x y = c y x) →
      ∃ Y : Set X, Y.Infinite ∧ ∃ b, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c x y = b) ∧
    ∀ (X K : Type) (c : X → X → K), Countable K → #ℝ < #X → (∀ x y, c x y = c y x) →
      ∃ Y : Set X, ¬ Y.Countable ∧ ∃ b, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c x y = b := by
  refine ⟨⟨colour, colour_symm, fun _ _ => colour_isLeast, ?_⟩, ?_, ?_, ?_⟩
  · rintro x y z xy yz xz ⟨n, h⟩
    exact no_triangle xy yz xz n h
  · simp [R, Cardinal.mk_real]
  · intro X c _ sym
    exact Ramsey.Infinite.successive c sym
  · intro X K c _ large sym
    exact OrdinalSets.ErdosRado.erdosRado c large sym

end Arche.Lessons.Next.N8Ordinals.FirstDifference
