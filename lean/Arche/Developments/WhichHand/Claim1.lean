import Arche.Lessons.First.W1Sentences.Symmetry

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim1

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m1` of `dev.logic.sentences.symmetry.which-hand`, stated in the section
"Two numbers with the same life".

Languages, formulas, structures, truth and isomorphisms are those of the certificates of the atoms
`logic.sentences.language`, `logic.sentences.truth` and `logic.sentences.isomorphism`. The variable `x`
of the reading is the variable number `0`, and `y` is the variable number `1`. `opStr True True ℂ` is the
structure of the complex numbers with `0`, `1`, `+` and `·`; `opStr False False ℤ` is `ℤ` with `+` only.
-/

/-- The formula `∃ y, y + y = x`, in the language with the one sign `+`. -/
def isTwice : Formula (Op False False) := .ex 1 (.eq (plus (.var 1) (.var 1)) (.var 0))

theorem isTwice_free : isTwice.free = {0} := by
  ext z
  simp only [isTwice, Formula.free, vars_plus, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff]
  omega

theorem holds_isTwice (a : ℕ → ℤ) :
    isTwice.Holds (opStr False False ℤ) a ↔ ∃ y : ℤ, y + y = a 0 := by
  simp only [isTwice, Formula.Holds, value_plus, Term.value, update_self,
    update_of_ne (show (0 : ℕ) ≠ 1 by decide)]

/-- The claim `m1`. -/
theorem certificate.{u, v, w, w'} :
    -- the map `h` with `h (a + b i) = a - b i` is a bijection, fixes `0` and `1`, respects `+` and `·`,
    -- and exchanges `i` and `-i`
    ((∀ a b : ℝ, starRingEnd ℂ (a + b * Complex.I) = a - b * Complex.I) ∧
      Bijective (starRingEnd ℂ) ∧ starRingEnd ℂ 0 = 0 ∧ starRingEnd ℂ 1 = 1 ∧
      (∀ z w, starRingEnd ℂ (z + w) = starRingEnd ℂ z + starRingEnd ℂ w) ∧
      (∀ z w, starRingEnd ℂ (z * w) = starRingEnd ℂ z * starRingEnd ℂ w) ∧
      starRingEnd ℂ Complex.I = -Complex.I ∧ starRingEnd ℂ (-Complex.I) = Complex.I) ∧
    -- an isomorphism carries the truth of every formula, for every assignment; and the same sentences
    -- are true in both structures
    (∀ (L : Language.{u, v}) (M : Type w) (N : Type w') (S : Str L M) (T : Str L N) (h : M → N),
      IsIso S T h →
        (∀ (φ : Formula L) (a : ℕ → M), φ.Holds S a ↔ φ.Holds T (h ∘ a)) ∧
        ∀ φ : Formula L, φ.free = ∅ → Nonempty M →
          ((∀ a, φ.Holds S a) ↔ ∀ b, φ.Holds T b)) ∧
    -- a formula with (at most) the one free variable `x`, in the language with `0`, `1`, `+`, `·`, is
    -- true for `i` exactly if it is true for `-i`
    (∀ (φ : Formula (Op True True)) (x : ℕ), φ.free ⊆ {x} → ∀ a b : ℕ → ℂ,
      a x = Complex.I → b x = -Complex.I →
        (φ.Holds (opStr True True ℂ) a ↔ φ.Holds (opStr True True ℂ) b)) ∧
    -- `x ↦ 2 x` on `ℤ` is injective, not surjective, and respects `+`; "there is `y` with `y + y = x`"
    -- is false for `1` and true for `2`, the image of `1`
    ((Injective fun x : ℤ => 2 * x) ∧ (¬ Surjective fun x : ℤ => 2 * x) ∧
      (∀ x y : ℤ, 2 * (x + y) = 2 * x + 2 * y) ∧ isTwice.free = {0} ∧
      (∀ a, a 0 = 1 → ¬ isTwice.Holds (opStr False False ℤ) a) ∧
      ∀ a, a 0 = 2 * 1 → isTwice.Holds (opStr False False ℤ) a) ∧
    -- "between any two different elements there is a third" is a sentence that is true in `ℚ` and false
    -- in `ℤ`; and no bijection from `ℤ` to `ℚ` respects the order
    (dense.free = ∅ ∧ (∀ a, dense.Holds (ordStr ℚ) a) ∧ (∀ a, ¬ dense.Holds (ordStr ℤ) a) ∧
      ¬ ∃ h : ℤ → ℚ, Bijective h ∧ ∀ m n, m < n ↔ h m < h n) := by
  have hc : IsIso (opStr True True ℂ) (opStr True True ℂ) (starRingEnd ℂ) :=
    (complex_numbers.2.2.2 True).1
  refine ⟨⟨fun a b => ?_, hc.bij, map_zero _, map_one _, map_add _, map_mul _, Complex.conj_I,
    by simp⟩, fun L M N S T h hh => ⟨holds_iso hh, fun φ h0 hM => (isomorphism hh φ).2 h0⟩,
    fun φ x hφ a b ha hb => ?_, ⟨fun x y h => ?_, fun h => ?_, fun x y => mul_add 2 x y,
      isTwice_free, fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · simp [sub_eq_add_neg]
  · refine (holds_iso hc φ a).trans (free_variables _ φ fun y hy => ?_)
    obtain rfl : y = x := hφ hy
    rw [comp_apply, ha, hb, Complex.conj_I]
  · exact mul_left_cancel₀ two_ne_zero h
  · obtain ⟨x, hx⟩ := h 1
    have : 2 * x = 1 := hx
    omega
  · rw [holds_isTwice, ha]
    rintro ⟨y, hy⟩
    omega
  · rw [holds_isTwice, ha]
    exact ⟨1, rfl⟩
  · obtain ⟨h0, h1, h2, h3⟩ := int_rat_not_isomorphic
    exact ⟨h0, h1, h2, fun ⟨h, hh⟩ => h3 ⟨h, ord_iso_iff.2 hh⟩⟩

end Arche.Developments.WhichHand.Claim1
