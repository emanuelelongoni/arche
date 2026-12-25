import Arche.Lessons.QuadraticIdeals.Five

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the opening
and in the section "The multiples are there".

The ring `R` is `QuadraticAlgebra ℤ (-5) 0`: pairs `⟨a, b⟩` of integers, read as `a + b s`, with
`s ^ 2 = -5`.
-/

open Ideal

/-- The ring of all `a + b s` with integers `a`, `b` and `s ^ 2 = -5`. -/
abbrev R := Arche.Lessons.QuadraticIdeals.Five.R

/-- The square root of `-5`. -/
def s : R := ⟨0, 1⟩

theorem s_sq : s ^ 2 = -5 := by decide

/-- The pair `⟨a, b⟩` is `a + b s`. -/
theorem mk_eq (a b : ℤ) : (⟨a, b⟩ : R) = a + b * s := by
  ext <;> simp [s]

/-- The norm `a ^ 2 + 5 b ^ 2` of `a + b s`. -/
def nn (z : R) : ℤ := z.re ^ 2 + 5 * z.im ^ 2

theorem nn_mul (z w : R) : nn (z * w) = nn z * nn w := by
  simp only [nn, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

theorem nn_nonneg (z : R) : 0 ≤ nn z := by unfold nn; positivity

/-- Only `1` and `-1` have the norm `1`. -/
theorem eq_of_nn {z : R} (h : nn z = 1) : z = 1 ∨ z = -1 := by
  obtain ⟨a, b⟩ := z
  simp only [nn] at h
  have hb : b = 0 := by
    by_contra hb
    have := sq_pos_of_ne_zero hb
    nlinarith [sq_nonneg a]
  subst hb
  have h' : a ^ 2 = 1 := by simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h'.trans (one_pow 2).symm) with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem unit_iff (z : R) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro h
    obtain ⟨w, hw⟩ := h.exists_right_inv
    have e := congrArg nn hw
    rw [nn_mul, show nn 1 = 1 by decide] at e
    exact eq_of_nn (Int.eq_one_of_mul_eq_one_right (nn_nonneg z) e)
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- No element has the norm `3` or `7`. -/
theorem nn_ne (z : R) : nn z ≠ 3 ∧ nn z ≠ 7 := by
  obtain ⟨a, b⟩ := z
  simp only [nn]
  have key : ∀ n : ℤ, n = 3 ∨ n = 7 → a ^ 2 + 5 * b ^ 2 ≠ n := by
    intro n hn h
    have : a ≤ 2 := by rcases hn with rfl | rfl <;> nlinarith [sq_nonneg b]
    have : -2 ≤ a := by rcases hn with rfl | rfl <;> nlinarith [sq_nonneg b]
    have : b ≤ 1 := by rcases hn with rfl | rfl <;> nlinarith [sq_nonneg a]
    have : -1 ≤ b := by rcases hn with rfl | rfl <;> nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> omega
  exact ⟨key 3 (.inl rfl), key 7 (.inr rfl)⟩

/-- An element with the norm `9`, `21` or `49` cannot be split. -/
theorem no_split {x : R} (h : nn x = 9 ∨ nn x = 21 ∨ nn x = 49) :
    x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ y z : R, x = y * z → IsUnit y ∨ IsUnit z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact absurd h (by decide)
  · rw [unit_iff]
    rintro (rfl | rfl) <;> exact absurd h (by decide)
  · rintro y z rfl
    rw [nn_mul] at h
    have num : ∀ m k : ℤ, 0 ≤ m → 0 ≤ k → m ≠ 3 ∧ m ≠ 7 → k ≠ 3 ∧ k ≠ 7 →
        (m * k = 9 ∨ m * k = 21 ∨ m * k = 49) → m = 1 ∨ k = 1 := by
      intro m k hm hk m' k' e
      have : 0 < k := by
        rcases hk.lt_or_eq with h | rfl
        · exact h
        · simp at e
      have : m ≤ 49 := by rcases e with e | e | e <;> nlinarith
      interval_cases m <;> omega
    rcases num _ _ (nn_nonneg y) (nn_nonneg z) (nn_ne y) (nn_ne z) h with e | e
    · exact .inl ((unit_iff y).mpr (eq_of_nn e))
    · exact .inr ((unit_iff z).mpr (eq_of_nn e))

theorem e1 : (1 + 2 * s : R) = ⟨1, 2⟩ := by decide

theorem e3 : (3 : R).re = 3 ∧ (3 : R).im = 0 := by decide

theorem common (d : R) : (d ∣ 3 ∧ d ∣ 1 + 2 * s) ↔ d = 1 ∨ d = -1 := by
  constructor
  · rintro ⟨⟨e, he⟩, ⟨f, hf⟩⟩
    rcases (no_split (x := 3) (by decide)).2.2 d e he with h | h
    · exact (unit_iff d).mp h
    · -- otherwise `d = ± 3`, which does not divide `1 + 2 s`
      exfalso
      have d3 : (3 : R) ∣ 1 + 2 * s := by
        rcases (unit_iff e).mp h with rfl | rfl
        · exact ⟨f, by rw [he, mul_one, hf]⟩
        · exact ⟨-f, by rw [he, hf]; ring⟩
      obtain ⟨g, hg⟩ := d3
      rw [e1] at hg
      have := congrArg QuadraticAlgebra.re hg
      rw [QuadraticAlgebra.re_mul, e3.1, e3.2] at this
      dsimp only at this
      omega
  · intro h
    have u := (unit_iff d).mpr h
    exact ⟨u.dvd, u.dvd⟩

theorem mem_P (a b : ℤ) :
    (a + b * s : R) ∈ span ({3, 1 + 2 * s} : Set R) ↔ (3 : ℤ) ∣ a + b := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨x, y, h⟩
    rw [e1, ← mk_eq] at h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp [e3.1, e3.2] at h1 h2
    exact ⟨x.re + x.im + y.re - 3 * y.im, by rw [← h1, ← h2]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨((k - b : ℤ) : R) - b * s, 2 * b, ?_⟩
    have : (a : R) = 3 * k - b := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast hk
    rw [this]; push_cast; ring

/-- The claim `m1`. -/
theorem certificate :
    -- the ring: `s ^ 2 = -5`, and every element is `a + b s` for exactly one pair of integers
    (s ^ 2 = -5 ∧ ∀ z : R, ∃! c : ℤ × ℤ, z = c.1 + c.2 * s) ∧
    -- the three products
    ((21 : R) = 3 * 7 ∧ (21 : R) = (1 + 2 * s) * (1 - 2 * s) ∧ (21 : R) = (4 + s) * (4 - s)) ∧
    -- none of the six factors is `0` or a unit, and none can be split
    (∀ x ∈ ({3, 7, 1 + 2 * s, 1 - 2 * s, 4 + s, 4 - s} : Set R),
      x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ y z : R, x = y * z → IsUnit y ∨ IsUnit z) ∧
    -- the units
    (∀ z : R, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    -- the common divisors of `3` and `1 + 2 s`
    (∀ d : R, (d ∣ 3 ∧ d ∣ 1 + 2 * s) ↔ d = 1 ∨ d = -1) ∧
    -- the ideal `P = (3, 1 + 2 s)`
    (∀ a b : ℤ, (a + b * s : R) ∈ span ({3, 1 + 2 * s} : Set R) ↔ (3 : ℤ) ∣ a + b) ∧
    -- it is not generated by one element
    ¬ ∃ α : R, span ({3, 1 + 2 * s} : Set R) = span {α} := by
  refine ⟨⟨s_sq, fun z => ⟨(z.re, z.im), mk_eq z.re z.im, ?_⟩⟩, by decide, ?_, unit_iff, common,
    mem_P, ?_⟩
  · rintro ⟨a, b⟩ h
    rw [← mk_eq] at h
    rw [h]
  · rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact no_split (by decide)
  · rintro ⟨α, h⟩
    have h3 : α ∣ 3 := mem_span_singleton.mp (h ▸ subset_span (by simp))
    have h1 : α ∣ 1 + 2 * s := mem_span_singleton.mp (h ▸ subset_span (by simp))
    have u : IsUnit α := (unit_iff α).mpr ((common α).mp ⟨h3, h1⟩)
    have one : ((1 : ℤ) + (0 : ℤ) * s : R) ∈ span ({3, 1 + 2 * s} : Set R) := by
      rw [h, span_singleton_eq_top.mpr u]; trivial
    exact absurd ((mem_P 1 0).mp one) (by decide)

end Arche.Developments.NoNumberToDivide.Claim1
