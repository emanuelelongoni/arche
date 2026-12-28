import Mathlib

namespace Arche.Lessons.Astra.ClaimsReciprocity1.Cubic

variable {K : Type*} [Field K]

private def trace9 (z : K) := z + z⁻¹

private lemma root {z : K} (h : IsPrimitiveRoot z 9) :
    trace9 z ^ 3 - 3 * trace9 z + 1 = 0 := by
  have hn := h.ne_zero (by decide)
  have hc : z ^ 6 + z ^ 3 + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr
      (h.pow_ne_one_of_pos_of_lt (l := 3) (by decide) (by decide)))
    linear_combination h.pow_eq_one
  unfold trace9
  field_simp
  linear_combination hc

private lemma square {z : K} (h : IsPrimitiveRoot z 9) :
    trace9 (z ^ 2) = trace9 z ^ 2 - 2 := by
  have hn := h.ne_zero (by decide)
  unfold trace9
  field_simp
  ring

private lemma classify {z x : K} (h : IsPrimitiveRoot z 9)
    (hx : x ^ 3 - 3 * x + 1 = 0) : ∃ w : K, IsPrimitiveRoot w 9 ∧ x = trace9 w := by
  have h2 := h.pow_of_coprime 2 (by decide)
  have ha : (x - trace9 z) * (x - trace9 (z ^ 2)) * (x - trace9 ((z ^ 2) ^ 2)) = 0 := by
    rw [square h2, square h]
    let y := trace9 z
    linear_combination hx + (x*y^3 - x - y^4 + y^2*(x+3) + y*(-x^2-3*x+1)-1) * root h
  simp only [mul_eq_zero, sub_eq_zero] at ha
  rcases ha with (e | e) | e
  · exact ⟨_, h, e⟩
  · exact ⟨_, h2, e⟩
  · exact ⟨_, h2.pow_of_coprime 2 (by decide), e⟩

private lemma fixed (p : ℕ) [Fact p.Prime] [CharP K p] {z : K} (h : IsPrimitiveRoot z 9) :
    trace9 z ^ p = trace9 z ↔ p % 9 = 1 ∨ p % 9 = 8 := by
  have hn := h.ne_zero (by decide)
  have hm : z ^ (p % 9) = z ^ p := by rw [h.eq_orderOf, pow_mod_orderOf]
  have hw := pow_ne_zero (p % 9) hn
  unfold trace9
  rw [add_pow_char, inv_pow, ← hm]
  constructor
  · intro he
    have hh : (z ^ (p % 9) - z) * (z ^ (p % 9) * z - 1) = 0 := by
      field_simp at he
      linear_combination he
    rcases mul_eq_zero.mp hh with a | a
    · exact Or.inl (h.pow_inj (Nat.mod_lt p (by decide)) (by decide : 1 < 9)
        (by simpa using sub_eq_zero.mp a))
    · have ha := h.dvd_of_pow_eq_one (p % 9 + 1) (by rw [pow_succ]; exact sub_eq_zero.mp a)
      omega
  · rintro (a | a)
    · rw [a, pow_one]
    · have e : z ^ 8 = z⁻¹ := by
        apply mul_right_cancel₀ hn
        rw [inv_mul_cancel₀ hn, ← pow_succ]
        exact h.pow_eq_one
      rw [a, e, inv_inv, add_comm]

#check Subfield.mem_bot_iff_pow_eq_self
#check ZMod.fieldRange_castHom_eq_bot
#check ZMod.natCast_zmod_val
