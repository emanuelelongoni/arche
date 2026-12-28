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

/-- For primes other than three, the roots are traces of primitive ninth
roots, and a trace belongs to the prime field iff Frobenius fixes it. -/
theorem nine (p : ℕ) [hp : Fact p.Prime] :
    (∃ x : ℤ, (p : ℤ) ∣ x ^ 3 - 3 * x + 1) ↔ p = 3 ∨ p % 9 = 1 ∨ p % 9 = 8 := by
  by_cases he : p = 3
  · subst p
    exact iff_of_true ⟨-1, by norm_num⟩ (Or.inl rfl)
  let F := AlgebraicClosure (ZMod p)
  haveI : NeZero ((9 : ℕ) : ZMod p) := by
    constructor
    intro hz
    have hd : p ∣ 3 ^ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 9).mp hz
    exact he ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 3)).mp
      (hp.out.dvd_of_dvd_pow hd))
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F 9
  rw [or_iff_right he]
  constructor
  · rintro ⟨x, hx⟩
    have hx' := (CharP.intCast_eq_zero_iff F p _).mpr hx
    push_cast at hx'
    obtain ⟨w, hw, hwx⟩ := classify hz hx'
    rw [← fixed p hw, ← hwx, ← Subfield.mem_bot_iff_pow_eq_self F p]
    exact (⊥ : Subfield F).intCast_mem x
  · intro hm
    have hm' := (Subfield.mem_bot_iff_pow_eq_self F p).mpr ((fixed p hz).mpr hm)
    obtain ⟨x, hx⟩ := (mem_bot_iff_intCast p F).mp hm'
    refine ⟨x, (CharP.intCast_eq_zero_iff F p _).mp ?_⟩
    push_cast
    rw [hx]
    exact root hz

/-- The exponent 2k + 1 inverts cubing modulo a prime 3k + 2, even at zero. -/
theorem unCube (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (y : ZMod p) :
    (y ^ (2 * (p / 3) + 1)) ^ 3 = y := by
  rw [← pow_mul, show (2 * (p / 3) + 1) * 3 = p + (p - 1) by omega,
    pow_add, ZMod.pow_card, ← pow_succ', show p - 1 + 1 = p by omega, ZMod.pow_card]

theorem cube_two (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    ∃ x : ℤ, (p : ℤ) ∣ x ^ 3 - 2 := by
  let z := (2 : ZMod p) ^ (2 * (p / 3) + 1)
  refine ⟨z.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, sub_eq_zero]
  exact unCube p hp 2

end Arche.Lessons.Astra.ClaimsReciprocity1.Cubic
