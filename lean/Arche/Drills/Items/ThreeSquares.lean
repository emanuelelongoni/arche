import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option autoImplicit false

namespace Arche.Drills.Items.ThreeSquares

/-!
Certificates for two drills of `library/drills/dev.set.complex.turn.three-squares.yaml`.

Angles are in radians: `45°` is `π / 4` and `450°` is `5π / 2`.
-/

open Complex

/-- `1 + i` has the length `√2` and the angle `45°`. -/
theorem one_add_I : (1 + I : ℂ) = (√2 : ℝ) * exp ((Real.pi / 4 : ℝ) * I) := by
  have h : √2 * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp [h]

theorem sqrt_two_pow : √2 ^ 10 = 32 := by
  rw [show 10 = 2 * 5 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

theorem tenth : (1 + I : ℂ) ^ 10 = 32 * I := by
  have h : (1 + I : ℂ) ^ 2 = 2 * I := by linear_combination I_sq
  rw [show 10 = 2 * 5 from rfl, pow_mul, h, mul_pow, show (5 : ℕ) = 2 * 2 + 1 from rfl, pow_succ I,
    pow_mul, I_sq]
  norm_num

/-- `a-tenth-power`: `(1 + i)¹⁰ = 32i`, and it is none of `32`, `1 + i¹⁰` and `1024i`. The steps:
`1 + i` has the length `√2` and the angle `45°`, the power is `(√2)¹⁰ = 32` in the direction of
`450°`, and `450°` is `90°` and a whole turn. The notes: `32` has the same length as the power,
`1 + i¹⁰ = 0`, `1024 = 2¹⁰`, and the length of `1 + i` is not `2`. -/
theorem a_tenth_power :
    (1 + I : ℂ) ^ 10 = 32 * I ∧
    ((1 + I : ℂ) ^ 10 ≠ 32 ∧ (1 + I : ℂ) ^ 10 ≠ 1 + I ^ 10 ∧ (1 + I : ℂ) ^ 10 ≠ 1024 * I) ∧
    (1 + I : ℂ) = (√2 : ℝ) * exp ((Real.pi / 4 : ℝ) * I) ∧
    (‖(1 + I : ℂ)‖ = √2 ∧ arg (1 + I) = Real.pi / 4 ∧ √2 ^ 10 = 32) ∧
    (1 + I : ℂ) ^ 10 = (32 : ℝ) * exp ((10 * (Real.pi / 4) : ℝ) * I) ∧
    (10 * (Real.pi / 4) = Real.pi / 2 + 2 * Real.pi ∧
      exp ((10 * (Real.pi / 4) : ℝ) * I) = exp ((Real.pi / 2 : ℝ) * I)) ∧
    ‖(1 + I : ℂ) ^ 10‖ = ‖(32 : ℂ)‖ ∧ (1 : ℂ) + I ^ 10 = 0 ∧ (1024 : ℝ) = 2 ^ 10 ∧
    ‖(1 + I : ℂ)‖ ≠ 2 := by
  have h0 : (1 : ℂ) + I ^ 10 = 0 := by
    rw [show 10 = 2 * 5 from rfl, pow_mul, I_sq]; norm_num
  have hn : ‖(1 + I : ℂ)‖ = √2 := by
    rw [one_add_I, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hπ := Real.pi_pos
  refine ⟨tenth, ⟨?_, ?_, ?_⟩, one_add_I, ⟨hn, ?_, sqrt_two_pow⟩, ?_, ⟨by ring, ?_⟩, ?_, h0,
    by norm_num, ?_⟩
  · rw [tenth]
    intro h
    simpa using congrArg re h
  · rw [tenth, h0]
    simp
  · rw [tenth]
    intro h
    have := congrArg im h
    norm_num at this
  · rw [one_add_I, arg_ofReal_mul (by positivity), arg_exp_mul_I,
      toIocMod_eq_self, Set.mem_Ioc]
    constructor <;> linarith
  · conv_lhs => rw [one_add_I]
    rw [mul_pow, ← ofReal_pow, sqrt_two_pow, ← exp_natCast_mul]
    congr 2
    push_cast
    ring
  · rw [exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  · rw [tenth]; simp
  · rw [hn]
    intro h
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [h] at this
    norm_num at this

/-- The map `f` is a turn of the plane about `c`, by an angle that is not a number of whole turns:
the arrow from `c` to each point is multiplied by one number `u ≠ 1` of length `1`. -/
def TurnsAbout (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ u ≠ 1 ∧ ∀ z, f z - c = u * (z - c)

/-- `find-the-centre`: the map `z ↦ iz + 2` is a turn about `1 + i`, by `i`, and about no other
point, so not about `2`, `0` or `1 - i`. The steps: `c = ic + 2` exactly for `c = 1 + i`, and
`2 / (1 - i) = 2 (1 + i) / 2 = 1 + i`. The notes: `2` goes to `2i + 2`, `0` goes to `2`, and `1 - i`
goes to `3 + i`; none of the three stays. -/
theorem find_the_centre (f : ℂ → ℂ) (hf : ∀ z, f z = I * z + 2) :
    (∀ c, TurnsAbout f c ↔ c = 1 + I) ∧
    (¬ TurnsAbout f 2 ∧ ¬ TurnsAbout f 0 ∧ ¬ TurnsAbout f (1 - I)) ∧
    (∀ z, f z - (1 + I) = I * (z - (1 + I))) ∧ (∀ c, c = I * c + 2 ↔ c = 1 + I) ∧
    (2 / (1 - I) = 2 * (1 + I) / 2 ∧ 2 * (1 + I) / 2 = 1 + I) ∧
    (f 2 = 2 * I + 2 ∧ f 0 = 2 ∧ f (1 - I) = I + 1 + 2 ∧ I + 1 + 2 = 3 + I) ∧
    (f 2 ≠ 2 ∧ f 0 ≠ 0 ∧ f (1 - I) ≠ 1 - I) := by
  have hi : (1 - I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have hc : ∀ c : ℂ, c = I * c + 2 ↔ c = 1 + I := fun c => by
    constructor
    · intro h
      refine mul_left_cancel₀ hi ?_
      linear_combination h + I_sq
    · rintro rfl
      linear_combination -I_sq
  have ht : ∀ z, f z - (1 + I) = I * (z - (1 + I)) := fun z => by
    rw [hf]
    linear_combination I_sq
  have key : ∀ c, TurnsAbout f c ↔ c = 1 + I := fun c => by
    constructor
    · rintro ⟨u, -, -, h⟩
      have := h c
      rw [sub_self, mul_zero, sub_eq_zero, hf] at this
      exact (hc c).1 this.symm
    · rintro rfl
      exact ⟨I, norm_I, fun h => by simpa using congrArg re h, ht⟩
  have h2 : (2 : ℂ) ≠ 1 + I := fun h => by simpa using congrArg im h
  have h0 : (0 : ℂ) ≠ 1 + I := fun h => by simpa using congrArg im h
  have h1 : (1 - I : ℂ) ≠ 1 + I := fun h => by
    have := congrArg im h
    norm_num at this
  have fix : ∀ c, c ≠ 1 + I → f c ≠ c := fun c h e => h ((hc c).1 (by rw [← hf, e]))
  refine ⟨key, ⟨mt (key _).1 h2, mt (key _).1 h0, mt (key _).1 h1⟩, ht, hc, ⟨?_, by ring⟩,
    ⟨?_, ?_, ?_, by ring⟩, fix _ h2, fix _ h0, fix _ h1⟩
  · rw [div_eq_iff hi]
    linear_combination I_sq
  · rw [hf]; ring
  · rw [hf]; ring
  · rw [hf]; linear_combination -I_sq

end Arche.Drills.Items.ThreeSquares
