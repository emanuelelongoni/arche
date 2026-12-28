import Arche.Lessons.Next.N1Gaussian.Directions

/-! # Which formulas for `π/4` can there be? -/

namespace Arche.Lessons.Next.N1Gaussian.Arctangents
open Arche.Gauss Complex Directions

/-- `1 + ri` has the angle `arctan r`. -/
theorem arctan_dir (r : ℝ) : SameDir (1 + r * I) (exp ((Real.arctan r : ℝ) * I)) := by
  have h : 0 < √(1 + r ^ 2) := by positivity
  refine ⟨√(1 + r ^ 2), h, ?_⟩
  have hc : ((√(1 + r ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  push_cast at hc ⊢
  field_simp

/-- `q + i` has the angle `arctan (1/q)`. -/
theorem angle (q : ℕ) (hq : 0 < q) :
    SameDir (q + I) (exp ((Real.arctan (1 / q) : ℝ) * I)) := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine .trans ⟨q, by exact_mod_cast hq, ?_⟩ (arctan_dir (1 / q))
  push_cast
  field_simp

theorem arg_eq (q : ℕ) (hq : 0 < q) : arg (q + I) = Real.arctan (1 / q) := by
  obtain ⟨t, ht, h⟩ := angle q hq
  have a := Real.neg_pi_div_two_lt_arctan (1 / q)
  have b := Real.arctan_lt_pi_div_two (1 / q)
  have := Real.pi_pos
  rw [h, arg_ofReal_mul ht, exp_mul_I, arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

/-- Angles add when numbers are multiplied. -/
theorem combine {z w : ℂ} {a b : ℝ} (hz : SameDir z (exp (a * I))) (hw : SameDir w (exp (b * I)))
    (m n : ℤ) : SameDir (z ^ m * w ^ n) (exp ((m * a + n * b : ℝ) * I)) := by
  refine ((hz.zpow m).mul (hw.zpow n)).trans (.of_eq ?_)
  rw [← exp_intCast_mul, ← exp_intCast_mul, ← exp_add]
  push_cast; ring_nf

/-- An angle between `0` and a whole turn of a number with the direction of `1+i` is `π/4`. -/
theorem eighth {z : ℂ} {θ : ℝ} (hz : SameDir z (exp (θ * I))) (h : SameDir z (1 + I))
    (pos : 0 < θ) (lt : θ < 2 * Real.pi) : θ = Real.pi / 4 := by
  have o : SameDir (1 + I) (exp ((Real.pi / 4 : ℝ) * I)) := by
    have := one_add_I_dir 1
    rwa [zpow_one, Int.cast_one, one_mul] at this
  have d := (hz.symm.trans h).trans o
  have d := d.mul (.refl (exp ((Real.pi / 4 : ℝ) * I))⁻¹)
  rw [mul_inv_cancel₀ (exp_ne_zero _), ← exp_neg, ← exp_add,
    show (θ : ℂ) * I + -((Real.pi / 4 : ℝ) * I) = ((θ - Real.pi / 4 : ℝ) : ℂ) * I by
      push_cast; ring] at d
  obtain ⟨k, hk⟩ := exp_dir d
  have p := Real.pi_pos
  have k1 : (k : ℝ) < 1 := by by_contra c; nlinarith
  have k2 : (-1 : ℝ) < k := by by_contra c; nlinarith
  have k1 : k < 1 := by exact_mod_cast k1
  have k2 : -1 < k := by exact_mod_cast k2
  obtain rfl : k = 0 := by omega
  rw [Int.cast_zero, zero_mul] at hk
  linarith

/-- There is a choice of the `π_p` with `π_5 = 2+i` and `π_17 = 4+i`. -/
theorem choice : ∃ π : P1 → G, NormChoice π ∧ (∀ h, π ⟨5, h⟩ = ⟨2, 1⟩) ∧
    ∀ h, π ⟨17, h⟩ = ⟨4, 1⟩ := by
  obtain ⟨π, hπ⟩ := directions_theorem.1
  refine ⟨fun p => if (p : ℕ) = 5 then ⟨2, 1⟩ else if (p : ℕ) = 17 then ⟨4, 1⟩ else π p,
    fun p => ?_, fun h => by simp, fun h => by simp⟩
  dsimp only
  split_ifs with h h'
  · rw [h]; decide
  · rw [h']; decide
  · exact hπ p

section
variable {π : P1 → G} (hπ : NormChoice π)
include hπ

theorem product_zpow (e : ℤ) (n : P1 →₀ ℤ) (m : ℤ) :
    product π (m * e) (m • n) = product π e n ^ m := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [product_pow hπ, zpow_natCast]
  · rw [neg_mul, neg_smul, product_neg hπ, product_pow hπ, zpow_neg, zpow_natCast]

/-- Step 1: the angle is a whole multiple of `π/4` exactly if all exponents `n_p` are `0`. -/
theorem step1 {z : ℂ} {θ : ℝ} {e : ℤ} {n : P1 →₀ ℤ} (hz : SameDir z (exp (θ * I)))
    (h : SameDir z (product π e n)) : (∃ k : ℤ, θ = k * (Real.pi / 4)) ↔ n = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    have := (h.symm.trans hz).trans (one_add_I_dir k).symm
    rw [← product_left (π := π)] at this
    exact ((same_iff hπ).mp this).1
  · rintro rfl
    rw [product_left] at h
    have d := (hz.symm.trans h).trans (one_add_I_dir e)
    have d := d.mul (.refl (exp ((e * (Real.pi / 4) : ℝ) * I))⁻¹)
    rw [mul_inv_cancel₀ (exp_ne_zero _), ← exp_neg, ← exp_add,
      show (θ : ℂ) * I + -((e * (Real.pi / 4) : ℝ) * I) =
        ((θ - e * (Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring] at d
    obtain ⟨k, hk⟩ := exp_dir d
    exact ⟨e + 8 * k, by push_cast; linarith⟩

/-- The exponents of a combination of two angles. -/
theorem multiple_iff {z w : ℂ} {a b : ℝ} {e f : ℤ} {n n' : P1 →₀ ℤ}
    (hz : SameDir z (exp (a * I))) (hw : SameDir w (exp (b * I)))
    (dz : SameDir z (product π e n)) (dw : SameDir w (product π f n')) (k l : ℤ) :
    (∃ j : ℤ, k * a + l * b = j * (Real.pi / 4)) ↔ k • n + l • n' = 0 := by
  refine step1 hπ (e := k * e + l * f) (combine hz hw k l) ?_
  rw [product_add hπ, product_zpow hπ, product_zpow hπ]
  exact (dz.zpow k).mul (dw.zpow l)
end

theorem arctan_bounds {q : ℕ} (hq : 0 < q) :
    0 < Real.arctan (1 / q) ∧ Real.arctan (1 / q) < Real.pi / 2 :=
  ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩

/-- `x.ring.gauss.arctangents.solution`, with the problem `x.ring.gauss.arctangents`. -/
theorem arctangents :
    -- the three angles
    (arg (2 + I) = Real.arctan (1 / 2) ∧ arg (3 + I) = Real.arctan (1 / 3) ∧
      arg (7 + I) = Real.arctan (1 / 7)) ∧
    -- (a)
    (Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4 ∧
      (∀ m n : ℤ, (∃ k : ℤ, m * Real.arctan (1 / 2) + n * Real.arctan (1 / 3) =
        k * (Real.pi / 4)) ↔ m = n) ∧
      ∀ m : ℤ, m * Real.arctan (1 / 2) + m * Real.arctan (1 / 3) = m * (Real.pi / 4)) ∧
    -- (b)
    (2 * Real.arctan (1 / 3) + Real.arctan (1 / 7) = Real.pi / 4 ∧
      (∀ m n : ℤ, (∃ k : ℤ, m * Real.arctan (1 / 3) + n * Real.arctan (1 / 7) =
        k * (Real.pi / 4)) ↔ m = 2 * n) ∧
      ∀ n : ℤ, (2 * n : ℤ) * Real.arctan (1 / 3) + n * Real.arctan (1 / 7) =
        n * (Real.pi / 4)) ∧
    -- (c)
    ((∀ m n : ℤ, (∃ k : ℤ, m * Real.arctan (1 / 2) + n * Real.arctan (1 / 4) =
        k * (Real.pi / 4)) ↔ m = 0 ∧ n = 0) ∧
      ¬ ∃ m n : ℤ, m * Real.arctan (1 / 2) + n * Real.arctan (1 / 4) = Real.pi / 4) := by
  obtain ⟨π, hπ, h5, h17⟩ := choice
  have p5 : Nat.Prime 5 ∧ 5 % 4 = 1 := by norm_num
  have p17 : Nat.Prime 17 ∧ 17 % 4 = 1 := by norm_num
  have a2 : SameDir (2 + I) (exp ((Real.arctan (1 / 2) : ℝ) * I)) := by
    exact_mod_cast angle 2 (by norm_num)
  have a3 : SameDir (3 + I) (exp ((Real.arctan (1 / 3) : ℝ) * I)) := by
    exact_mod_cast angle 3 (by norm_num)
  have a4 : SameDir (4 + I) (exp ((Real.arctan (1 / 4) : ℝ) * I)) := by
    exact_mod_cast angle 4 (by norm_num)
  have a7 : SameDir (7 + I) (exp ((Real.arctan (1 / 7) : ℝ) * I)) := by
    exact_mod_cast angle 7 (by norm_num)
  have b2 := arctan_bounds (q := 2) (by norm_num)
  have b3 := arctan_bounds (q := 3) (by norm_num)
  have b7 := arctan_bounds (q := 7) (by norm_num)
  push_cast at b2 b3 b7
  have pp := Real.pi_pos
  -- the exponents of `2+i`, `3+i`, `7+i` and `4+i`
  have c5 : (π ⟨5, p5⟩ : ℂ) = 2 + I := by rw [h5]; simp [GaussianInt.toComplex_def]
  have d2 : SameDir (2 + I) (product π 0 (Finsupp.single ⟨5, p5⟩ 1)) :=
    .of_eq (by rw [product_single, zpow_one, c5])
  have d3 : SameDir (3 + I) (product π 1 (Finsupp.single ⟨5, p5⟩ (-1))) :=
    ((directions_theorem.2.2.2 π hπ).2.2.2.2.1 p5 (h5 p5)).2
  have d4 : SameDir (4 + I) (product π 0 (Finsupp.single ⟨17, p17⟩ 1)) :=
    .of_eq (by rw [product_single, zpow_one, h17]; simp [GaussianInt.toComplex_def])
  have s7 : (7 + I : ℂ) = -I * (1 + I) * (3 + 4 * I) ∧ (2 + I : ℂ) ^ 2 = 3 + 4 * I :=
    ⟨by linear_combination (7 + 4 * I) * I_sq, by linear_combination I_sq⟩
  have d7 : SameDir (7 + I) (product π 7 (Finsupp.single ⟨5, p5⟩ 2)) := by
    have e : product π 7 (Finsupp.single ⟨5, p5⟩ 2) = (1 + I) ^ 7 * (2 + I) ^ 2 := by
      have := product_add hπ 7 0 0 (Finsupp.single ⟨5, p5⟩ 2)
      rw [add_zero, zero_add, product_left, product_single, c5] at this
      exact_mod_cast this
    have e6 : (1 + I : ℂ) ^ 7 = 8 * (-I * (1 + I)) := by
      calc
      (1 + I : ℂ) ^ 7 = (1 + I) ^ 4 * (1 + I) ^ 2 * (1 + I) := by ring
      _ = _ := by rw [four_one_add_I, sq_one_add_I]; ring
    rw [e, e6, s7.1, s7.2]
    exact ⟨1 / 8, by norm_num, by push_cast; ring⟩
  -- Euler's formula, and the formula of (b)
  have euler : Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4 := by
    refine eighth (z := (2 + I) * (3 + I)) (by simpa using combine a2 a3 1 1)
      ⟨5, by norm_num, by push_cast; linear_combination I_sq⟩ ?_ ?_ <;> linarith
  have second : 2 * Real.arctan (1 / 3) + Real.arctan (1 / 7) = Real.pi / 4 := by
    refine eighth (z := (3 + I) ^ 2 * (7 + I)) (by
        have := combine a3 a7 2 1
        rw [zpow_one, Int.cast_one, one_mul] at this
        exact_mod_cast this)
      ⟨50, by norm_num, ?_⟩ ?_ ?_
    · rw [show (3 + I : ℂ) ^ 2 = 8 + 6 * I by linear_combination I_sq]
      push_cast; linear_combination 6 * I_sq
    all_goals linarith
  have partc : ∀ m n : ℤ, (∃ k : ℤ, m * Real.arctan (1 / 2) + n * Real.arctan (1 / 4) =
      k * (Real.pi / 4)) ↔ m = 0 ∧ n = 0 := fun m n => by
    rw [multiple_iff hπ a2 a4 d2 d4 m n]
    constructor
    · intro h
      have x := DFunLike.congr_fun h ⟨5, p5⟩
      have y := DFunLike.congr_fun h ⟨17, p17⟩
      simpa [Finsupp.single_apply] using And.intro x y
    · rintro ⟨rfl, rfl⟩; simp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨euler, fun m n => ?_, fun m => ?_⟩, ⟨second, fun m n => ?_, fun n => ?_⟩,
    partc, ?_⟩
  · exact_mod_cast arg_eq 2 (by norm_num)
  · exact_mod_cast arg_eq 3 (by norm_num)
  · exact_mod_cast arg_eq 7 (by norm_num)
  · rw [multiple_iff hπ a2 a3 d2 d3 m n, Finsupp.smul_single, Finsupp.smul_single,
      ← Finsupp.single_add, Finsupp.single_eq_zero, smul_eq_mul, smul_eq_mul]
    omega
  · rw [← mul_add, euler]
  · rw [multiple_iff hπ a3 a7 d3 d7 m n, Finsupp.smul_single, Finsupp.smul_single,
      ← Finsupp.single_add, Finsupp.single_eq_zero, smul_eq_mul, smul_eq_mul]
    omega
  · rw [← second]; push_cast; ring
  · rintro ⟨m, n, h⟩
    obtain ⟨rfl, rfl⟩ := (partc m n).mp ⟨1, by rw [h]; simp⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    linarith

end Arche.Lessons.Next.N1Gaussian.Arctangents
