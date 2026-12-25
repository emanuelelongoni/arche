import Arche.Lessons.First.W8Whole.CubicFields

/-! The whole numbers of the field of the cube root of two. -/

namespace Arche.Lessons.First.W8Whole.CubeRootTwo

open Finset TraceForm IntegralBasis Index CubicFields

variable {K : Type*} [Field K] [NumberField K] {θ : K}

/-- The cited formula for the norm in this field, by the matrix of the multiplication. -/
theorem norm_formula (h : θ ^ 3 = 2) (hb : IsBasis (powers θ)) (a b c : ℚ) :
    Algebra.norm ℚ ((a : K) + b * θ + c * θ ^ 2) =
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c := by
  let B : Module.Basis (Fin 3) ℚ K := .mk hb.1 hb.2.ge
  have hB : ∀ i, B i = θ ^ (i : ℕ) := fun i => by simp [B, powers]
  have hM : Algebra.leftMulMatrix B ((a : K) + b * θ + c * θ ^ 2) =
      !![a, 2 * c, 2 * b; b, a, 2 * c; c, b, a] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have : ((a : K) + b * θ + c * θ ^ 2) * B j =
        ∑ i, (!![a, 2 * c, 2 * b; b, a, 2 * c; c, b, a] : Matrix _ _ ℚ) i j • B i := by
      fin_cases j <;> simp [Fin.sum_univ_three, hB, Algebra.smul_def]
      · linear_combination (c : K) * h
      · linear_combination (b + c * θ : K) * h
    rw [this, B.repr_sum_self]
  rw [Algebra.norm_eq_matrix_det B, hM, Matrix.det_fin_three]
  simp
  ring

/-- Step 1: only the primes `2` and `3` can divide the index. -/
theorem two_primes (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h : θ ^ 3 = 2) :
    Module.finrank ℚ K = 3 ∧ IsBasis (powers θ) ∧ (∀ i, IsIntegral ℤ (powers θ i)) ∧
      disc (powers θ) = -2 ^ 2 * 3 ^ 3 ∧ missing θ ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ missing θ → p = 2 ∨ p = 3 := by
  obtain ⟨-, hn, hb, hi, hd⟩ := cubic_field hθ 0 (-2) (by push_cast; linear_combination h) (by
    intro z hz
    have := congrArg (Int.cast : ℤ → ZMod 7) hz
    push_cast at this
    revert this; generalize (z : ZMod 7) = w; revert w; decide)
  have hd : disc (powers θ) = -2 ^ 2 * 3 ^ 3 := by rw [hd]; norm_num
  obtain ⟨-, hf, -, -, -, h4⟩ := index hn hb hi
  refine ⟨hn, hb, hi, hd, hf, fun p hp hpf => ?_⟩
  obtain ⟨z, hz⟩ := h4 p hp hpf
  have h108 : p ^ 2 ∣ 108 := by
    have : (108 : ℤ) = (p : ℤ) ^ 2 * (-z) := by
      have : (108 : ℚ) = (p : ℚ) ^ 2 * (-z) := by rw [hd] at hz; linarith
      exact_mod_cast this
    exact_mod_cast Dvd.intro _ this.symm
  have : p ≤ 10 := by have := Nat.le_of_dvd (by norm_num) h108; nlinarith
  interval_cases p <;> revert h108 hp <;> decide

/-- Step 3, the numerator is too small: if `p α = a + b θ + c θ²` and the absolute value of
`a³ + 2b³ + 4c³ - 6abc` is less than `p³`, then `α = 0`. -/
theorem eq_zero_of_small (h : θ ^ 3 = 2) (hb : IsBasis (powers θ)) (hn : Module.finrank ℚ K = 3)
    {α : K} (hα : IsIntegral ℤ α) {p : ℕ} (hp : 0 < p) {y : Fin 3 → ℤ}
    (hy : (p : ℤ) • α = ∑ i, y i • powers θ i)
    (small : |y 0 ^ 3 + 2 * y 1 ^ 3 + 4 * y 2 ^ 3 - 6 * y 0 * y 1 * y 2| < (p : ℤ) ^ 3) :
    α = 0 := by
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have hN : (N : ℚ) = Algebra.norm ℚ α := hN
  have h1 := norm_formula h hb (y 0) (y 1) (y 2)
  have h2 : ((y 0 : ℚ) : K) + (y 1 : ℚ) * θ + (y 2 : ℚ) * θ ^ 2 =
      algebraMap ℚ K p * α := by
    simp [Fin.sum_univ_three, powers] at hy
    simp [hy]
  rw [h2, map_mul, Algebra.norm_algebraMap, hn, ← hN] at h1
  have h3 : (p : ℤ) ^ 3 * N =
      y 0 ^ 3 + 2 * y 1 ^ 3 + 4 * y 2 ^ 3 - 6 * y 0 * y 1 * y 2 := by exact_mod_cast h1
  have hp3 : (0 : ℤ) < (p : ℤ) ^ 3 := by positivity
  rw [← h3, abs_mul, abs_of_pos hp3] at small
  have hN0 : N = 0 := by
    by_contra hne
    have := Int.one_le_abs hne
    nlinarith
  rw [hN0, Int.cast_zero] at hN
  exact Algebra.norm_eq_zero_iff.mp hN.symm

/-- Steps 2 and 3: nothing is missing. -/
theorem nothing_missing (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h : θ ^ 3 = 2) :
    combos (powers θ) = wholes K := by
  obtain ⟨hn, hb, hi, -, hf, two⟩ := two_primes hθ h
  refine le_antisymm (combos_le hi) (AddSubgroup.relIndex_eq_one.mp ?_)
  by_contra hne
  obtain ⟨p, hp, hpf⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨x, hx⟩ := exists_missing hi hf hp hpf
  rcases two p hp hpf with rfl | rfl
  · -- the coefficients are brought to `0` or `1`
    obtain ⟨α, hα, out, hy⟩ := hx (fun i => x i % 2) fun i => by dsimp; omega
    refine out ((eq_zero_of_small h hb hn hα two_pos hy ?_) ▸ zero_mem _)
    rcases Int.emod_two_eq_zero_or_one (x 0) with a | a <;>
      rcases Int.emod_two_eq_zero_or_one (x 1) with b | b <;>
      rcases Int.emod_two_eq_zero_or_one (x 2) with c | c <;>
      simp only [a, b, c] <;> decide
  · -- the coefficients are brought to `-1`, `0` or `1`
    have key : ∀ z : ℤ, (z + 1) % 3 - 1 = -1 ∨ (z + 1) % 3 - 1 = 0 ∨ (z + 1) % 3 - 1 = 1 :=
      fun z => by omega
    obtain ⟨α, hα, out, hy⟩ := hx (fun i => (x i + 1) % 3 - 1) fun i => by dsimp; omega
    refine out ((eq_zero_of_small h hb hn hα three_pos hy ?_) ▸ zero_mem _)
    rcases key (x 0) with a | a | a <;> rcases key (x 1) with b | b | b <;>
      rcases key (x 2) with c | c | c <;> simp only [a, b, c] <;> decide

/-- The answer in the field `K = ℚ(θ)`. -/
theorem whole_iff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h : θ ^ 3 = 2) (a b c : ℚ) :
    IsIntegral ℤ ((a : K) + b * θ + c * θ ^ 2) ↔
      ∃ x y z : ℤ, a = x ∧ b = y ∧ c = z := by
  obtain ⟨-, hb, hi, -⟩ := two_primes hθ h
  constructor
  · intro hw
    have : (a : K) + b * θ + c * θ ^ 2 ∈ combos (powers θ) := by
      rw [nothing_missing hθ h]; exact hw
    obtain ⟨x, hx⟩ := mem_combos.mp this
    have := Fintype.linearIndependent_iff.mp hb.1 (![a, b, c] - fun i => (x i : ℚ)) (by
      simp [Fin.sum_univ_three, powers, Algebra.smul_def] at hx ⊢
      linear_combination -hx)
    exact ⟨x 0, x 1, x 2, by simpa [sub_eq_zero] using this 0,
      by simpa [sub_eq_zero] using this 1, by simpa [sub_eq_zero] using this 2⟩
  · rintro ⟨x, y, z, rfl, rfl, rfl⟩
    have : combine (powers θ) ![x, y, z] ∈ wholes K := combos_le hi ⟨_, rfl⟩
    change IsIntegral ℤ (∑ i, ![x, y, z] i • powers θ i) at this
    simpa [Fin.sum_univ_three, powers] using this

/-- `x.nt.whole.cube-root-two.solution`: for the real cube root `θ` of two and rational numbers
`a, b, c` the number `a + bθ + cθ²` is an algebraic integer only if `a, b, c` are integers. -/
theorem cube_root_two {θ : ℝ} (h : θ ^ 3 = 2) (a b c : ℚ) :
    IsIntegral ℤ ((a : ℝ) + b * θ + c * θ ^ 2) ↔ ∃ x y z : ℤ, a = x ∧ b = y ∧ c = z := by
  have hi : IsIntegral ℚ θ := .of_pow three_pos (by
    rw [h]; simpa using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 2))
  let L := IntermediateField.adjoin ℚ {θ}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hi
  have : NumberField L := ⟨⟩
  let t : L := IntermediateField.AdjoinSimple.gen ℚ θ
  have ht : (t : ℝ) = θ := IntermediateField.AdjoinSimple.coe_gen ℚ θ
  have top : IntermediateField.adjoin ℚ {t} = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    change IntermediateField.adjoin ℚ {(t : ℝ)} = L
    rw [ht]
  rw [← whole_iff top (Subtype.ext (show (t : ℝ) ^ 3 = 2 by rw [ht, h])) a b c]
  have : (algebraMap L ℝ) ((a : L) + b * t + c * t ^ 2) = a + b * θ + c * θ ^ 2 := by
    rw [← ht]; simp
  rw [← this, isIntegral_algebraMap_iff]

end Arche.Lessons.First.W8Whole.CubeRootTwo
