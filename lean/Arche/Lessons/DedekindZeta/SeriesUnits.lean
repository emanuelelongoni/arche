import Arche.Lessons.DedekindZeta.SharedFields
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Steps 2 and 3 of `x.nt.dedekind-zeta.series.solution`: class number one and the fundamental
unit of a real quadratic field with a small discriminant. -/

namespace Arche.Lessons.DedekindZeta.SeriesUnits
open NumberField Module Finset Units
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
include h2

/-- Step 2. Every class contains an ideal of norm at most `½√D`. -/
lemma class_number_one (h0 : 0 < discr K) (h16 : discr K < 16) : classNumber K = 1 := by
  rw [classNumber, Fintype.card_eq_one_iff]
  refine ⟨1, fun C => ?_⟩
  obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le C
  have lt : minkowskiNormBound K < 2 := by
    have : √((discr K : ℤ) : ℝ) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have : ((discr K : ℤ) : ℝ) < 16 := by exact_mod_cast h16
      linarith
    rw [minkowskiNormBound, h2, (Quadratic.places_pos h2 h0).2, pow_zero, one_mul,
      abs_of_pos (show (0 : ℝ) < discr K by exact_mod_cast h0)]
    norm_num [Nat.factorial]
    linarith
  have a : Ideal.absNorm (I : Ideal (𝓞 K)) < 2 := by exact_mod_cast hI.trans_lt lt
  have b : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have c : (I : Ideal (𝓞 K)) = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [ClassGroup.mk0_eq_one_iff, c]
  exact ⟨1, by simp⟩

/-- Step 3. Write a unit `u > 1` as `(a + b√D)/2`. The conjugate has the absolute value
`1/u < 1`, so `a > 0` and `b > 0`. -/
lemma unit_coordinates (h0 : 0 < discr K) (φ : K →+* ℝ) (u : (𝓞 K)ˣ) (hu : 1 < φ u) :
    ∃ a b : ℤ, 2 * φ u = a + b * √(discr K) ∧ 0 < a ∧ 0 < b ∧
      (a ^ 2 - discr K * b ^ 2 = 4 ∨ a ^ 2 - discr K * b ^ 2 = -4) := by
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  obtain ⟨f⟩ := QuadraticField.nonempty_algEquiv_quadraticAlgebra_int K
  have dm := Int.mul_ediv_add_emod (discr K) 4
  have m4 := (QuadraticCharacter.fundamental h2).1
  have ss : (discr K % 4) ^ 2 = discr K % 4 := by rcases m4 with h | h <;> rw [h] <;> norm_num
  set A := discr K / 4
  set B := discr K % 4
  let ψ : QuadraticAlgebra ℤ A B →+* ℝ :=
    φ.comp ((algebraMap (𝓞 K) K).comp f.symm.toRingEquiv.toRingHom)
  let w : ℝ := ψ QuadraticAlgebra.omega
  let z := f (u : 𝓞 K)
  have hψ : ψ z = φ u := by simp [ψ, z]
  have ww : w ^ 2 = A + B * w := by
    have := congrArg ψ (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := ℤ) (a := A) (b := B))
    simp only [map_add, map_mul, algebraMap_int_eq, eq_intCast, map_intCast] at this
    simp only [w, sq]; exact this
  have hz : φ u = z.re + z.im * w := by
    rw [← hψ]
    conv_lhs => rw [show z = (z.re : QuadraticAlgebra ℤ A B) + (z.im : QuadraticAlgebra ℤ A B) * QuadraticAlgebra.omega by
      ext <;> simp]
    simp [w]
  have hn : QuadraticAlgebra.norm z = 1 ∨ QuadraticAlgebra.norm z = -1 :=
    Int.isUnit_iff.mp ((u.isUnit.map f).map QuadraticAlgebra.norm)
  rw [QuadraticAlgebra.norm_def] at hn
  have dpos : (0 : ℝ) < discr K := by exact_mod_cast h0
  have s0 := Real.sqrt_pos.mpr dpos
  have sq := Real.sq_sqrt dpos.le
  have dR : (4 : ℝ) * A + B = discr K := by exact_mod_cast dm
  have ssR : (B : ℝ) ^ 2 = B := by exact_mod_cast ss
  obtain ⟨b, hb⟩ : ∃ b : ℤ, z.im * (2 * w - B) = b * √(discr K) := by
    have : (2 * w - B) ^ 2 = √(discr K) ^ 2 := by rw [sq, ← dR]; linear_combination 4 * ww + ssR
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
    · exact ⟨z.im, by rw [h]⟩
    · exact ⟨-z.im, by rw [h]; push_cast; ring⟩
  let a : ℤ := 2 * z.re + z.im * B
  have e1 : 2 * φ u = a + b * √(discr K) := by
    rw [← hb, hz]; simp only [a]; push_cast; ring
  have e2 : a ^ 2 - discr K * b ^ 2 = 4 * (z.re * z.re + B * z.re * z.im - A * z.im * z.im) := by
    have h : (z.im : ℝ) ^ 2 * discr K = b ^ 2 * discr K := by
      have := congrArg (· ^ 2) hb
      simp only [mul_pow, sq] at this
      rw [← this]; linear_combination (-(z.im : ℝ) ^ 2) * (4 * ww + ssR + dR)
    have h' : z.im ^ 2 * discr K = b ^ 2 * discr K := by exact_mod_cast h
    simp only [a]
    linear_combination h' + z.im ^ 2 * dm + z.im ^ 2 * ss
  have n4 : a ^ 2 - discr K * b ^ 2 = 4 ∨ a ^ 2 - discr K * b ^ 2 = -4 := by
    rcases hn with h | h
    · left; rw [e2]; linear_combination 4 * h
    · right; rw [e2]; linear_combination 4 * h
  -- the conjugate `v = (a - b√D)/2`
  have conj : |φ u * (a - b * √(discr K))| = 2 := by
    have : 2 * (φ u * (a - b * √(discr K))) = ((a ^ 2 - discr K * b ^ 2 : ℤ) : ℝ) := by
      push_cast; linear_combination (a - b * √(discr K)) * e1 - (b : ℝ) ^ 2 * sq
    rcases n4 with h | h <;> rw [h] at this <;> push_cast at this
    · rw [show φ u * (a - b * √(discr K)) = 2 by linarith]; norm_num
    · rw [show φ u * (a - b * √(discr K)) = -2 by linarith]; norm_num
  rw [abs_mul, abs_of_pos (by linarith)] at conj
  have small : |(a : ℝ) - b * √(discr K)| < 2 := by
    nlinarith [abs_nonneg ((a : ℝ) - b * √(discr K))]
  rw [abs_lt] at small
  refine ⟨a, b, e1, ?_, ?_, n4⟩
  · have : (0 : ℝ) < a := by linarith
    exact_mod_cast this
  · have : (0 : ℝ) < b * √(discr K) := by linarith
    exact_mod_cast (pos_iff_pos_of_mul_pos this).mpr s0

omit h2 in
/-- The smallest unit `ε > 1` generates the units up to the sign. -/
lemma generates (φ : K →+* ℝ) (ε : (𝓞 K)ˣ) (h1 : 1 < φ ε)
    (least : ∀ u : (𝓞 K)ˣ, 1 < φ u → φ ε ≤ φ u) (u : (𝓞 K)ˣ) :
    ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n := by
  have pos (v : (𝓞 K)ˣ) (hv : 0 < φ v) : ∃ n : ℤ, v = ε ^ n := by
    obtain ⟨n, a, b⟩ := exists_mem_Ico_zpow hv h1
    have e0 : (0 : ℝ) < φ ε := by linarith
    have z (n : ℤ) : φ ((ε ^ n : (𝓞 K)ˣ) : K) = φ ε ^ n := by
      have := congrArg Units.val
        (map_zpow (Units.map (φ.comp (algebraMap (𝓞 K) K) : 𝓞 K →* ℝ)) ε n)
      rw [Units.val_zpow_eq_zpow_val] at this
      exact this
    have q : φ ((v * ε ^ (-n) : (𝓞 K)ˣ) : K) = φ v * (φ ε ^ n)⁻¹ := by
      rw [← zpow_neg, ← z]; simp
    refine ⟨n, ?_⟩
    have ge : 1 ≤ φ v * (φ ε ^ n)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (zpow_pos e0 n)]; exact a
    have lt : φ v * (φ ε ^ n)⁻¹ < φ ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (zpow_pos e0 n)]
      rwa [zpow_add_one₀ e0.ne', mul_comm] at b
    have one : φ ((v * ε ^ (-n) : (𝓞 K)ˣ) : K) = 1 := by
      by_contra h
      have := least (v * ε ^ (-n)) (lt_of_le_of_ne (by rw [q]; exact ge) (Ne.symm h))
      rw [q] at this; linarith
    have : v * ε ^ (-n) = 1 := by
      apply Units.ext
      apply RingOfIntegers.coe_injective
      apply φ.injective
      rw [one]; simp
    rw [zpow_neg, _root_.mul_inv_eq_one] at this
    exact this
  have ne : φ u ≠ 0 := by simp
  rcases ne.lt_or_gt with h | h
  · obtain ⟨n, hn⟩ := pos (-u) (by simpa using h)
    exact ⟨n, .inr (by rw [← hn, neg_neg])⟩
  · obtain ⟨n, hn⟩ := pos u h
    exact ⟨n, .inl hn⟩

omit [NumberField K] h2 in
/-- A root of `y² - ty - 1` is a unit. -/
lemma exists_unit {y : K} {t : ℤ} (hy : y ^ 2 - t * y - 1 = 0) : ∃ ε : (𝓞 K)ˣ, (ε : K) = y := by
  have int : IsIntegral ℤ y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X - Polynomial.C 1, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simpa using hy
  let θ : 𝓞 K := ⟨y, int⟩
  have h : θ * (θ - t) = 1 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_sub, map_intCast, map_one]
    change y * (y - t) = 1
    linear_combination hy
  exact ⟨⟨θ, θ - t, h, by rw [mul_comm]; exact h⟩, rfl⟩

end
end Arche.Lessons.DedekindZeta.SeriesUnits
