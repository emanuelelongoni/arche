import Arche.Lessons.DedekindZeta.SharedOrder

/-! The paragraph "The primes 2 and 3" of `nt.dedekind-zeta.false-zeta.witness`: in the fields
`ℚ(⁸√3)` and `ℚ(⁸√48)` the exponents of `2` and of `3` are divisible by `8`. -/

namespace Arche.Lessons.DedekindZeta.FalseZetaRamified
open NumberField Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta.SharedPrimes Arche.Lessons.DedekindZeta.SharedOrder
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {Q : HeightOneSpectrum (𝓞 K)}

omit [NumberField K] in
lemma mem_of_over {p : ℕ} (hQ : Q.asIdeal ∈ Over K p) : (p : 𝓞 K) ∈ Q.asIdeal := by
  have : ((p : ℕ) : ℤ) ∈ Q.asIdeal.under ℤ := by
    rw [← hQ.2.over]; exact mem_span_singleton_self _
  simpa [under_def, mem_comap] using this

omit [NumberField K] in
/-- An element that is congruent to `1` is not in `Q`. -/
lemma notMem_of_sub {x : 𝓞 K} (h : x - 1 ∈ Q.asIdeal) : x ∉ Q.asIdeal := fun hx =>
  Q.isPrime.ne_top ((eq_top_iff_one _).mpr (by simpa using sub_mem hx h))

/-- The prime `3`: `8 v(θ) = e`, for `θ⁸ = 3` and for `θ⁸ = 48`. -/
lemma at_three (hQ : Q.asIdeal ∈ Over K 3) {θ : 𝓞 K} {k : ℕ} (hθ : θ ^ 8 = 3 * 2 ^ k) :
    (8 : ℤ) ∣ ord Q ((3 : ℕ) : K) := by
  have m3 := mem_of_over hQ
  have n2 : (2 : 𝓞 K) ∉ Q.asIdeal := by
    intro h
    refine Q.isPrime.ne_top ((eq_top_iff_one _).mpr ?_)
    have := sub_mem m3 h
    norm_num at this
    exact this
  have e : (θ : K) ^ 8 = 3 * 2 ^ k := by
    have := congrArg (algebraMap (𝓞 K) K) hθ
    simpa only [map_pow, map_mul, map_ofNat] using this
  have := congrArg (ord Q) e
  have two : ord Q (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap (𝓞 K) K) 2]; exact ord_eq_zero Q n2
  rw [ord_pow, ord_mul Q (by norm_num) (by positivity), ord_pow, two] at this
  exact ⟨ord Q (θ : K), by push_cast at this ⊢; linarith⟩

/-- The prime `2` in `ℚ(⁸√3)`: use `θ - 1`. -/
lemma at_two (hQ : Q.asIdeal ∈ Over K 2) {θ : 𝓞 K} (hθ : θ ^ 8 = 3) :
    (8 : ℤ) ∣ ord Q ((2 : ℕ) : K) := by
  have m2 : (2 : 𝓞 K) ∈ Q.asIdeal := by exact_mod_cast mem_of_over hQ
  obtain ⟨γ, rfl⟩ : ∃ γ, θ = γ + 1 := ⟨θ - 1, by ring⟩
  let w : 𝓞 K := 1 - 4 * γ - 14 * γ ^ 2 - 28 * γ ^ 3 - 35 * γ ^ 4 - 28 * γ ^ 5 - 14 * γ ^ 6 - 4 * γ ^ 7
  have e : γ ^ 8 = 2 * w := by simp only [w]; linear_combination hθ
  have mγ : γ ∈ Q.asIdeal :=
    Q.isPrime.mem_of_pow_mem 8 (by rw [e]; exact Ideal.mul_mem_right _ _ m2)
  have nw : w ∉ Q.asIdeal := notMem_of_sub (by
    rw [show w - 1 = γ * (-4 - 14 * γ - 28 * γ ^ 2 - 35 * γ ^ 3 - 28 * γ ^ 4 - 14 * γ ^ 5 -
      4 * γ ^ 6) by simp only [w]; ring]
    exact Ideal.mul_mem_right _ _ mγ)
  have w0 : (w : K) ≠ 0 := by
    intro h
    exact nw (by rw [RingOfIntegers.coe_eq_zero_iff.mp h]; exact zero_mem _)
  have e' : (γ : K) ^ 8 = 2 * w := by
    have := congrArg (algebraMap (𝓞 K) K) e
    simpa only [map_pow, map_mul, map_ofNat] using this
  have := congrArg (ord Q) e'
  rw [ord_pow, ord_mul Q (by norm_num) w0, ord_eq_zero Q nw, add_zero] at this
  exact ⟨ord Q (γ : K), by push_cast at this ⊢; exact this.symm⟩

/-- The prime `2` in `ℚ(⁸√48)`: use `δ = θ²/2`, `π = δ - 1` and `η = θ/π²`. -/
lemma at_two' (hQ : Q.asIdeal ∈ Over K 2) {θ : 𝓞 K} (hθ : θ ^ 8 = 48) :
    (8 : ℤ) ∣ ord Q ((2 : ℕ) : K) := by
  have m2 : (2 : 𝓞 K) ∈ Q.asIdeal := by exact_mod_cast mem_of_over hQ
  have hθK : (θ : K) ^ 8 = 48 := by
    have := congrArg (algebraMap (𝓞 K) K) hθ
    simpa only [map_pow, map_ofNat] using this
  have d4 : ((θ : K) ^ 2 / 2) ^ 4 = 3 := by
    rw [div_pow, ← pow_mul, hθK]; norm_num
  have int : IsIntegral ℤ ((θ : K) ^ 2 / 2) := by
    refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
    rw [d4, ← map_ofNat (algebraMap ℤ K) 3]; exact isIntegral_algebraMap
  let δ : 𝓞 K := ⟨(θ : K) ^ 2 / 2, int⟩
  have δK : (δ : K) = (θ : K) ^ 2 / 2 := rfl
  have δ4 : δ ^ 4 = 3 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_ofNat]; exact d4
  let π : 𝓞 K := δ - 1
  have δπ : δ = π + 1 := by simp [π]
  let w : 𝓞 K := 1 - 2 * π - 3 * π ^ 2 - 2 * π ^ 3
  have e : π ^ 4 = 2 * w := by
    simp only [w]; rw [δπ] at δ4; linear_combination δ4
  have mπ : π ∈ Q.asIdeal :=
    Q.isPrime.mem_of_pow_mem 4 (by rw [e]; exact Ideal.mul_mem_right _ _ m2)
  have nw : w ∉ Q.asIdeal := notMem_of_sub (by
    rw [show w - 1 = π * (-2 - 3 * π - 2 * π ^ 2) by simp only [w]; ring]
    exact Ideal.mul_mem_right _ _ mπ)
  let z : 𝓞 K := 3 + 3 * π + 2 * π ^ 2
  have nz : z ∉ Q.asIdeal := notMem_of_sub (by
    rw [show z - 1 = 2 * (1 + π ^ 2) + π * 3 by simp only [z]; ring]
    exact add_mem (Ideal.mul_mem_right _ _ m2) (Ideal.mul_mem_right _ _ mπ))
  have ne {x : 𝓞 K} (h : x ∉ Q.asIdeal) : (x : K) ≠ 0 := by
    intro h'
    exact h (by rw [RingOfIntegers.coe_eq_zero_iff.mp h']; exact zero_mem _)
  have e' : (π : K) ^ 4 = 2 * w := by
    have := congrArg (algebraMap (𝓞 K) K) e
    simpa only [map_pow, map_mul, map_ofNat] using this
  have w0 := ne nw
  have z0 := ne nz
  have π0 : (π : K) ≠ 0 := by
    intro h; rw [h] at e'
    exact mul_ne_zero two_ne_zero w0 (by rw [← e']; norm_num)
  -- `e = 4k` with `k = v(π)`
  have four : ord Q (2 : K) = 4 * ord Q (π : K) := by
    have := congrArg (ord Q) e'
    rw [ord_pow, ord_mul Q (by norm_num) w0, ord_eq_zero Q nw, add_zero] at this
    push_cast at this; exact this.symm
  have k0 : 0 < ord Q (π : K) := (ord_pos Q (fun h => π0 (RingOfIntegers.coe_eq_zero_iff.mpr h))).mpr mπ
  let η : K := θ / (π : K) ^ 2
  have wK : (w : K) = 1 - 2 * π - 3 * π ^ 2 - 2 * π ^ 3 := by
    simp only [w, map_sub, map_mul, map_pow, map_one, map_ofNat]
  have zK : (z : K) = 3 + 3 * π + 2 * π ^ 2 := by
    simp only [z, map_add, map_mul, map_pow, map_ofNat]
  have πK : (θ : K) ^ 2 = 2 * (π + 1) := by
    have : (δ : K) = π + 1 := by rw [δπ]; rfl
    rw [← this, δK]; field_simp
  have η2 : η ^ 2 * w = π + 1 := by
    simp only [η]
    rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, e', πK]; field_simp
  have prod : (η - 1) * (η + 1) * w = π * z := by
    rw [zK]
    have : (η - 1) * (η + 1) * w = η ^ 2 * w - w := by ring
    rw [this, η2, wK]; ring
  have ne0 : (η - 1) * (η + 1) ≠ 0 := by
    intro h; rw [h, zero_mul] at prod; exact mul_ne_zero π0 z0 prod.symm
  have a0 := left_ne_zero_of_mul ne0
  have b0 := right_ne_zero_of_mul ne0
  have sum := congrArg (ord Q) prod
  rw [ord_mul Q ne0 w0, ord_mul Q a0 b0, ord_mul Q π0 z0, ord_eq_zero Q nw, ord_eq_zero Q nz,
    add_zero, add_zero] at sum
  -- the difference of the two numbers is `2`
  have m1 := min_le_ord Q a0 (two_ne_zero) (by rw [show η - 1 + 2 = η + 1 by ring]; exact b0)
  rw [show η - 1 + 2 = η + 1 by ring] at m1
  have neg2 : ord Q (-2 : K) = ord Q (2 : K) := by rw [ord, Valuation.map_neg, ord]
  have m3 := min_le_ord Q b0 (neg_ne_zero.mpr two_ne_zero)
    (by rw [show η + 1 + -2 = η - 1 by ring]; exact a0)
  rw [show η + 1 + -2 = η - 1 by ring, neg2] at m3
  rw [four] at m1 m3
  have : ord Q ((2 : ℕ) : K) = 4 * ord Q (π : K) := by push_cast; exact four
  rw [this]
  omega

end
end Arche.Lessons.DedekindZeta.FalseZetaRamified
