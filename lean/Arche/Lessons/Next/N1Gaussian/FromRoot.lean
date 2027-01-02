import Arche.Lessons.Next.N1Gaussian.Shared

/-!
# From a root modulo `p` to an element of norm `p`

The ring `R = ℤ[θ]` with `θ² = tθ - k`, `t² < 4k`, is the ring `R t k` of `Shared.lean`.
-/

namespace Arche.Lessons.Next.N1Gaussian.FromRoot

open QuadraticAlgebra Shared

variable {t k : ℤ}

/-- Step 3. The kernel of `x + yθ ↦ x + ya` is the ideal `(p, θ - a)`. -/
theorem kernel {p : ℕ} {a : ℤ} (ha : (p : ℤ) ∣ a ^ 2 - t * a + k) :
    RingHom.ker (evalMod p a ha) = Ideal.span {(p : R t k), theta t k - (a : R t k)} := by
  apply le_antisymm
  · intro z hz
    -- `x + ya = pm`, and then `x + yθ = pm + y(θ - a)`
    have h1 : ((z.re + z.im * a : ℤ) : ZMod p) = 0 := by
      simpa [RingHom.mem_ker] using hz
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
    rw [Ideal.mem_span_pair]
    refine ⟨(m : R t k), (z.im : R t k), ?_⟩
    ext
    · simp; linarith
    · simp
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · simp [RingHom.mem_ker]
    · simp [RingHom.mem_ker]

/-- Step 3. The ideal `(p, θ - a)` does not contain `1`. -/
theorem one_notMem {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : (p : ℤ) ∣ a ^ 2 - t * a + k) :
    (1 : R t k) ∉ Ideal.span {(p : R t k), theta t k - (a : R t k)} := by
  have := Fact.mk hp
  rw [← kernel ha, RingHom.mem_ker, map_one]
  exact one_ne_zero

/-- Step 4. A single generator of `(p, θ - a)` has norm `p`. -/
theorem generator_norm (h : t ^ 2 < 4 * k) {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : (p : ℤ) ∣ a ^ 2 - t * a + k) {π : R t k}
    (hπ : Ideal.span {(p : R t k), theta t k - (a : R t k)} = Ideal.span {π}) :
    norm π = p := by
  -- `p = πu`, so `p² = N(π)N(u)`
  have hpπ : (p : R t k) ∈ Ideal.span {π} := hπ ▸ Ideal.subset_span (by simp)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 hpπ
  have hN : (p : ℤ) ^ 2 = norm π * norm u := by rw [← map_mul, ← hu, QuadraticAlgebra.norm_natCast]
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨i, hi, hi'⟩ := (dvd_prime_pow hp' 2).1 (Dvd.intro _ hN.symm)
  have hi'' : norm π = (p : ℤ) ^ i :=
    Int.eq_of_associated_of_nonneg hi' (norm_nonneg h π) (by positivity)
  interval_cases i
  · -- `N(π) = 1`: then `π` is a unit and the ideal contains `1`
    exfalso
    apply one_notMem hp ha
    rw [hπ, Ideal.span_singleton_eq_top.2 (isUnit_of_norm (by simpa using hi''))]
    trivial
  · simpa using hi''
  · -- `N(π) = p²`: then `u` is a unit, `(π) = (p)`, and `p` divides `θ - a`
    exfalso
    have hu1 : norm u = 1 := by
      rw [hi''] at hN
      exact (mul_eq_left₀ (pow_ne_zero 2 hp'.ne_zero)).1 hN.symm
    have h1 : Ideal.span {π} = Ideal.span {(p : R t k)} := by
      rw [hu, Ideal.span_singleton_mul_right_unit (isUnit_of_norm hu1)]
    have h2 : theta t k - (a : R t k) ∈ Ideal.span {(p : R t k)} := by
      rw [← h1, ← hπ]; exact Ideal.subset_span (by simp)
    have h3 : ((p : ℤ) : R t k) ∣ theta t k - (a : R t k) := by
      rw [Int.cast_natCast]; exact Ideal.mem_span_singleton.1 h2
    have h4 : (p : ℤ) ∣ 1 := by simpa using (int_dvd_iff.1 h3).2
    exact hp'.not_isUnit (isUnit_of_dvd_one h4)

/-- Step 5. If `p` is a value of the form, then `X² - tX + k` has a root modulo `p`. -/
theorem root_of_value {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hxy : x ^ 2 + t * x * y + k * y ^ 2 = p) : ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + k := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hy : ¬ (p : ℤ) ∣ y := by
    rintro ⟨v, rfl⟩
    have h1 : (p : ℤ) ∣ x ^ 2 := ⟨1 - t * x * v - k * p * v ^ 2, by linear_combination hxy⟩
    obtain ⟨u, rfl⟩ := hp'.dvd_of_dvd_pow h1
    -- the left side is divisible by `p²`
    have h2 : (p : ℤ) * (p * (u ^ 2 + t * u * v + k * v ^ 2)) = p * 1 := by
      linear_combination hxy
    exact hp'.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp'.ne_zero h2))
  -- `y` can be inverted modulo `p`
  obtain ⟨m, n, hmn⟩ := (hp'.coprime_iff_not_dvd.2 hy)
  -- `a = -nx`, so that `ya = -x + mxp`
  have ha : y * (-(n * x)) = -x + p * (m * x) := by linear_combination (-x) * hmn
  refine ⟨-(n * x), ?_⟩
  have h1 : (p : ℤ) ∣ y ^ 2 * ((-(n * x)) ^ 2 - t * (-(n * x)) + k) := by
    have : y ^ 2 * ((-(n * x)) ^ 2 - t * (-(n * x)) + k)
        = (y * (-(n * x))) ^ 2 - t * y * (y * (-(n * x))) + k * y ^ 2 := by ring
    rw [this, ha]
    exact ⟨1 - 2 * m * x ^ 2 + p * (m * x) ^ 2 - t * y * m * x, by linear_combination hxy⟩
  exact (hp'.dvd_or_dvd h1).resolve_left fun h2 => hy (hp'.dvd_of_dvd_pow h2)

/-- `ring.quadratic.prime-from-root.proof`. For `t² < 4k` and a complex root `θ` of
`f = X² - tX + k`:
the numbers `x + yθ` form the ring `ℤ[θ]`, their coordinates are determined, and
`|x + yθ|² = x² + txy + ky²`. For a prime number `p`:
(a) if `f(a) ≡ 0` modulo `p`, then `x + yθ ↦ x + ya` is a homomorphism onto `𝔽_p` with kernel
`(p, θ - a)`, and a single generator of this ideal has norm `p`;
(b) if some element has norm `p`, then `f` has a root modulo `p`;
and if all ideals are principal, then `p` is a value of the form exactly if `f` has a root. -/
theorem prime_from_root (h : t ^ 2 < 4 * k) {θ : ℂ} (hθ : θ ^ 2 - t * θ + k = 0) :
    ((Subring.closure {θ} : Set ℂ) = {w | ∃ x y : ℤ, w = x + y * θ} ∧
      (emb hθ).range = Subring.closure {θ} ∧ Function.Injective (emb hθ) ∧
      ∀ x y : ℤ, emb hθ ⟨x, y⟩ = x + y * θ ∧
        ‖(x + y * θ : ℂ)‖ ^ 2 = ((x ^ 2 + t * x * y + k * y ^ 2 : ℤ) : ℝ) ∧
        norm (⟨x, y⟩ : R t k) = x ^ 2 + t * x * y + k * y ^ 2) ∧
    ∀ p : ℕ, p.Prime →
      (∀ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + k →
        (∃ φ : R t k →+* ZMod p, (∀ x y : ℤ, φ ⟨x, y⟩ = ((x + y * a : ℤ) : ZMod p)) ∧
          Function.Surjective φ ∧
          RingHom.ker φ = Ideal.span {(p : R t k), theta t k - (a : R t k)}) ∧
        ∀ π : R t k, Ideal.span {(p : R t k), theta t k - (a : R t k)} = Ideal.span {π} →
          norm π = p) ∧
      ((∃ π : R t k, norm π = p) → ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + k) ∧
      ((∀ I : Ideal (R t k), ∃ π, I = Ideal.span {π}) →
        ((∃ x y : ℤ, x ^ 2 + t * x * y + k * y ^ 2 = p) ↔
          ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + k)) := by
  refine ⟨⟨?_, emb_range hθ, emb_injective h hθ, fun x y => ⟨rfl, ?_, norm_mk x y⟩⟩, ?_⟩
  · rw [← emb_range hθ]
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.re, z.im, rfl⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨⟨x, y⟩, rfl⟩
  · rw [← norm_mk x y, ← norm_emb h hθ]; rfl
  intro p hp
  have hb : (∃ π : R t k, norm π = p) → ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + k := by
    rintro ⟨π, hπ⟩
    exact root_of_value hp ((norm_eq π).symm.trans hπ)
  refine ⟨fun a ha => ⟨⟨evalMod p a ha, fun x y => by simp, evalMod_surjective ha, kernel ha⟩,
    fun π hπ => generator_norm h hp ha hπ⟩, hb, fun hI => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hxy⟩
    exact hb ⟨⟨x, y⟩, (norm_mk x y).trans hxy⟩
  · -- Step 6
    rintro ⟨a, ha⟩
    obtain ⟨π, hπ⟩ := hI (Ideal.span {(p : R t k), theta t k - (a : R t k)})
    exact ⟨π.re, π.im, (norm_eq π).symm.trans (generator_norm h hp ha hπ)⟩

/-- The example of `ring.quadratic.prime-from-root`: the root `-469` of `X² + 1` modulo `1009`,
the three divisions of Euclid's algorithm in `ℤ[i]`, the one generator, and `1009 = 28² + 15²`. -/
theorem example_1009 :
    Nat.Prime 1009 ∧ (469 : ℤ) ^ 2 + 1 = 218 * 1009 ∧
    (1009 : ℤ) ∣ (-469) ^ 2 - 0 * (-469) + 1 ∧
    (1009 : Gauss) = 2 * ⟨469, 1⟩ + ⟨71, -2⟩ ∧
    (⟨469, 1⟩ : Gauss) = 7 * ⟨71, -2⟩ + ⟨-28, 15⟩ ∧
    (⟨71, -2⟩ : Gauss) = ⟨-2, -1⟩ * ⟨-28, 15⟩ + 0 ∧
    Ideal.span {(1009 : Gauss), theta 0 1 - ((-469 : ℤ) : Gauss)} = Ideal.span {⟨-28, 15⟩} ∧
    norm (⟨-28, 15⟩ : Gauss) = 1009 ∧ (1009 : ℤ) = 28 ^ 2 + 15 ^ 2 := by
  have h1 : (1009 : Gauss) = 2 * ⟨469, 1⟩ + ⟨71, -2⟩ := by ext <;> simp
  have h2 : (⟨469, 1⟩ : Gauss) = 7 * ⟨71, -2⟩ + ⟨-28, 15⟩ := by ext <;> simp
  have h3 : (⟨71, -2⟩ : Gauss) = ⟨-2, -1⟩ * ⟨-28, 15⟩ + 0 := by ext <;> simp
  have h0 : theta 0 1 - ((-469 : ℤ) : Gauss) = ⟨469, 1⟩ := by ext <;> simp
  refine ⟨by norm_num, by norm_num, by norm_num, h1, h2, h3, ?_, by simp [gauss_norm],
    by norm_num⟩
  rw [h0]
  apply le_antisymm
  · rw [Ideal.span_le]
    have h4 : (⟨-28, 15⟩ : Gauss) ∣ ⟨71, -2⟩ := ⟨⟨-2, -1⟩, by rw [h3]; ring⟩
    have h5 : (⟨-28, 15⟩ : Gauss) ∣ ⟨469, 1⟩ := by
      rw [h2]; exact dvd_add (h4.mul_left _) dvd_rfl
    have h6 : (⟨-28, 15⟩ : Gauss) ∣ 1009 := by
      rw [h1]; exact dvd_add (h5.mul_left _) h4
    rintro z (rfl | rfl)
    · exact Ideal.mem_span_singleton.2 h6
    · exact Ideal.mem_span_singleton.2 h5
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    exact ⟨-7, 15, by ext <;> simp⟩

/-- "One generator is needed" of `ring.quadratic.prime-from-root`: in `ℤ[√-5]` (`t = 0`, `k = 5`)
the number `1` is a root of `X² + 5` modulo `3`, but `x² + 5y² = 3` has no solution in integers,
so the ideal `(3, √-5 - 1)` does not have one generator. -/
theorem generator_needed :
    ((3 : ℕ) : ℤ) ∣ 1 ^ 2 - 0 * 1 + 5 ∧ (¬ ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 3) ∧
    ¬ ∃ π : R 0 5, Ideal.span {((3 : ℕ) : R 0 5), theta 0 5 - ((1 : ℤ) : R 0 5)}
      = Ideal.span {π} := by
  have h1 : ((3 : ℕ) : ℤ) ∣ 1 ^ 2 - 0 * 1 + 5 := by norm_num
  have h2 : ¬ ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 3 := by
    rintro ⟨x, y, hxy⟩
    have hy : y = 0 := by
      by_contra h0
      have := pow_pos (abs_pos.2 h0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x]
    subst hy
    have h3 : x < 2 := by nlinarith
    have h4 : -2 < x := by nlinarith
    interval_cases x <;> omega
  refine ⟨h1, h2, ?_⟩
  rintro ⟨π, hπ⟩
  refine h2 ⟨π.re, π.im, ?_⟩
  have := generator_norm (by norm_num) Nat.prime_three h1 hπ
  rw [norm_eq] at this
  push_cast at this
  linarith

end Arche.Lessons.Next.N1Gaussian.FromRoot
