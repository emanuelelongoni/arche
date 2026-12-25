import Arche.Lessons.Next.N1Factoring.Weights
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# One straight edge without a whole point
-/

namespace Arche.Lessons.Next.N1Factoring.OneEdge

open Polynomial Weights

section Criterion

variable {K : Type*} [Field K] (V : Val K)

/-- Step 1. With `s = m / n` the weight of `f` is `v(a₀) = v(aₙ) + s n`. -/
theorem step1 {f : K[X]} (hf : f ≠ 0) (hn : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) (s : ℝ)
    (hs : s * f.natDegree = V.ord (f.coeff 0) - V.ord (f.coeff f.natDegree))
    (h : ∀ i ≤ f.natDegree, f.coeff i ≠ 0 → (V.ord (f.coeff f.natDegree) : ℝ) +
      (V.ord (f.coeff 0) - V.ord (f.coeff f.natDegree) : ℤ) * (f.natDegree - i) / f.natDegree ≤
        V.ord (f.coeff i)) :
    V.weight s f hf = V.ord (f.coeff 0) ∧
    V.weight s f hf = V.ord (f.coeff f.natDegree) + s * f.natDegree := by
  have hN : (0 : ℝ) < f.natDegree := by exact_mod_cast hn
  have h1 : V.weight s f hf = V.ord (f.coeff 0) := by
    apply le_antisymm
    · simpa using V.weight_le s hf h0
    · refine V.le_weight s hf fun i hi => ?_
      have h2 := h i (le_natDegree_of_ne_zero hi) hi
      push_cast at h2
      rw [← hs, mul_right_comm, mul_div_assoc, div_self hN.ne', mul_one] at h2
      linarith
  exact ⟨h1, by rw [h1, hs]; ring⟩

/-- Step 2. In `f = g h` each factor has its weight at both of its ends. -/
theorem step2 {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0) (s : ℝ) (h0 : (g * h).coeff 0 ≠ 0)
    (h1 : V.weight s (g * h) (mul_ne_zero hg hh) = V.ord ((g * h).coeff 0))
    (h2 : V.weight s (g * h) (mul_ne_zero hg hh) =
      V.ord ((g * h).coeff (g * h).natDegree) + s * (g * h).natDegree) :
    g.coeff 0 ≠ 0 ∧ V.weight s g hg = V.ord (g.coeff 0) ∧
    V.weight s g hg = V.ord (g.coeff g.natDegree) + s * g.natDegree := by
  rw [mul_coeff_zero] at h0 h1
  have hb := left_ne_zero_of_mul h0
  have hc := right_ne_zero_of_mul h0
  have hbk : g.coeff g.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hg
  have hcl : h.coeff h.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hh
  rw [V.weight_mul s hg hh] at h1 h2
  rw [V.ord_mul hb hc, Int.cast_add] at h1
  rw [natDegree_mul hg hh, coeff_mul_degree_add_degree, leadingCoeff, leadingCoeff, V.term s hbk hcl] at h2
  have g0 := V.weight_le s hg hb
  have h0 := V.weight_le s hh hc
  have g1 := V.weight_le s hg hbk
  have h1' := V.weight_le s hh hcl
  simp only [Nat.cast_zero, mul_zero, add_zero] at g0 h0
  exact ⟨hb, by linarith, by linarith⟩

/-- Step 3. The degree of a factor is `0` or `n`. -/
theorem step3 {m : ℤ} {n k : ℕ} (hn : 1 ≤ n) (hc : Int.gcd m n = 1) (hk : k ≤ n) (a b : ℤ)
    (h : (m : ℝ) / n * k = a - b) : k = 0 ∨ k = n := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (m : ℝ) * k = n * (a - b) := by rw [← h]; field_simp
  have h2 : m * k = n * (a - b) := by exact_mod_cast h1
  have h3 : (n : ℤ) ∣ k :=
    Int.dvd_of_dvd_mul_right_of_gcd_one ⟨a - b, h2⟩ (by rwa [Int.gcd_comm])
  obtain ⟨q, rfl⟩ := Int.natCast_dvd_natCast.1 h3
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left; simp
  · right; exact le_antisymm hk (Nat.le_mul_of_pos_right n hq)

/-- The criterion. -/
theorem criterion (f : K[X]) (hn : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0)
    (hc : Int.gcd (V.ord (f.coeff 0) - V.ord (f.coeff f.natDegree)) f.natDegree = 1)
    (h : ∀ i ≤ f.natDegree, f.coeff i ≠ 0 → (V.ord (f.coeff f.natDegree) : ℝ) +
      (V.ord (f.coeff 0) - V.ord (f.coeff f.natDegree) : ℤ) * (f.natDegree - i) / f.natDegree ≤
        V.ord (f.coeff i)) : Irreducible f := by
  have hf : f ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun g q hgq => ?_⟩
  subst hgq
  have hg := left_ne_zero_of_mul hf
  have hq := right_ne_zero_of_mul hf
  have hN : ((g * q).natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : (g * q).natDegree ≠ 0)
  set m : ℤ := V.ord ((g * q).coeff 0) - V.ord ((g * q).coeff (g * q).natDegree) with hm
  obtain ⟨w0, w1⟩ := step1 V hf hn h0 ((m : ℝ) / (g * q).natDegree)
    (by rw [div_mul_cancel₀ _ hN, hm]; push_cast; ring) h
  obtain ⟨-, e0, e1⟩ := step2 V hg hq _ h0 w0 w1
  have hdeg := natDegree_mul hg hq
  rcases step3 hn hc (k := g.natDegree) (by omega) (V.ord (g.coeff 0))
    (V.ord (g.coeff g.natDegree)) (by linarith) with h1 | h1
  · left
    rw [eq_C_of_natDegree_eq_zero h1] at hg ⊢
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 (C_ne_zero.1 hg))
  · right
    have h2 : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h2] at hq ⊢
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 (C_ne_zero.1 hq))

/-- Part (b). The coefficients between the ends are `0`, and `m = v(c)`. -/
theorem binomial (n : ℕ) (hn : 1 ≤ n) (c : K) (hc : c ≠ 0) (hg : Int.gcd (V.ord c) n = 1) :
    Irreducible (X ^ n + C c : K[X]) := by
  have hd : (X ^ n + C c : K[X]).natDegree = n := natDegree_X_pow_add_C
  have hc0 : (X ^ n + C c : K[X]).coeff 0 = c := by
    rw [coeff_add, coeff_X_pow, coeff_C_zero, ite_eq_right (by omega), zero_add]
  have hcn : (X ^ n + C c : K[X]).coeff n = 1 := by
    rw [coeff_add, coeff_X_pow, coeff_C, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply criterion V _ (by rwa [hd]) (by rwa [hc0])
  · rw [hd, hc0, hcn, V.ord_one, sub_zero]; exact hg
  · rw [hd, hc0, hcn, V.ord_one, sub_zero]
    intro i hi h0
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hc0]; simp [mul_div_assoc, div_self hN]
    · rcases hi.eq_or_lt with rfl | hlt
      · rw [hcn, V.ord_one]; simp
      · exact absurd (by rw [coeff_add, coeff_X_pow, coeff_C, ite_eq_right (by omega),
          ite_eq_right (by omega), add_zero]) h0

end Criterion

/-! ## The exponent of a prime number -/

theorem padic_int (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) (k : ℕ) :
    (k : ℤ) ≤ (padic p).ord (a : ℚ) ↔ (p : ℤ) ^ k ∣ a := by
  rw [padic_ord p (by exact_mod_cast ha), padicValRat.of_int, padicValInt_dvd_iff,
    or_iff_right ha, Int.ofNat_le]

/-- Part (a), Eisenstein's criterion: `v(aₙ) = 0`, `m = v(a₀) = 1`, `v(aᵢ) ≥ 1 ≥ (n - i) / n`. -/
theorem eisenstein (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hn : 1 ≤ f.natDegree)
    (h1 : ¬ (p : ℤ) ∣ f.coeff f.natDegree) (h2 : ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i)
    (h3 : ¬ (p : ℤ) ^ 2 ∣ f.coeff 0) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hd : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f
  have hco (i : ℕ) : (f.map (Int.castRingHom ℚ)).coeff i = (f.coeff i : ℚ) := by simp
  have hN : (0 : ℝ) < f.natDegree := by exact_mod_cast hn
  have a0 : f.coeff 0 ≠ 0 := fun h => h3 (by simp [h])
  have an : f.coeff f.natDegree ≠ 0 := fun h => h1 (by simp [h])
  have v0 : (padic p).ord (f.coeff 0 : ℚ) = 1 := by
    have := (padic_int p a0 1).2 (by simpa using h2 0 (by omega))
    have := mt (padic_int p a0 2).1 h3
    push_cast at *; omega
  have vn : (padic p).ord (f.coeff f.natDegree : ℚ) = 0 := by
    have := (padic_int p an 0).2 (by simp)
    have := mt (padic_int p an 1).1 (by simpa using h1)
    push_cast at *; omega
  apply criterion (padic p) _ (by rwa [hd]) (by rw [hco]; exact_mod_cast a0)
  · rw [hd, hco, hco, v0, vn]; simp
  · rw [hd, hco, hco, v0, vn]
    intro i hi h0
    rw [hco] at h0 ⊢
    have h0 : f.coeff i ≠ 0 := by exact_mod_cast h0
    rcases hi.eq_or_lt with rfl | hlt
    · rw [vn]; simp
    · have h4 : (1 : ℝ) ≤ (padic p).ord (f.coeff i : ℚ) := by
        exact_mod_cast (padic_int p h0 1).2 (by simpa using h2 i hlt)
      refine le_trans ?_ h4
      have h5 : ((f.natDegree : ℝ) - i) / f.natDegree ≤ 1 := by
        rw [div_le_one hN]
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      simpa using h5

/-- The example of part (b), with `p = 2` and `m = 2`. -/
theorem example_four (n : ℕ) (hn : Odd n) : Irreducible (X ^ n + 4 : ℚ[X]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have v4 : (padic 2).ord (4 : ℚ) = 2 := by
    have h1 := (padic_int 2 (a := 4) (by norm_num) 2).2 (by norm_num)
    have h2 := mt (padic_int 2 (a := 4) (by norm_num) 3).1 (by norm_num)
    push_cast at *; omega
  have := binomial (padic 2) n hn.pos 4 (by norm_num) (by
    rw [v4]; exact (Nat.coprime_two_left.2 hn))
  rwa [map_ofNat] at this

/-! ## The exponent of the prime `Y` -/

section Bivariate

variable (k : Type*) [Field k]

/-- The exponent of the prime `Y` of `k[Y]` in the elements of the field of fractions `k(Y)`. -/
noncomputable def yadic : Val (RatFunc k) :=
  Val.ofInt (fun a => -WithZero.log ((idealX k).valuation (RatFunc k) a))
    (fun a b ha hb => by
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
        ((Valuation.ne_zero_iff _).2 hb), neg_add])
    (fun a b ha hb hab => by
      have h := ((idealX k).valuation (RatFunc k)).map_add a b
      have ha' := (Valuation.ne_zero_iff ((idealX k).valuation (RatFunc k))).2 ha
      have hb' := (Valuation.ne_zero_iff ((idealX k).valuation (RatFunc k))).2 hb
      have hab' := (Valuation.ne_zero_iff ((idealX k).valuation (RatFunc k))).2 hab
      rcases le_max_iff.1 h with h | h
      · exact (min_le_left _ _).trans (neg_le_neg ((WithZero.log_le_log hab' ha').2 h))
      · exact (min_le_right _ _).trans (neg_le_neg ((WithZero.log_le_log hab' hb').2 h)))

theorem yadic_pow (m : ℕ) : (yadic k).ord (-(RatFunc.X : RatFunc k) ^ m) = m := by
  rw [yadic, Val.ofInt_ord _ _ _ (neg_ne_zero.2 (pow_ne_zero m RatFunc.X_ne_zero)),
    Valuation.map_neg, map_pow, valuation_X_eq_neg_one, WithZero.log_pow, WithZero.log_exp]
  simp

theorem monic_binomial (n m : ℕ) (hn : 1 ≤ n) : (X ^ n - C (X ^ m) : k[X][X]).Monic :=
  monic_X_pow_sub_C _ (by omega)

/-- Part (c), coprime exponents: irreducible over `k(Y)` by (b), and monic. -/
theorem coprime_case (m n : ℕ) (hn : 1 ≤ n) (h : Nat.gcd m n = 1) :
    Irreducible (X ^ n - C (X ^ m) : k[X][X]) := by
  rw [(monic_binomial k n m hn).irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)]
  have := binomial (yadic k) n hn (-(RatFunc.X : RatFunc k) ^ m)
    (neg_ne_zero.2 (pow_ne_zero m RatFunc.X_ne_zero)) (by rw [yadic_pow]; exact h)
  simpa [sub_eq_add_neg, Polynomial.map_sub, RatFunc.algebraMap_X] using this

/-- Part (c), a common divisor `d > 1`: the factor `X^(n/d) - Y^(m/d)`. -/
theorem common_case (a b d : ℕ) (ha : 1 ≤ a) (hd : 1 < d) :
    ¬ Irreducible (X ^ (a * d) - C (X ^ (b * d)) : k[X][X]) := by
  intro h
  have h1 : (X ^ a - C (X ^ b) : k[X][X]) ∣ X ^ (a * d) - C (X ^ (b * d)) := by
    have h2 : (X : k[X][X]) ^ (a * d) = (X ^ a) ^ d := pow_mul _ _ _
    have h3 : (C (X ^ (b * d)) : k[X][X]) = C (X ^ b) ^ d := by rw [pow_mul, C_pow]
    rw [h2, h3]
    exact sub_dvd_pow_sub_pow (X ^ a : k[X][X]) (C (X ^ b)) d
  obtain ⟨q, hq⟩ := h1
  have had : a < a * d := by nlinarith
  have hdeg := congrArg natDegree hq
  have hne : (X ^ (a * d) - C (X ^ (b * d)) : k[X][X]) ≠ 0 := h.ne_zero
  rw [hq] at hne
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), natDegree_X_pow_sub_C,
    natDegree_X_pow_sub_C] at hdeg
  rcases h.isUnit_or_isUnit hq with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_sub_C] at this; omega
  · have := natDegree_eq_zero_of_isUnit hu; omega

theorem bivariate (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Irreducible (X ^ n - C (X ^ m) : k[X][X]) ↔ Nat.gcd m n = 1 := by
  refine ⟨fun h => ?_, coprime_case k m n hn⟩
  by_contra hne
  have hpos := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left m n
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_right m n
  set d := Nat.gcd m n
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ha; omega
  refine common_case k a b d ha1 (by omega) ?_
  rwa [mul_comm a, mul_comm b, ← ha, ← hb]

end Bivariate

/-- ring.factoring.one-edge.proof: the criterion for one edge, Eisenstein's criterion (a), the
binomials (b) with the example `X ^ n + 4`, and (c) for `X ^ n - Y ^ m`, where `k[X, Y]` is
`k[Y][X]`. The condition on the `aᵢ` is stated for `aᵢ ≠ 0`, since `v(0) = ∞`. -/
theorem one_edge :
    (∀ (K : Type*) [Field K] (V : Val K) (f : K[X]) (n : ℕ) (m : ℤ), f.natDegree = n → 1 ≤ n →
      f.coeff 0 ≠ 0 → m = V.ord (f.coeff 0) - V.ord (f.coeff n) → Int.gcd m n = 1 →
      (∀ i ≤ n, f.coeff i ≠ 0 →
        (V.ord (f.coeff n) : ℝ) + m * (n - i) / n ≤ V.ord (f.coeff i)) → Irreducible f) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : ℤ[X]), 1 ≤ f.natDegree → ¬ (p : ℤ) ∣ f.coeff f.natDegree →
      (∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) → ¬ (p : ℤ) ^ 2 ∣ f.coeff 0 →
      Irreducible (f.map (Int.castRingHom ℚ))) ∧
    (∀ (K : Type*) [Field K] (V : Val K) (n : ℕ) (c : K), 1 ≤ n → c ≠ 0 →
      Int.gcd (V.ord c) n = 1 → Irreducible (X ^ n + C c : K[X])) ∧
    (∀ n : ℕ, Odd n → Irreducible (X ^ n + 4 : ℚ[X])) ∧
    (∀ (k : Type*) [Field k] (m n : ℕ), 1 ≤ m → 1 ≤ n →
      (Irreducible (X ^ n - C (X ^ m) : k[X][X]) ↔ Nat.gcd m n = 1)) := by
  refine ⟨?_, fun p _ f => eisenstein p f, fun K _ V n c hn hc => binomial V n hn c hc,
    example_four, fun k _ m n => bivariate k m n⟩
  rintro K _ V f n m rfl hn h0 rfl hc h
  exact criterion V f hn h0 hc h

end Arche.Lessons.Next.N1Factoring.OneEdge
