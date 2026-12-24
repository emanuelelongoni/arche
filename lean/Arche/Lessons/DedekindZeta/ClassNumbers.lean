import Arche.Lessons.DedekindZeta.FiniteSums
import Arche.Lessons.DedekindZeta.SharedFields

/-! Class numbers from the formula of Dirichlet: `x.nt.dedekind-zeta.class-numbers.solution`. -/

namespace Arche.Lessons.DedekindZeta.ClassNumbers
open NumberField Module Finset Units
open Arche.Lessons.DedekindZeta.SharedQuadratic Arche.Lessons.DedekindZeta.SharedFields
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
include h2

/-- The criterion for splitting, for a root `y` in `K` of `x² - tx + n` with `t² - 4n = D`:
`χ(p)` is `1` if the polynomial has a root modulo `p`, and `-1` otherwise. -/
lemma split {y : K} {t n : ℤ} (hy : y ^ 2 - t * y + n = 0) (hD : discr K = t ^ 2 - 4 * n)
    {p : ℕ} (hp : p.Prime) (hpD : ¬ (p : ℤ) ∣ discr K) :
    ((∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - t * r + n) → chi K p = 1) ∧
    ((¬ ∃ r : ZMod p, r ^ 2 - t * r + n = 0) → chi K p = -1) := by
  have int : IsIntegral ℤ y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simpa using hy
  let θ : 𝓞 K := ⟨y, int⟩
  have hθ : θ ^ 2 - t * θ + n = 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_intCast, map_zero]
    exact hy
  have key := value_eq_one_iff h2 hθ hD hp hpD
  rw [chi_prime K hp]
  refine ⟨key.mpr, fun h => ?_⟩
  have h1 : value K p ≠ 1 := by
    intro hv
    obtain ⟨r, hr⟩ := key.mp hv
    exact h ⟨r, by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr⟩
  have h0 := mt (value_eq_zero_iff h2 hp).mp hpD
  rcases cases h2 hp with ⟨-, -, v⟩ | ⟨-, -, v⟩ | ⟨-, -, v⟩
  exacts [absurd v h1, v, absurd v h0]

omit h2 in
lemma odd_sum {s : Finset ℕ} {f : ℕ → ℤ} (h : ∀ a ∈ s, Odd (f a)) :
    Odd (∑ a ∈ s, f a) ↔ Odd s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Int.odd_add', Nat.odd_add_one,
      ← ih fun b hb => h b (mem_insert_of_mem hb), Int.not_odd_iff_even]
    have := h a (mem_insert_self a s)
    simp only [← Int.not_odd_iff_even]
    tauto

/-- Step 1. -/
theorem five {x : K} (hx : x ^ 2 = -5) : classNumber K = 2 := by
  have hD : discr K = -20 := by
    refine discr_unique h2 (z := 2 * x) ?_ ?_ (by rw [mul_pow, hx]; norm_num)
    · rw [Int.isFundamentalDiscr_iff_squarefree]
      refine .inr ⟨by norm_num, ?_, by norm_num⟩
      rw [← Int.squarefree_natAbs]
      exact (by norm_num : Nat.Prime 5).squarefree
    · rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]
  have m : (discr K).natAbs = 20 := by rw [hD]; rfl
  have zero (p : ℕ) (hp : p.Prime) (h : (p : ℤ) ∣ -20) : chi K p = 0 := by
    rw [chi_prime K hp, value_eq_zero_iff h2 hp, hD]; exact h
  have mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) := chi_mul K ha hb
  have hy : x ^ 2 - (0 : ℤ) * x + (5 : ℤ) = 0 := by rw [hx]; push_cast; ring
  have c1 : chi K 1 = 1 := chi_one K
  have c2 : chi K 2 = 0 := zero 2 (by norm_num) (by norm_num)
  have c3 : chi K 3 = 1 := by
    exact (split h2 hy (by rw [hD]; norm_num) (p := 3) (by norm_num) (by rw [hD]; norm_num)).1 ⟨1, by norm_num⟩
  have c4 : chi K 4 = 0 := by rw [mul 2 2 (by norm_num) (by norm_num), c2, zero_mul]
  have c5 : chi K 5 = 0 := zero 5 (by norm_num) (by norm_num)
  have c6 : chi K 6 = 0 := by rw [mul 2 3 (by norm_num) (by norm_num), c2, zero_mul]
  have c7 : chi K 7 = 1 := by
    exact (split h2 hy (by rw [hD]; norm_num) (p := 7) (by norm_num) (by rw [hD]; norm_num)).1 ⟨3, by norm_num⟩
  have c8 : chi K 8 = 0 := by rw [mul 2 4 (by norm_num) (by norm_num), c2, zero_mul]
  have c9 : chi K 9 = 1 := by rw [mul 3 3 (by norm_num) (by norm_num), c3, one_mul]
  have h := ((FiniteSums.finite_sums K h2 (by rw [hD]; norm_num)).2.2 (by rw [m]; norm_num)).2
  have set : (Icc 1 (20 - 1)).filter (fun a => 2 * a < 20) = Icc 1 9 := by decide
  rw [m, set, c2] at h
  simp only [sum_Icc_succ_top (show 1 ≤ 8 + 1 by norm_num), Nat.reduceAdd, sum_Icc_succ_top (show 1 ≤ 7 + 1 by norm_num),
    sum_Icc_succ_top (show 1 ≤ 6 + 1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5 + 1 by norm_num),
    sum_Icc_succ_top (show 1 ≤ 4 + 1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3 + 1 by norm_num),
    sum_Icc_succ_top (show 1 ≤ 2 + 1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num),
    Icc_self, sum_singleton, c1, c2, c3, c4, c5, c6, c7, c8, c9] at h
  norm_num at h
  exact_mod_cast h

/-- Step 2. -/
theorem forty_seven {x : K} (hx : x ^ 2 = -47) : classNumber K = 5 := by
  have hD : discr K = -47 := by
    refine discr_unique h2 (z := x) ?_ ?_ (by rw [hx]; norm_num)
    · rw [Int.isFundamentalDiscr_iff_squarefree]
      refine .inl ⟨by norm_num, ?_⟩
      rw [← Int.squarefree_natAbs]
      exact (by norm_num : Nat.Prime 47).squarefree
    · rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]
  have m : (discr K).natAbs = 47 := by rw [hD]; rfl
  have mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) := chi_mul K ha hb
  have hy : ((1 + x) / 2) ^ 2 - (1 : ℤ) * ((1 + x) / 2) + (12 : ℤ) = 0 := by
    push_cast; linear_combination hx / 4
  have s (p : ℕ) (hp : p.Prime) (hpD : ¬ (p : ℤ) ∣ -47) :=
    split h2 hy (by rw [hD]; norm_num) hp (by rw [hD]; exact hpD)
  have c1 : chi K 1 = 1 := chi_one K
  have c2 : chi K 2 = 1 := by exact (s 2 (by norm_num) (by norm_num)).1 ⟨0, by norm_num⟩
  have c3 : chi K 3 = 1 := by exact (s 3 (by norm_num) (by norm_num)).1 ⟨0, by norm_num⟩
  have c4 : chi K 4 = 1 := by rw [mul 2 2 (by norm_num) (by norm_num), c2]; rfl
  have c5 : chi K 5 = -1 := by exact (s 5 (by norm_num) (by norm_num)).2 (by decide)
  have c6 : chi K 6 = 1 := by rw [mul 2 3 (by norm_num) (by norm_num), c2, c3]; rfl
  have c7 : chi K 7 = 1 := by exact (s 7 (by norm_num) (by norm_num)).1 ⟨2, by norm_num⟩
  have c8 : chi K 8 = 1 := by rw [mul 2 4 (by norm_num) (by norm_num), c2, c4]; rfl
  have c9 : chi K 9 = 1 := by rw [mul 3 3 (by norm_num) (by norm_num), c3]; rfl
  have c10 : chi K 10 = -1 := by rw [mul 2 5 (by norm_num) (by norm_num), c2, c5]; rfl
  have c11 : chi K 11 = -1 := by exact (s 11 (by norm_num) (by norm_num)).2 (by decide)
  have c12 : chi K 12 = 1 := by rw [mul 3 4 (by norm_num) (by norm_num), c3, c4]; rfl
  have c13 : chi K 13 = -1 := by exact (s 13 (by norm_num) (by norm_num)).2 (by decide)
  have c14 : chi K 14 = 1 := by rw [mul 2 7 (by norm_num) (by norm_num), c2, c7]; rfl
  have c15 : chi K 15 = -1 := by rw [mul 3 5 (by norm_num) (by norm_num), c3, c5]; rfl
  have c16 : chi K 16 = 1 := by rw [mul 4 4 (by norm_num) (by norm_num), c4]; rfl
  have c17 : chi K 17 = 1 := by exact (s 17 (by norm_num) (by norm_num)).1 ⟨8, by norm_num⟩
  have c18 : chi K 18 = 1 := by rw [mul 2 9 (by norm_num) (by norm_num), c2, c9]; rfl
  have c19 : chi K 19 = -1 := by exact (s 19 (by norm_num) (by norm_num)).2 (by decide)
  have c20 : chi K 20 = -1 := by rw [mul 4 5 (by norm_num) (by norm_num), c4, c5]; rfl
  have c21 : chi K 21 = 1 := by rw [mul 3 7 (by norm_num) (by norm_num), c3, c7]; rfl
  have c22 : chi K 22 = -1 := by rw [mul 2 11 (by norm_num) (by norm_num), c2, c11]; rfl
  have c23 : chi K 23 = -1 := by exact (s 23 (by norm_num) (by norm_num)).2 (by decide)
  have h := ((FiniteSums.finite_sums K h2 (by rw [hD]; norm_num)).2.2 (by rw [m]; norm_num)).2
  have set : (Icc 1 (47 - 1)).filter (fun a => 2 * a < 47) = Icc 1 23 := by decide
  have sum : ∑ a ∈ Icc 1 23, chi K a = 14 - 9 := by
    rw [show Icc 1 23 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
      22, 23} by decide]
    simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23]
  rw [m, set, c2, ← Int.cast_sum, sum] at h
  norm_num at h
  exact_mod_cast h

/-- Step 3. -/
theorem odd_class_number {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (h4 : p % 4 = 3) {x : K}
    (hx : x ^ 2 = -p) : Odd (classNumber K) := by
  have hD : discr K = -p := by
    refine discr_unique h2 (z := x) ?_ ?_ (by rw [hx]; push_cast; rfl)
    · rw [Int.isFundamentalDiscr_iff_squarefree]
      refine .inl ⟨by omega, ?_⟩
      rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
      exact hp.squarefree
    · rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]
  have m : (discr K).natAbs = p := by rw [hD]; simp
  have h := ((FiniteSums.finite_sums K h2 (by rw [hD]; omega)).2.2 (by rw [m]; omega)).2
  have set : (Icc 1 (p - 1)).filter (fun a => 2 * a < p) = Icc 1 ((p - 1) / 2) := by
    ext a; simp only [mem_filter, mem_Icc]; omega
  rw [m, set] at h
  -- every term is odd, and the number of terms is odd
  have odd : ∀ a ∈ Icc 1 ((p - 1) / 2), Odd (chi K a) := by
    intro a ha
    rw [mem_Icc] at ha
    have := unit_values h2 (n := a) (by omega) (by
      rw [m]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm)
    rcases this with h | h <;> rw [h] <;> decide
  have sum : Odd (∑ a ∈ Icc 1 ((p - 1) / 2), chi K a) := by
    rw [odd_sum odd, Nat.card_Icc, Nat.odd_iff]
    omega
  have c2 := unit_values h2 (n := 2) (by norm_num) (by
    rw [m, Nat.coprime_two_left, Nat.odd_iff]; omega)
  have key : (2 - chi K 2) * classNumber K = |∑ a ∈ Icc 1 ((p - 1) / 2), chi K a| := by
    have ne : (2 - chi K 2 : ℚ) ≠ 0 := by
      rcases c2 with h | h <;> rw [h] <;> norm_num
    have : (2 - chi K 2 : ℚ) * classNumber K = |∑ a ∈ Icc 1 ((p - 1) / 2), (chi K a : ℚ)| := by
      rw [h]; field_simp
    exact_mod_cast this
  have := (odd_abs.mpr sum)
  rw [← key, Int.odd_mul] at this
  exact_mod_cast this.2

end

/-- x.nt.dedekind-zeta.class-numbers.solution. Parts (a) and (b), for every quadratic field that
contains the square root in question. -/
theorem class_numbers :
    (∀ (K : Type*) [Field K] [NumberField K], finrank ℚ K = 2 → (∃ x : K, x ^ 2 = -5) →
      classNumber K = 2) ∧
    (∀ (K : Type*) [Field K] [NumberField K], finrank ℚ K = 2 → (∃ x : K, x ^ 2 = -47) →
      classNumber K = 5) ∧
    ∀ p : ℕ, p.Prime → 3 < p → p % 4 = 3 → ∀ (K : Type*) [Field K] [NumberField K],
      finrank ℚ K = 2 → (∃ x : K, x ^ 2 = -p) → Odd (classNumber K) :=
  ⟨fun _ _ _ h2 ⟨_, hx⟩ => five h2 hx, fun _ _ _ h2 ⟨_, hx⟩ => forty_seven h2 hx,
    fun _ hp h3 h4 _ _ _ h2 ⟨_, hx⟩ => odd_class_number h2 hp h3 h4 hx⟩

end Arche.Lessons.DedekindZeta.ClassNumbers
