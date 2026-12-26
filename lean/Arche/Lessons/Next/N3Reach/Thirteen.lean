import Arche.Lessons.Constructions.Seventeen
import Arche.Lessons.Next.N3Reach.ByPrimes

/-! The method of Gauss for the polygon with 13 sides: one square root and then a cubic. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.Thirteen

open Module IntermediateField Real
open Arche.Lessons.Constructions SharedC ByPrimes

/-- Step 1. The list of the numbers up to 20. -/
lemma list {n : ℕ} (h3 : 3 ≤ n) (h20 : n ≤ 20) :
    Drawable n ↔ n ∈ ({3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20} : Finset ℕ) := by
  rw [gauss_wantzel.1 n h3]
  constructor
  · rintro ⟨a, S, hS, e⟩
    -- An odd prime that divides `n` is in `S`.
    have inS {q : ℕ} (hq : q.Prime) (odd : q ≠ 2) (d : q ∣ n) : q ∈ S := by
      obtain h | h := hq.dvd_mul.mp (e ▸ d)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)) odd
      · obtain ⟨p, hp, dp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
        exact (Nat.prime_dvd_prime_iff_eq hq (hS p hp).1).mp dp ▸ hp
    -- So it is one of 3, 5 and 17.
    have form {q : ℕ} (hq : q.Prime) (odd : q ≠ 2) (le : q ≤ 20) (d : q ∣ n) :
        q = 3 ∨ q = 5 ∨ q = 17 := by
      obtain ⟨k, hk⟩ := (hS q (inS hq odd d)).2
      have k3 : k < 3 := by
        by_contra! h
        have : 2^(2^3) ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) h)
        norm_num at this
        omega
      interval_cases k <;> norm_num at hk <;> omega
    -- The factor 9 is excluded, because the primes are different.
    have nine : ¬ 9 ∣ n := by
      intro d
      have m := inS Nat.prime_three (by decide) ((by decide : 3 ∣ 9).trans d)
      rw [e, ← Finset.mul_prod_erase S _ m, mul_left_comm, show 9 = 3 * 3 from rfl] at d
      have d' := Nat.dvd_of_mul_dvd_mul_left (by decide) d
      obtain h | h := Nat.prime_three.dvd_mul.mp d'
      · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
      · obtain ⟨p, hp, dp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
        obtain ⟨ne, hp⟩ := Finset.mem_erase.mp hp
        exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp dp).symm
    have seven : ¬ 7 ∣ n := fun d => by
      have := form (by norm_num) (by decide) (by decide) d; omega
    have eleven : ¬ 11 ∣ n := fun d => by
      have := form (by norm_num) (by decide) (by decide) d; omega
    have thirteen : ¬ 13 ∣ n := fun d => by
      have := form (by norm_num) (by decide) (by decide) d; omega
    have nineteen : ¬ 19 ∣ n := fun d => by
      have := form (by norm_num) (by decide) (by decide) d; omega
    clear inS form hS e
    interval_cases n <;> first | decide | omega
  · intro h
    have f3 : Nat.Prime 3 ∧ ∃ k : ℕ, 3 = 2^(2^k) + 1 := ⟨by norm_num, 0, by norm_num⟩
    have f5 : Nat.Prime 5 ∧ ∃ k : ℕ, 5 = 2^(2^k) + 1 := ⟨by norm_num, 1, by norm_num⟩
    have f17 : Nat.Prime 17 ∧ ∃ k : ℕ, 17 = 2^(2^k) + 1 := ⟨by norm_num, 2, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := h
    · exact ⟨0, {3}, by simpa using f3, by simp⟩
    · exact ⟨2, ∅, by simp, by simp⟩
    · exact ⟨0, {5}, by simpa using f5, by simp⟩
    · exact ⟨1, {3}, by simpa using f3, by simp⟩
    · exact ⟨3, ∅, by simp, by simp⟩
    · exact ⟨1, {5}, by simpa using f5, by simp⟩
    · exact ⟨2, {3}, by simpa using f3, by simp⟩
    · refine ⟨0, {3, 5}, fun p hp => ?_, by simp⟩
      obtain rfl | rfl := (by simpa using hp : p = 3 ∨ p = 5)
      exacts [f3, f5]
    · exact ⟨4, ∅, by simp, by simp⟩
    · exact ⟨0, {17}, by simpa using f17, by simp⟩
    · exact ⟨2, {5}, by simpa using f5, by simp⟩

/-! ### Step 2 -/

/-- `2 cos (2πk/13)`. -/
abbrev c (k : ℤ) : ℝ := CosineSums.c 13 k

lemma idx (j k m : ℤ) (h : j = k + m * 13 ∨ j = -k + m * 13) : c j = c k :=
  CosineSums.c_eq 13 j k m (by exact_mod_cast h)

lemma mul (j k : ℤ) : c j * c k = c (j + k) + c (j - k) := CosineSums.c_mul 13 j k

/-- The real parts of the 13 roots of unity: `x + y = -1`. -/
lemma sum : (c 1 + c 3 + c 4) + (c 2 + c 5 + c 6) = -1 := by
  have h := CosineSums.c_sum 13 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have z : CosineSums.c 13 ((0 : ℕ) : ℤ) = 2 := by simp [CosineSums.c]
  have h7 := idx 7 6 1 (by norm_num)
  have h8 := idx 8 5 1 (by norm_num)
  have h9 := idx 9 4 1 (by norm_num)
  have h10 := idx 10 3 1 (by norm_num)
  have h11 := idx 11 2 1 (by norm_num)
  have h12 := idx 12 1 1 (by norm_num)
  rw [z] at h
  push_cast at h
  linarith

/-- The product `c₁ y`, with all indices multiplied by `k`. -/
lemma product (k : ℤ) : c k * (c (2*k) + c (5*k) + c (6*k)) =
    c k + c (3*k) + c (4*k) + c (5*k) + 2 * c (6*k) := by
  rw [mul_add, mul_add, mul, mul, mul,
    idx (k + 2*k) (3*k) 0 (by left; ring), idx (k - 2*k) k 0 (by right; ring),
    idx (k + 5*k) (6*k) 0 (by left; ring), idx (k - 5*k) (4*k) 0 (by right; ring),
    idx (k + 6*k) (6*k) k (by right; ring), idx (k - 6*k) (5*k) 0 (by right; ring)]
  ring

/-- `c₁ y`, then all indices times 3, then once more. -/
lemma products :
    c 1 * (c 2 + c 5 + c 6) = c 1 + c 3 + c 4 + c 5 + 2 * c 6 ∧
    c 3 * (c 2 + c 5 + c 6) = c 3 + c 4 + c 1 + c 2 + 2 * c 5 ∧
    c 4 * (c 2 + c 5 + c 6) = c 4 + c 1 + c 3 + c 6 + 2 * c 2 := by
  have h1 := product 1
  have h3 := product 3
  have h9 := product 9
  norm_num only at h1 h3 h9
  rw [idx 15 2 1 (by norm_num), idx 18 5 1 (by norm_num), idx 9 4 1 (by norm_num),
    idx 12 1 1 (by norm_num)] at h3
  rw [idx 9 4 1 (by norm_num), idx 18 5 1 (by norm_num), idx 45 6 3 (by norm_num),
    idx 54 2 4 (by norm_num), idx 27 1 2 (by norm_num), idx 36 3 3 (by norm_num)] at h9
  exact ⟨h1, by linear_combination h3, by linear_combination h9⟩

/-- `xy = 3x + 3y = -3`. -/
lemma product_eq : (c 1 + c 3 + c 4) * (c 2 + c 5 + c 6) = -3 := by
  obtain ⟨h1, h3, h4⟩ := products
  linear_combination h1 + h3 + h4 + 3 * sum

/-- `c₁ > √3`, `c₃ > 0`, `c₄ > -1`. -/
lemma sizes : √3 < c 1 ∧ 0 < c 3 ∧ -1 < c 4 := by
  have pos := pi_pos
  refine ⟨?_, ?_, ?_⟩
  · have := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π * (1 : ℤ) / (13 : ℕ)) (y := π / 6)
      (by positivity) (by linarith) (by push_cast; linarith)
    rw [cos_pi_div_six] at this
    unfold c CosineSums.c; linarith
  · have := cos_pos_of_mem_Ioo (x := 2 * π * (3 : ℤ) / (13 : ℕ))
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold c CosineSums.c; linarith
  · have := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π * (4 : ℤ) / (13 : ℕ)) (y := 2 * π / 3)
      (by positivity) (by linarith) (by push_cast; linarith)
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
    unfold c CosineSums.c; linarith

/-- Step 2. The equation, and its positive root. -/
lemma step_two : (c 1 + c 3 + c 4)^2 + (c 1 + c 3 + c 4) - 3 = 0 ∧
    c 1 + c 3 + c 4 = (-1 + √13) / 2 := by
  have q : (c 1 + c 3 + c 4)^2 + (c 1 + c 3 + c 4) - 3 = 0 := by
    linear_combination (c 1 + c 3 + c 4) * sum - product_eq
  refine ⟨q, ?_⟩
  obtain ⟨h1, h3, h4⟩ := sizes
  have r : 1 < √3 := by rw [lt_sqrt] <;> norm_num
  have : √13 = 2 * (c 1 + c 3 + c 4) + 1 := by
    rw [sqrt_eq_iff_mul_self_eq (by norm_num) (by linarith)]
    linear_combination -4 * q
  rw [this]; ring

/-! ### Step 3 -/

/-- `2 cos kφ` is a polynomial in `2 cos φ` with integer coefficients. -/
lemma multiple (n : ℕ) (k : ℕ) : CosineSums.c n k ∈ Algebra.adjoin ℤ {CosineSums.c n 1} := by
  have m := Algebra.self_mem_adjoin_singleton ℤ (CosineSums.c n 1)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [show CosineSums.c n ((0 : ℕ) : ℤ) = 2 by simp [CosineSums.c]]
      exact ofNat_mem _ 2
    · exact m
    · have h := CosineSums.c_mul n (k + 1) 1
      rw [show (k : ℤ) + 1 - 1 = k by ring] at h
      have e : CosineSums.c n ((k + 1 + 1 : ℕ) : ℤ) =
          CosineSums.c n ((k + 1 : ℕ) : ℤ) * CosineSums.c n 1 - CosineSums.c n k := by
        rw [show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 1 + 1 by push_cast; ring,
          show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
        linarith
      rw [e]
      exact sub_mem (mul_mem (ih (k + 1) (by omega)) m) (ih k (by omega))

lemma multiple_mem (n : ℕ) (k : ℕ) : CosineSums.c n k ∈ ℚ⟮CosineSums.c n 1⟯ := by
  have le : Algebra.adjoin ℤ {CosineSums.c n 1} ≤ ℚ⟮CosineSums.c n 1⟯.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self ℚ _))
  exact le (multiple n k)

/-- `c₁` has the degree `(p-1)/2`, by the second step of the proof by primes. -/
lemma prime_degree {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    finrank ℚ ℚ⟮CosineSums.c p 1⟯ * 2 = p - 1 := by
  have h := (ByPrimes.step_two hp 0 (by simpa using h2)).2.2
  rw [show p^(0+1) = p by simp, pow_zero, one_mul] at h
  rwa [show CosineSums.c p 1 = 2 * cos (2 * π / p) by simp [CosineSums.c]]

/-- The degree formula for `K ⊆ K(w)`, when `K(w)` is a given field `E`. -/
lemma tower {K E : IntermediateField ℚ ℝ} {w : ℝ} (le : K ≤ E) (hw : E = ℚ⟮w⟯) :
    finrank ℚ K * finrank K K⟮w⟯ = finrank ℚ E := by
  have same : K⟮w⟯.restrictScalars ℚ = E := by
    rw [restrictScalars_adjoin_eq_sup, ← hw]
    exact sup_eq_right.mpr le
  rw [← same]
  exact finrank_mul_finrank ℚ K K⟮w⟯

/-- A root of `X² - aX + b` with `a` and `b` in `K` has degree at most 2 over `K`. -/
lemma at_most_two {K : IntermediateField ℚ ℝ} {w a b : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (h : w^2 - a * w + b = 0) : finrank K K⟮w⟯ ≤ 2 := by
  open Polynomial in
  let q : K[X] := X^2 - C ⟨a, ha⟩ * X + C ⟨b, hb⟩
  have qd : q.natDegree = 2 := by unfold q; compute_degree!
  have qm : q.Monic := by unfold q; monicity!
  have root : Polynomial.aeval w q = 0 := by
    simp only [q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h
  rw [adjoin.finrank ⟨q, qm, root⟩, ← qd]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ root) qm.ne_zero

lemma sqrt_mem_iff (d : ℝ) (K : IntermediateField ℚ ℝ) : (-1 + d) / 2 ∈ K ↔ d ∈ K := by
  have two : (2 : ℝ) ∈ K := by norm_num
  constructor <;> intro h
  · have := K.add_mem (K.mul_mem h two) K.one_mem
    rwa [show (-1 + d) / 2 * 2 + 1 = d by ring] at this
  · exact K.div_mem (K.add_mem (K.neg_mem K.one_mem) h) two

/-- Step 3. The degrees 6, 2 and 3. -/
lemma step_three : finrank ℚ ℚ⟮c 1⟯ = 6 ∧ finrank ℚ ℚ⟮√13⟯ = 2 ∧ √13 ∈ ℚ⟮c 1⟯ ∧
    finrank ℚ⟮√13⟯ ℚ⟮√13⟯⟮c 1⟯ = 3 := by
  have six : finrank ℚ ℚ⟮c 1⟯ = 6 := by
    have := prime_degree (p := 13) (by norm_num) (by decide)
    change finrank ℚ ℚ⟮CosineSums.c 13 1⟯ = 6
    omega
  have mem : √13 ∈ ℚ⟮c 1⟯ := by
    rw [← sqrt_mem_iff, ← step_two.2]
    exact add_mem (add_mem (mem_adjoin_simple_self ℚ _) (multiple_mem 13 3)) (multiple_mem 13 4)
  have two : finrank ℚ ℚ⟮√13⟯ = 2 := by
    have fresh : √13 ∉ (⊥ : IntermediateField ℚ ℝ) := by
      rintro ⟨q, hq⟩
      exact (Nat.Prime.irrational_sqrt (p := 13) (by norm_num)) ⟨q, by simpa using hq⟩
    have sq : √13 ^ 2 = 13 := sq_sqrt (by norm_num)
    have h := Arche.Straightedge.quadratic (F := ⊥) (x := √13)
      (by rw [sq]; exact ofNat_mem _ 13) fresh
    have t := tower (K := ⊥) (E := ℚ⟮√13⟯) bot_le rfl
    rw [h, IntermediateField.finrank_bot] at t
    omega
  refine ⟨six, two, mem, ?_⟩
  have t := tower (adjoin_simple_le_iff.mpr mem) rfl
  rw [two, six] at t
  omega

/-- For 17 the degree 8 falls to 4, 2 and 1. The three numbers are `√17`, `a = c₁ + c₄` and `c₁`. -/
lemma seventeen_falls : finrank ℚ ℚ⟮Seventeen.c 1⟯ = 8 ∧
    √17 ∈ ℚ⟮Seventeen.c 1⟯ ∧ Seventeen.a ∈ ℚ⟮Seventeen.c 1⟯ ∧
    finrank ℚ⟮√17⟯ ℚ⟮√17⟯⟮Seventeen.c 1⟯ = 4 ∧
    finrank ℚ⟮√17, Seventeen.a⟯ ℚ⟮√17, Seventeen.a⟯⟮Seventeen.c 1⟯ = 2 ∧
    finrank ℚ⟮√17, Seventeen.a, Seventeen.c 1⟯
      ℚ⟮√17, Seventeen.a, Seventeen.c 1⟯⟮Seventeen.c 1⟯ = 1 := by
  open Seventeen in
  obtain ⟨sa, sb, p, pa, pb⟩ := Seventeen.step_three
  obtain ⟨tA, -⟩ := Seventeen.step_two
  have eight : finrank ℚ ℚ⟮Seventeen.c 1⟯ = 8 := by
    have := prime_degree (p := 17) (by norm_num) (by decide)
    change finrank ℚ ℚ⟮CosineSums.c 17 1⟯ = 8
    omega
  have m1 := mem_adjoin_simple_self ℚ (Seventeen.c 1)
  have m4 : Seventeen.c 4 ∈ ℚ⟮Seventeen.c 1⟯ := multiple_mem 17 4
  have mA : Seventeen.A ∈ ℚ⟮Seventeen.c 1⟯ := by
    rw [← tA]
    exact add_mem (add_mem (add_mem m1 (multiple_mem 17 2)) m4) (multiple_mem 17 8)
  have m17 : √17 ∈ ℚ⟮Seventeen.c 1⟯ := (sqrt_mem_iff _ _).mp mA
  have ma : Seventeen.a ∈ ℚ⟮Seventeen.c 1⟯ := by rw [← sa]; exact add_mem m1 m4
  -- The square of `a`, to express `b` by `A` and `a`.
  have sq : Seventeen.a^2 = 4 + Seventeen.A - Seventeen.a + 2 * Seventeen.b := by
    have h1 := Seventeen.mul 1 1
    have h4 := Seventeen.mul 4 4
    norm_num only at h1 h4
    rw [show Seventeen.c 0 = 2 by simp [CosineSums.c]] at h1 h4
    rw [← tA, ← sa, ← p]
    linear_combination h1 + h4
  let K₁ := ℚ⟮√17⟯
  let K₂ := ℚ⟮√17, Seventeen.a⟯
  have s1 : √17 ∈ K₁ := mem_adjoin_simple_self ℚ _
  have s2 : √17 ∈ K₂ := subset_adjoin ℚ _ (by simp)
  have a2 : Seventeen.a ∈ K₂ := subset_adjoin ℚ _ (by simp)
  have A1 : Seventeen.A ∈ K₁ := (sqrt_mem_iff _ _).mpr s1
  have A2 : Seventeen.A ∈ K₂ := (sqrt_mem_iff _ _).mpr s2
  have b2 : Seventeen.b ∈ K₂ := by
    have two : (2 : ℝ) ∈ K₂ := by norm_num
    have four : (4 : ℝ) ∈ K₂ := by norm_num
    rw [show Seventeen.b = (Seventeen.a^2 + Seventeen.a - 4 - Seventeen.A) / 2 by linarith]
    exact div_mem (sub_mem (sub_mem (add_mem (pow_mem a2 2) a2) four) A2) two
  have k1 : K₁ ≤ ℚ⟮Seventeen.c 1⟯ := adjoin_simple_le_iff.mpr m17
  have k2 : K₂ ≤ ℚ⟮Seventeen.c 1⟯ := adjoin_le_iff.mpr (by rintro _ (rfl | rfl) <;> assumption)
  -- Each of the three steps has a degree of at most 2.
  have d1 : finrank ℚ K₁ ≤ 2 := by
    have t := tower (K := ⊥) (E := K₁) bot_le rfl
    have h := at_most_two (K := ⊥) (w := √17) (a := 0) (b := -17) (zero_mem _)
      (neg_mem (ofNat_mem _ 17)) (by rw [sq_sqrt (by norm_num)]; norm_num)
    rw [IntermediateField.finrank_bot, one_mul] at t
    omega
  have d2 : finrank K₁ K₁⟮Seventeen.a⟯ ≤ 2 :=
    at_most_two (a := Seventeen.A) (b := -1) A1 (neg_mem (one_mem _)) (by
      rw [← sa, ← tA]; linear_combination -pa)
  have d3 : finrank K₂ K₂⟮Seventeen.c 1⟯ ≤ 2 :=
    at_most_two (a := Seventeen.a) (b := Seventeen.b) a2 b2 (by
      rw [← sa, ← p]; ring)
  have t1 := tower k1 rfl
  have t2 := tower k2 rfl
  have t12 : finrank ℚ K₁ * finrank K₁ K₁⟮Seventeen.a⟯ = finrank ℚ K₂ := by
    have same : K₁⟮Seventeen.a⟯.restrictScalars ℚ = K₂ := adjoin_simple_adjoin_simple ℚ _ _
    rw [← same]
    exact finrank_mul_finrank ℚ K₁ K₁⟮Seventeen.a⟯
  rw [eight] at t1 t2
  have e2 : finrank ℚ K₂ ≤ 4 := by rw [← t12]; nlinarith
  have f2 : finrank K₂ K₂⟮Seventeen.c 1⟯ = 2 := by nlinarith
  have f1 : finrank K₁ K₁⟮Seventeen.c 1⟯ = 4 := by
    rw [f2] at t2
    have : finrank ℚ K₁ = 2 := by nlinarith
    rw [this] at t1
    omega
  refine ⟨eight, m17, ma, f1, f2, ?_⟩
  exact finrank_adjoin_simple_eq_one_iff.mpr
    (mem_bot.mpr ⟨⟨_, subset_adjoin ℚ _ (.inr (.inr rfl))⟩, rfl⟩)

/-- A step of degree 3 is no square root: `c₁` lies in no field `ℚ(√13)(s)` with `s² ∈ ℚ(√13)`. -/
lemma no_square_root (s : ℝ) (hs : s^2 ∈ ℚ⟮√13⟯) : c 1 ∉ ℚ⟮√13⟯⟮s⟯ := by
  intro h
  have le : finrank ℚ⟮√13⟯ ℚ⟮√13⟯⟮s⟯ ≤ 2 :=
    at_most_two (a := 0) (b := -s^2) (zero_mem _) (neg_mem hs) (by ring)
  have int : IsIntegral ℚ⟮√13⟯ s := by
    refine .of_pow (n := 2) (by decide) ?_
    exact isIntegral_algebraMap (R := ℚ⟮√13⟯) (x := ⟨s^2, hs⟩)
  have := adjoin.finiteDimensional int
  have := finrank_le_of_le_right (adjoin_simple_le_iff.mpr h)
  have := step_three.2.2.2
  omega

/-- x.fld.reach.thirteen.solution. (a) the list, (b) the quadratic equation and its solution, (c) the
degree 3 over `ℚ(√13)`, which is no square root, and the comparison with 17. -/
theorem thirteen :
    (∀ n : ℕ, 3 ≤ n → n ≤ 20 →
      (Drawable n ↔ n ∈ ({3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20} : Finset ℕ))) ∧
    ((c 1 + c 3 + c 4)^2 + (c 1 + c 3 + c 4) - 3 = 0 ∧ c 1 + c 3 + c 4 = (-1 + √13) / 2) ∧
    ((finrank ℚ ℚ⟮c 1⟯ = 6 ∧ finrank ℚ ℚ⟮√13⟯ = 2 ∧ √13 ∈ ℚ⟮c 1⟯ ∧
        finrank ℚ⟮√13⟯ ℚ⟮√13⟯⟮c 1⟯ = 3) ∧
      (∀ s : ℝ, s^2 ∈ ℚ⟮√13⟯ → c 1 ∉ ℚ⟮√13⟯⟮s⟯) ∧
      finrank ℚ ℚ⟮Seventeen.c 1⟯ = 8 ∧
      √17 ∈ ℚ⟮Seventeen.c 1⟯ ∧ Seventeen.a ∈ ℚ⟮Seventeen.c 1⟯ ∧
      finrank ℚ⟮√17⟯ ℚ⟮√17⟯⟮Seventeen.c 1⟯ = 4 ∧
      finrank ℚ⟮√17, Seventeen.a⟯ ℚ⟮√17, Seventeen.a⟯⟮Seventeen.c 1⟯ = 2 ∧
      finrank ℚ⟮√17, Seventeen.a, Seventeen.c 1⟯
        ℚ⟮√17, Seventeen.a, Seventeen.c 1⟯⟮Seventeen.c 1⟯ = 1) :=
  ⟨fun _ h3 h20 => list h3 h20, step_two, step_three, no_square_root, seventeen_falls⟩

end Arche.Lessons.Next.N3Reach.Thirteen
