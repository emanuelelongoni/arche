import Mathlib

/-!
Certificates for claims of the inquiry "Two questions are enough" (polynomial choices), batch PC1.
-/

namespace Arche.Lessons.Claims.PC1

open Polynomial

/-- The coefficients of a polynomial with coefficients below `B` are the digits of its value at `B`. -/
lemma coeff_eq_digit (B : ℕ) (h : ℕ[X]) (hb : ∀ k, h.coeff k < B) (k : ℕ) :
    h.coeff k = h.eval B / B ^ k % B := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hb 0)
  induction k generalizing h with
  | zero =>
    have e : h.eval B = B * h.divX.eval B + h.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add h]
      simp
    rw [pow_zero, Nat.div_one, e, Nat.mul_add_mod, Nat.mod_eq_of_lt (hb 0)]
  | succ k ih =>
    have e : h.eval B = B * h.divX.eval B + h.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add h]
      simp
    have e' : h.eval B / B = h.divX.eval B := by
      rw [e, Nat.mul_add_div hB, Nat.div_eq_of_lt (hb 0), add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, e', ← ih h.divX (fun j => by rw [coeff_divX]; exact hb _),
      coeff_divX]

/-- A polynomial with whole coefficients smaller than `b` in absolute value that vanishes at `b` is zero. -/
lemma zero_of_small (b : ℕ) (h : ℤ[X]) (hb : ∀ k, |h.coeff k| < b) (h0 : h.eval (b : ℤ) = 0) :
    h = 0 := by
  have hbpos : (b : ℤ) ≠ 0 := (lt_of_le_of_lt (abs_nonneg _) (hb 0)).ne'
  suffices H : ∀ n, ∀ h : ℤ[X], (∀ k, |h.coeff k| < b) → h.eval (b : ℤ) = 0 →
      ∀ k < n, h.coeff k = 0 by
    ext k
    simpa using H (k + 1) h hb h0 k (Nat.lt_succ_self k)
  intro n
  induction n with
  | zero => intro h _ _ k hk; omega
  | succ n ih =>
    intro h hb h0 k hk
    have e : h.eval (b : ℤ) = b * h.divX.eval (b : ℤ) + h.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add h]
      simp
    rw [h0] at e
    have c0 : h.coeff 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := (b : ℤ)) _ (hb 0)
      exact ⟨-h.divX.eval (b : ℤ), by linear_combination -e⟩
    have d0 : h.divX.eval (b : ℤ) = 0 := by
      rw [c0, add_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left hbpos
    cases k with
    | zero => exact c0
    | succ k =>
      have := ih h.divX (fun j => by rw [coeff_divX]; exact hb _) d0 k (by omega)
      rwa [coeff_divX] at this

lemma coeff_le_eval_one (f : ℕ[X]) (k : ℕ) : f.coeff k ≤ f.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hk : k ∈ f.support
  · exact Finset.single_le_sum (f := fun i => f.coeff i) (fun _ _ => Nat.zero_le _) hk
  · rw [notMem_support_iff.mp hk]; exact Nat.zero_le _

/-- two-questions. -/
theorem two_questions :
    (∀ (f g : ℕ[X]) (s : ℕ), f.eval 1 = s → g.eval 1 = s → f.eval (s + 1) = g.eval (s + 1) → f = g) ∧
    (∀ a : ℕ, ∃ f g : ℕ[X], f ≠ g ∧ f.eval a = g.eval a) := by
  constructor
  · intro f g s hf hg h
    ext k
    rw [coeff_eq_digit (s + 1) f (fun j => by have := coeff_le_eval_one f j; omega) k,
      coeff_eq_digit (s + 1) g (fun j => by have := coeff_le_eval_one g j; omega) k, h]
  · intro a
    rcases Nat.eq_zero_or_pos a with ha | ha
    · refine ⟨X, C 2 * X, ?_, by simp [ha]⟩
      intro h
      have := congrArg (fun p : ℕ[X] => p.coeff 1) h
      simp at this
    · refine ⟨C a, X, ?_, by simp⟩
      intro h
      have := congrArg (fun p : ℕ[X] => p.coeff 0) h
      simp at this
      omega

/-- transcendental-question. -/
theorem transcendental_question (f g : ℤ[X]) (h : aeval Real.pi f = aeval Real.pi g) : f = g := by
  have := (transcendental_iff.mp Real.transcendental_pi) (f - g) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

/-- negative. -/
theorem negative :
    (∀ A : Finset ℤ, ∃ f : ℤ[X], f ≠ 0 ∧ ∀ a ∈ A, f.eval a = 0) ∧
    (∀ f g : ℤ[X], (∀ k, -4 ≤ f.coeff k ∧ f.coeff k ≤ 4) → (∀ k, -4 ≤ g.coeff k ∧ g.coeff k ≤ 4) →
      f.eval 10 = g.eval 10 → f = g) := by
  constructor
  · intro A
    refine ⟨∏ a ∈ A, (X - C a), (monic_prod_X_sub_C _ _).ne_zero, fun a ha => ?_⟩
    rw [eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  · intro f g hf hg h
    refine sub_eq_zero.mp (zero_of_small 10 (f - g) (fun k => ?_) ?_)
    · have h1 := hf k
      have h2 := hg k
      rw [coeff_sub, abs_lt]
      push_cast
      omega
    · push_cast
      rw [eval_sub, h, sub_self]

/-- width. "At most `n` terms": the support of each polynomial has at most `n` elements, of
whatever degrees. -/
theorem width (n M B : ℕ) (f g : ℕ[X]) (hfn : f.support.card ≤ n) (_hgn : g.support.card ≤ n)
    (hfM : ∀ k, f.coeff k ≤ M) (hgM : ∀ k, g.coeff k ≤ M) (hB : n * M ^ 2 < B) (_hB2 : 2 ≤ B) :
    (∀ k, (f * g).coeff k < B) ∧ (∀ k, (f * g).coeff k = f.eval B * g.eval B / B ^ k % B) ∧
    (let h : ℕ[X] := C 9 + C 9 * X + C 9 * X ^ 2;
      h.support.card ≤ 3 ∧ (∀ k, h.coeff k ≤ 9) ∧
        ∃ k, (h * h).coeff k ≠ h.eval 100 * h.eval 100 / 100 ^ k % 100) := by
  have two : let h : ℕ[X] := C 9 + C 9 * X + C 9 * X ^ 2;
      h.support.card ≤ 3 ∧ (∀ k, h.coeff k ≤ 9) ∧
        ∃ k, (h * h).coeff k ≠ h.eval 100 * h.eval 100 / 100 ^ k % 100 := by
    intro h
    have hc : ∀ k, h.coeff k = if k ≤ 2 then 9 else 0 := by
      intro k
      simp only [h, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      rcases k with _ | _ | _ | k <;> simp
    refine ⟨?_, fun k => ?_, 1, ?_⟩
    · have : h.support ⊆ Finset.range 3 := by
        intro k hk
        rw [mem_support_iff, hc] at hk
        rw [Finset.mem_range]
        by_contra hk2
        exact hk (ite_eq_right (by omega))
      exact (Finset.card_le_card this).trans (by simp)
    · rw [hc]; split_ifs <;> omega
    · have e : h.eval 100 = 90909 := by simp [h]
      rw [e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => h.coeff i * h.coeff j)]
      simp [Finset.sum_range_succ, hc]
  have key : ∀ k, (f * g).coeff k < B := by
    intro k
    refine lt_of_le_of_lt ?_ hB
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
    have h1 : ∑ i ∈ Finset.range (k + 1), f.coeff i * g.coeff (k - i)
        = ∑ i ∈ (Finset.range (k + 1)).filter (· ∈ f.support), f.coeff i * g.coeff (k - i) := by
      rw [Finset.sum_filter_of_ne]
      intro i _ hi
      rw [mem_support_iff]
      intro hc
      exact hi (by rw [hc, zero_mul])
    rw [h1]
    have h2 : ((Finset.range (k + 1)).filter (· ∈ f.support)).card ≤ n :=
      (Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2).trans hfn
    refine le_trans (Finset.sum_le_card_nsmul _ _ (M ^ 2) fun i _ => ?_) ?_
    · rw [pow_two]; exact Nat.mul_le_mul (hfM _) (hgM _)
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h2
  refine ⟨key, fun k => ?_, two⟩
  rw [← eval_mul]
  exact coeff_eq_digit B (f * g) key k

/-- fibonacci-fraction. -/
theorem fibonacci_fraction :
    HasSum (fun n : ℕ => (Nat.fib n : ℝ) / 1000 ^ (n + 1)) (1 / 998999) := by
  set a : ℕ → ℝ := fun n => (Nat.fib n : ℝ) / 1000 ^ (n + 1) with ha
  have hfib : ∀ n, Nat.fib n ≤ 2 ^ n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n h1 h2 =>
      rw [Nat.fib_add_two, pow_succ, pow_succ]
      rw [pow_succ] at h2
      omega
  have hs : Summable a := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one (r := (2 : ℝ) / 1000) (by norm_num) (by norm_num))
    have h1 : (Nat.fib n : ℝ) ≤ 2 ^ n := by exact_mod_cast hfib n
    rw [ha, div_pow]
    exact div_le_div₀ (by positivity) h1 (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hs1 : Summable fun n => a (n + 1) := (summable_nat_add_iff 1).mpr hs
  have hrec : ∀ n, a (n + 2) = a (n + 1) / 1000 + a n / 1000000 := by
    intro n
    simp only [ha, Nat.fib_add_two]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring
  have e1 : ∑' n, a n = a 0 + ∑' n, a (n + 1) := hs.tsum_eq_zero_add
  have e2 : ∑' n, a (n + 1) = a 1 + ∑' n, a (n + 2) := hs1.tsum_eq_zero_add
  have e3 : ∑' n, a (n + 2) = (∑' n, a (n + 1)) / 1000 + (∑' n, a n) / 1000000 := by
    rw [tsum_congr hrec, (hs1.div_const _).tsum_add (hs.div_const _), tsum_div_const,
      tsum_div_const]
  have a0 : a 0 = 0 := by simp [ha]
  have a1 : a 1 = 1 / 1000000 := by norm_num [ha]
  have : ∑' n, a n = 1 / 998999 := by
    rw [a0, zero_add] at e1
    rw [← e1, a1] at e2
    rw [← e1] at e3
    linarith
  rw [← this]
  exact hs.hasSum

/-- whole-numbers-fraction. The digits at the places `2i+1` and `2i+2` after the point are read as
`⌊10^(2i+2)/9801⌋ mod 100`. -/
theorem whole_numbers_fraction :
    HasSum (fun n : ℕ => (n : ℝ) / 100 ^ (n + 1)) (1 / 9801) ∧
    (∀ i ≤ 101, ⌊(1 / 9801 : ℝ) * 10 ^ (2 * i + 2)⌋₊ % 100 =
      if i ≤ 97 then i else if i = 98 then 99 else if i = 99 then 0 else if i = 100 then 1 else 2) ∧
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 / 1000 ^ n) (1001000 / 997002999) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 100)
      (by norm_num)).div_const 100
    have hv : (1 / 100 : ℝ) / (1 - 1 / 100) ^ 2 / 100 = 1 / 9801 := by norm_num
    rw [hv] at h
    refine h.congr_fun fun n => ?_
    rw [div_pow, one_pow, pow_succ]
    ring
  · intro i hi
    have e : (1 / 9801 : ℝ) * 10 ^ (2 * i + 2) = ((10 ^ (2 * i + 2) : ℕ) : ℝ) / ((9801 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e, Nat.floor_div_eq_div]
    have key : ∀ i < 102, 10 ^ (2 * i + 2) / 9801 % 100 =
        if i ≤ 97 then i else if i = 98 then 99 else if i = 99 then 0 else if i = 100 then 1 else 2 := by
      decide +kernel
    exact key i (by omega)
  · have hr : ‖(1 / 1000 : ℝ)‖ < 1 := by norm_num
    have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr
    have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
    have h0 := hasSum_geometric_of_norm_lt_one hr
    have h := ((h2.mul_left 2).sub (h1.mul_left 3)).add h0
    have hv : 2 * (1 / (1 - 1 / 1000 : ℝ) ^ (2 + 1)) - 3 * (1 / (1 - 1 / 1000) ^ (1 + 1))
        + (1 - 1 / 1000)⁻¹ = 1001000 / 997002999 := by norm_num
    rw [hv] at h
    refine h.congr_fun fun n => ?_
    have c2 : (((n + 2).choose 2 : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [c2, Nat.choose_one_right, div_pow, one_pow]
    push_cast
    ring

/-- blind-places. -/
theorem blind_places (p n : ℕ) [Fact p.Prime] :
    (∀ f g : (ZMod p)[X], f ≠ g → f.degree < n → g.degree < n →
      (Finset.univ.filter fun a => f.eval a = g.eval a).card ≤ n - 1) ∧
    (27 ≤ p → p < 27 ^ n → ∀ a : ZMod p, ∃ l l' : Fin n → Fin 27, l ≠ l' ∧
      (∑ i, C (((l i : ℕ)) : ZMod p) * X ^ (i : ℕ)).eval a
        = (∑ i, C (((l' i : ℕ)) : ZMod p) * X ^ (i : ℕ)).eval a) := by
  constructor
  · intro f g hfg hf hg
    have h0 : f - g ≠ 0 := sub_ne_zero.mpr hfg
    have hd : (f - g).natDegree < n :=
      (natDegree_lt_iff_degree_lt h0).mpr (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hf hg))
    have hsub : (Finset.univ.filter fun a => f.eval a = g.eval a) ⊆ (f - g).roots.toFinset := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_sub, ha.2, sub_self]
    have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    omega
  · intro _ hlt a
    exact Fintype.exists_ne_map_eq_of_card_lt
      (fun l : Fin n → Fin 27 => (∑ i, C (((l i : ℕ)) : ZMod p) * X ^ (i : ℕ)).eval a)
      (by simpa [ZMod.card] using hlt)

/-- rare-zeros. -/
theorem rare_zeros {F : Type*} [Field F] [DecidableEq F] (n : ℕ) (_hn : 1 ≤ n)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (S : Finset F) (hS : 1 ≤ S.card) :
    ((Fintype.piFinset fun _ : Fin n => S).filter fun x => MvPolynomial.eval x f = 0).card
      ≤ f.totalDegree * S.card ^ (n - 1) := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hf S
  have hq : (0 : ℚ≥0) < S.card := by exact_mod_cast hS
  rw [div_le_div_iff₀ (pow_pos hq _) hq] at h
  have e : (S.card : ℚ≥0) ^ n = (S.card : ℚ≥0) ^ (n - 1) * S.card := by
    rw [← pow_succ]; congr 1; omega
  rw [e, ← mul_assoc] at h
  have := le_of_mul_le_mul_right h hq
  exact_mod_cast this

end Arche.Lessons.Claims.PC1
