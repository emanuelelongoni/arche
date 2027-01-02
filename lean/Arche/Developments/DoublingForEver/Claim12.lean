import Arche.Developments.DoublingForEver.Basic
import Arche.Developments.DoublingForEver.Claim6
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim12

open Filter Finset Topology
open scoped Nat
open Claim6 (partialSum average)

/-!
Certificate for the claim `m12` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"To the other side": the averages with the weights `e^(-t) t^n / n!` are not the next ring around the
averages and the powers.

The examples are series of real numbers. `partialSum a n` is `a_0 + ... + a_n`, `average a n` is
`(s_0 + ... + s_n)/(n + 1)`, and `shift a` is the series without its first term.
-/

/-- The weight `e^(-t) t^n / n!` of the place `n`. -/
noncomputable def weight (t : ℝ) (n : ℕ) : ℝ := Real.exp (-t) * (t ^ n / n !)

/-- The average of the numbers `s n` with these weights. -/
noncomputable def hump (s : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n, weight t n * s n

/-! ### A number for the series, but none without the first term -/

/-- An entire function whose values on the real line are `sin (e^t)`. -/
noncomputable def F (z : ℂ) : ℂ := Complex.sin (Complex.exp z)

/-- The numbers with `∑ s n * t^n / n! = sin (e^t)`: the derivatives of this function at `0`. -/
noncomputable def sinSums (n : ℕ) : ℝ := (iteratedDeriv n F 0).re

theorem F_differentiable : Differentiable ℂ F := Complex.differentiable_sin.comp Complex.differentiable_exp

theorem F_deriv : deriv F = fun z => Complex.cos (Complex.exp z) * Complex.exp z := by
  funext z
  exact ((Complex.hasDerivAt_sin _).comp z (Complex.hasDerivAt_exp z)).deriv

/-- The Taylor series of an entire function on the real line, real parts only. -/
theorem taylor {G : ℂ → ℂ} (hG : Differentiable ℂ G) (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n ! * (iteratedDeriv n G 0).re) (G t).re := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hG 0 (t : ℂ))
  convert h using 1
  funext n
  have e : ((n ! : ℂ)⁻¹ • ((t : ℂ) - 0) ^ n • iteratedDeriv n G 0) =
      ((t ^ n / n ! : ℝ) : ℂ) * iteratedDeriv n G 0 := by
    simp only [smul_eq_mul, sub_zero]; push_cast; ring
  rw [e, Complex.re_ofReal_mul]

theorem sin_sum (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n ! * sinSums n) (Real.sin (Real.exp t)) := by
  convert taylor F_differentiable t using 1
  · rfl
  · change _ = (Complex.sin (Complex.exp t)).re
    rw [← Complex.ofReal_exp, ← Complex.ofReal_sin, Complex.ofReal_re]

theorem cos_sum (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n ! * sinSums (n + 1)) (Real.cos (Real.exp t) * Real.exp t) := by
  have d : Differentiable ℂ (deriv F) := by
    rw [F_deriv]
    exact (Complex.differentiable_cos.comp Complex.differentiable_exp).mul Complex.differentiable_exp
  convert taylor d t using 1
  · funext n
    rw [sinSums, iteratedDeriv_succ']
  · rw [F_deriv]
    change _ = (Complex.cos (Complex.exp t) * Complex.exp t).re
    rw [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The series with the partial sums `s n`. -/
def terms (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => s 0
  | n + 1 => s (n + 1) - s n

theorem partialSum_terms (s : ℕ → ℝ) (n : ℕ) : partialSum (terms s) n = s n := by
  induction n with
  | zero => simp [partialSum, terms]
  | succ n ih => rw [partialSum, sum_range_succ, ← partialSum, ih, terms]; ring

/-- Without the first term the partial sums are `s (n + 1) - s 0`. -/
theorem partialSum_shift_terms (s : ℕ → ℝ) (n : ℕ) :
    partialSum (shift (terms s)) n = s (n + 1) - s 0 := by
  induction n with
  | zero => simp [partialSum, shift, terms]
  | succ n ih => rw [partialSum, sum_range_succ, ← partialSum, ih, shift, terms]; ring

/-- The weights add up to `1`. -/
theorem weight_sum (t : ℝ) : HasSum (weight t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

/-- `cos u` has no limit for `u → ∞`, and so `cos (e^t)` has none for `t → ∞`. -/
theorem cos_exp_no_limit (l : ℝ) : ¬ Tendsto (fun t => Real.cos (Real.exp t)) atTop (𝓝 l) := by
  intro h
  have pi := Real.pi_pos
  have grow : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have at_ : ∀ c, 0 < c → Tendsto (fun k : ℕ => Real.cos (k * (2 * Real.pi) + c)) atTop (𝓝 l) :=
    fun c hc => by
      refine (h.comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ c grow))).congr fun k => ?_
      have : 0 < (k : ℝ) * (2 * Real.pi) + c := by positivity
      simp only [Function.comp_apply, Real.exp_log this]
  have one := at_ (2 * Real.pi) (by positivity)
  have minus := at_ Real.pi pi
  simp only [add_comm _ (2 * Real.pi), add_comm _ Real.pi, Real.cos_add_nat_mul_two_pi,
    Real.cos_two_pi, Real.cos_pi] at one minus
  have a := tendsto_nhds_unique one tendsto_const_nhds
  have b := tendsto_nhds_unique minus tendsto_const_nhds
  linarith

/-! ### Rare blocks -/

/-- The place `n` lies in a block `N ≤ n ≤ N + √N` with `N = 4 ^ j`, so `√N = 2 ^ j`. -/
def InBlock (n : ℕ) : Prop := ∃ j : ℕ, 4 ^ j ≤ n ∧ n ≤ 4 ^ j + 2 ^ j

open Classical in
/-- `1` in the blocks, `0` otherwise. -/
noncomputable def rare (n : ℕ) : ℝ := if InBlock n then 1 else 0

theorem rare_nonneg (n : ℕ) : 0 ≤ rare n := by unfold rare; split_ifs <;> norm_num

theorem rare_le_one (n : ℕ) : rare n ≤ 1 := by unfold rare; split_ifs <;> norm_num

theorem rare_block (j i : ℕ) (hi : i ≤ 2 ^ j) : rare (4 ^ j + i) = 1 := by
  rw [rare, ite_eq_left]
  exact ⟨j, by omega, by omega⟩

/-- Between `4 ^ J` and `4 ^ (J + 1)` only the block that begins at `4 ^ J` counts. -/
theorem block_unique {J n : ℕ} (h1 : 4 ^ J ≤ n) (h2 : n < 4 ^ (J + 1)) (h : InBlock n) :
    n ≤ 4 ^ J + 2 ^ J := by
  obtain ⟨j, a, b⟩ := h
  rcases lt_trichotomy j J with hj | rfl | hj
  · have p : 4 ^ (j + 1) ≤ 4 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have q : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have r : 0 < 4 ^ j := by positivity
    rw [pow_succ] at p
    omega
  · exact b
  · have p : 4 ^ (J + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega

/-- The part of a sum between `4 ^ J` and `m ≤ 4 ^ (J + 1)` has at most `2 ^ J + 1` ones. -/
theorem block_count {J m : ℕ} (h1 : 4 ^ J ≤ m) (h2 : m ≤ 4 ^ (J + 1)) :
    ∑ i ∈ range m, rare i ≤ ∑ i ∈ range (4 ^ J), rare i + (2 ^ J + 1) := by
  classical
  rw [← sum_range_add_sum_Ico _ h1]
  gcongr
  calc ∑ i ∈ Ico (4 ^ J) m, rare i = (((Ico (4 ^ J) m).filter InBlock).card : ℝ) := by
        rw [card_filter]; push_cast; exact sum_congr rfl fun i _ => by unfold rare; congr
    _ ≤ ((Icc (4 ^ J) (4 ^ J + 2 ^ J)).card : ℝ) := by
        refine Nat.cast_le.2 (card_le_card fun i hi => ?_)
        rw [mem_filter, mem_Ico] at hi
        exact mem_Icc.2 ⟨hi.1.1, block_unique hi.1.1 (hi.1.2.trans_le h2) hi.2⟩
    _ = 2 ^ J + 1 := by
        rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left]; push_cast; rfl

theorem count_pow (J : ℕ) : ∑ i ∈ range (4 ^ J), rare i ≤ 2 * 2 ^ J := by
  induction J with
  | zero => simpa using (rare_le_one 0).trans one_le_two
  | succ J ih =>
    have := block_count (J := J) (Nat.pow_le_pow_right (by norm_num) J.le_succ) le_rfl
    have p : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
    rw [pow_succ 2 J]
    linarith

/-- Among the first `m` places at most `4 √m` lie in a block. -/
theorem count (m : ℕ) (hm : 1 ≤ m) : ∑ i ∈ range m, rare i ≤ 4 * √m := by
  obtain ⟨J, h1, h2⟩ : ∃ J, 4 ^ J ≤ m ∧ m < 4 ^ (J + 1) :=
    ⟨Nat.log 4 m, Nat.pow_log_le_self 4 (by omega), Nat.lt_pow_succ_log_self (by norm_num) m⟩
  have a := block_count h1 h2.le
  have b := count_pow J
  have p : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
  have r : (2 : ℝ) ^ J ≤ √m := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact_mod_cast h1
  linarith

/-- The averages go to `0`. -/
theorem rare_average : Tendsto (average (terms rare)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (grow.const_div_atTop 4)
  · simp only [average, partialSum_terms]
    exact div_nonneg (sum_nonneg fun i _ => rare_nonneg i) (by positivity)
  · simp only [average, partialSum_terms]
    have p : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [← Nat.cast_add_one, div_le_div_iff₀ p (Real.sqrt_pos.2 p)]
    calc _ ≤ 4 * √((n + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (count _ (by omega)) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt p.le]

theorem weight_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ weight t n := by
  unfold weight; positivity

theorem rare_summable {t : ℝ} (ht : 0 ≤ t) : Summable fun n => weight t n * rare n :=
  (weight_sum t).summable.of_nonneg_of_le
    (fun n => mul_nonneg (weight_nonneg ht n) (rare_nonneg n))
    fun n => mul_le_of_le_one_right (weight_nonneg ht n) (rare_le_one n)

/-- The weight at the top of the hump, by Stirling: for `t = N` the place `N` has at least
`1 / (e √N)`. -/
theorem weight_top (N : ℕ) (hN : 1 ≤ N) : 1 / (Real.exp 1 * √N) ≤ weight N N := by
  have s : Stirling.stirlingSeq N ≤ Real.exp 1 / √2 := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have r2 : (0 : ℝ) < √2 := by positivity
  have rN : (0 : ℝ) < √N := by positivity
  have f0 : (0 : ℝ) < N ! := by positivity
  rw [Stirling.stirlingSeq, div_le_div_iff₀ (by positivity) r2, Real.sqrt_mul zero_le_two,
    div_pow, ← Real.exp_natCast_mul, mul_one] at s
  have s' : (N ! : ℝ) ≤ Real.exp 1 * √N * (N ^ N / Real.exp N) := by
    refine le_of_mul_le_mul_right (s.trans_eq ?_) r2
    ring
  rw [weight, Real.exp_neg, div_le_iff₀ (by positivity)]
  have e0 := Real.exp_pos N
  calc (1 : ℝ) = N ! / N ! := (div_self f0.ne').symm
    _ ≤ Real.exp 1 * √N * (N ^ N / Real.exp N) / N ! := by gcongr
    _ = _ := by field_simp

/-- To the right of the top the weights sink slowly: up to `N + √N` they keep the part `1/e`. -/
theorem weight_near (N i : ℕ) (hN : 1 ≤ N) (hi : i * i ≤ N) :
    Real.exp (-1) * weight N N ≤ weight N (N + i) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ((N + i)! : ℝ) ≤ N ! * (N + i) ^ i := by
    rw [← Nat.factorial_mul_ascFactorial]
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add N i)
  have q : ((N : ℝ) + i) ^ i ≤ Real.exp 1 * N ^ i := by
    have a : (N : ℝ) + i ≤ N * Real.exp (i / N) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((i : ℝ) / N)) n0.le
      rwa [mul_add, mul_div_cancel₀ _ n0.ne', mul_one, add_comm] at this
    calc _ ≤ (N * Real.exp (i / N)) ^ i := by gcongr
      _ = Real.exp (i * (i / N)) * N ^ i := by rw [mul_pow, ← Real.exp_natCast_mul]; ring
      _ ≤ _ := by
        gcongr
        rw [mul_div_assoc', div_le_one n0]
        exact_mod_cast hi
  have f0 : (0 : ℝ) < N ! := by positivity
  have f1 : (0 : ℝ) < (N + i)! := by positivity
  have key : Real.exp (-1) * ((N : ℝ) ^ N / N !) ≤ N ^ (N + i) / (N + i)! := by
    rw [mul_div_assoc', div_le_div_iff₀ f0 f1, Real.exp_neg]
    calc _ ≤ (Real.exp 1)⁻¹ * N ^ N * (N ! * (Real.exp 1 * N ^ i)) := by
          gcongr; exact f.trans (by gcongr)
      _ = _ := by field_simp; ring
  calc _ = Real.exp (-N) * (Real.exp (-1) * ((N : ℝ) ^ N / N !)) := by rw [weight]; ring
    _ ≤ _ := by rw [weight]; gcongr

/-- For `t = 4 ^ j` the hump stands over a block, and the average is at least `1/e²`. -/
theorem hump_high (j : ℕ) : Real.exp (-2) ≤ hump rare ((4 ^ j : ℕ) : ℝ) := by
  have N1 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have root : √((4 ^ j : ℕ) : ℝ) = 2 ^ j := by
    rw [show ((4 ^ j : ℕ) : ℝ) = (2 ^ j) ^ 2 by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have top := weight_top _ N1
  rw [root] at top
  have each : ∀ i ∈ range (2 ^ j), Real.exp (-1) * (1 / (Real.exp 1 * 2 ^ j)) ≤
      weight (4 ^ j : ℕ) (4 ^ j + i) * rare (4 ^ j + i) := fun i hi => by
    have hi := (mem_range.1 hi).le
    rw [rare_block j i hi, mul_one]
    refine le_trans (by gcongr) (weight_near _ i N1 ?_)
    calc i * i ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul hi hi
      _ = 4 ^ j := by rw [← mul_pow]; norm_num
  calc Real.exp (-2) = ∑ i ∈ range (2 ^ j), Real.exp (-1) * (1 / (Real.exp 1 * 2 ^ j)) := by
        rw [sum_const, card_range, nsmul_eq_mul, show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add,
          Real.exp_neg]
        push_cast
        field_simp
    _ ≤ ∑ i ∈ range (2 ^ j), weight (4 ^ j : ℕ) (4 ^ j + i) * rare (4 ^ j + i) := sum_le_sum each
    _ = ∑ n ∈ (range (2 ^ j)).map (addLeftEmbedding (4 ^ j)),
          weight (4 ^ j : ℕ) n * rare n := by rw [sum_map]; rfl
    _ ≤ _ := (rare_summable (Nat.cast_nonneg _)).sum_le_tsum _ fun n _ =>
        mul_nonneg (weight_nonneg (Nat.cast_nonneg _) n) (rare_nonneg n)

/-- The squares of the distances from `t` have the average `t`. -/
theorem weight_spread (t : ℝ) : HasSum (fun n : ℕ => weight t n * ((n : ℝ) - t) ^ 2) t := by
  have h0 := weight_sum t
  have h1 : HasSum (fun n : ℕ => weight t n * n) t := by
    rw [← hasSum_nat_add_iff' 1]
    convert h0.mul_left t using 1
    · funext n
      rw [weight, weight, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · simp
  have h2 : HasSum (fun n : ℕ => weight t n * (n * (n - 1))) (t * t) := by
    rw [← hasSum_nat_add_iff' 1]
    convert h1.mul_left t using 1
    · funext n
      rw [weight, weight, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · simp
  convert (h2.add (h1.mul_left (1 - 2 * t))).add (h0.mul_left (t ^ 2)) using 1
  · funext n; ring
  · ring

/-- For `t = 2 * 4 ^ j` the hump stands between two blocks. All blocks are farther from `t` than `t/4`,
so the average is at most `16/t`. -/
theorem hump_low (j : ℕ) (hj : 1 ≤ j) : hump rare (2 * 4 ^ j) ≤ 16 / (2 * 4 ^ j) := by
  set t : ℝ := 2 * 4 ^ j with ht
  have t0 : 0 < t := by positivity
  have far : ∀ n, rare n ≤ 16 / t ^ 2 * ((n : ℝ) - t) ^ 2 := fun n => by
    by_cases h : InBlock n
    · have d : t / 4 ≤ |(n : ℝ) - t| := by
        rcases lt_or_ge n (4 ^ (j + 1)) with hn | hn
        · have b : n ≤ 4 ^ j + 2 ^ j := by
            rcases lt_or_ge n (4 ^ j) with h' | h'
            · exact h'.le.trans (Nat.le_add_right _ _)
            · exact block_unique h' hn h
          have c : 2 * 2 ^ j ≤ 4 ^ j := by
            rw [show 4 ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
            exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right two_pos hj)
          have b' : (n : ℝ) ≤ 4 ^ j + 2 ^ j := by exact_mod_cast b
          have c' : (2 : ℝ) * 2 ^ j ≤ 4 ^ j := by exact_mod_cast c
          rw [abs_sub_comm]
          exact le_trans (by rw [ht]; linarith) (le_abs_self _)
        · have b' : (4 : ℝ) ^ j * 4 ≤ n := by rw [← pow_succ]; exact_mod_cast hn
          exact le_trans (by rw [ht]; linarith) (le_abs_self _)
      have sq : (t / 4) ^ 2 ≤ ((n : ℝ) - t) ^ 2 := by
        rw [← sq_abs ((n : ℝ) - t)]; gcongr
      rw [rare, ite_eq_left h]
      calc (1 : ℝ) = 16 / t ^ 2 * (t / 4) ^ 2 := by field_simp; norm_num
        _ ≤ _ := by gcongr
    · rw [rare, ite_eq_right h]; positivity
  have s := (weight_spread t).mul_left (16 / t ^ 2)
  calc hump rare t ≤ 16 / t ^ 2 * t := by
        refine hasSum_le (fun n => ?_) (rare_summable t0.le).hasSum s
        calc _ ≤ weight t n * (16 / t ^ 2 * ((n : ℝ) - t) ^ 2) :=
              mul_le_mul_of_nonneg_left (far n) (weight_nonneg t0.le n)
          _ = _ := by ring
    _ = _ := by field_simp

/-- The averages with walking weights have no limit. -/
theorem rare_no_limit (l : ℝ) : ¬ Tendsto (hump rare) atTop (𝓝 l) := by
  intro h
  have grow : Tendsto (fun j : ℕ => (4 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have grow' : Tendsto (fun j : ℕ => 2 * (4 : ℝ) ^ j) atTop atTop := grow.const_mul_atTop two_pos
  have high : Real.exp (-2) ≤ l := ge_of_tendsto' (h.comp grow) fun j => by
    have := hump_high j
    push_cast at this
    exact this
  have low : l ≤ 0 := le_of_tendsto_of_tendsto (h.comp grow') (grow'.const_div_atTop 16)
    ((eventually_ge_atTop 1).mono fun j hj => hump_low j hj)
  linarith [Real.exp_pos (-2)]

/-- The claim `m12`. -/
theorem certificate :
    -- `hump s t` is `e^(-t) ∑ s n * t^n / n!`
    (∀ (s : ℕ → ℝ) (t : ℝ), hump s t = Real.exp (-t) * ∑' n : ℕ, s n * t ^ n / n !) ∧
    -- a series for which the limit exists, but not for the same series without its first term; the sums
    -- converge for every `t`, and those of the series itself give `sin (e^t)`
    (∃ a : ℕ → ℝ,
      (∀ t : ℝ, HasSum (fun n : ℕ => partialSum a n * t ^ n / n !) (Real.sin (Real.exp t))) ∧
      (∀ t : ℝ, Summable fun n : ℕ => partialSum (shift a) n * t ^ n / n !) ∧
      (∀ n, partialSum (shift a) n = partialSum a (n + 1) - a 0) ∧
      Tendsto (hump (partialSum a)) atTop (𝓝 0) ∧
      ¬ ∃ l, Tendsto (hump (partialSum (shift a))) atTop (𝓝 l)) ∧
    -- a series whose averages go to `0`, but for which the limit for `t → ∞` does not exist; its partial
    -- sums are `1` for `N ≤ n ≤ N + √N` with `N = 1, 4, 16, 64, …`, and `0` otherwise
    ∃ a : ℕ → ℝ,
      (∀ n : ℕ, ((∃ j : ℕ, (4 : ℝ) ^ j ≤ n ∧ (n : ℝ) ≤ 4 ^ j + √(4 ^ j)) → partialSum a n = 1) ∧
        ((¬ ∃ j : ℕ, (4 : ℝ) ^ j ≤ n ∧ (n : ℝ) ≤ 4 ^ j + √(4 ^ j)) → partialSum a n = 0)) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), partialSum a i) / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 ≤ t → Summable fun n : ℕ => partialSum a n * t ^ n / n !) ∧
      -- the reason: over a block, for `t = N`, the average is at least `1/e²`, and between two blocks,
      -- for `t = 2 N` with `N ≥ 4`, it is at most `16/t`
      (∀ j : ℕ, 1 / Real.exp 1 ^ 2 ≤ hump (partialSum a) (4 ^ j)) ∧
      (∀ j : ℕ, 1 ≤ j → hump (partialSum a) (2 * 4 ^ j) ≤ 16 / (2 * 4 ^ j)) ∧
      ¬ ∃ l, Tendsto (hump (partialSum a)) atTop (𝓝 l) := by
  have form : ∀ (s : ℕ → ℝ) (t : ℝ), hump s t = Real.exp (-t) * ∑' n : ℕ, s n * t ^ n / n ! :=
    fun s t => by
      rw [hump, ← tsum_mul_left]
      exact tsum_congr fun n => by rw [weight]; ring
  have expSum : ∀ t : ℝ, HasSum (fun n : ℕ => t ^ n / n !) (Real.exp t) := fun t => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have sine : ∀ t : ℝ, HasSum (fun n : ℕ => partialSum (terms sinSums) n * t ^ n / n !)
      (Real.sin (Real.exp t)) := fun t => by
    convert sin_sum t using 2 with n
    rw [partialSum_terms]; ring
  have rest : ∀ t : ℝ, HasSum (fun n : ℕ => partialSum (shift (terms sinSums)) n * t ^ n / n !)
      (Real.cos (Real.exp t) * Real.exp t - sinSums 0 * Real.exp t) := fun t => by
    convert (cos_sum t).sub ((expSum t).mul_left (sinSums 0)) using 2 with n
    rw [partialSum_shift_terms]; ring
  refine ⟨form, ⟨terms sinSums, sine, fun t => (rest t).summable, fun n => ?_, ?_, ?_⟩,
    terms rare, fun n => ?_, rare_average, fun t ht => ?_, fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [partialSum_shift_terms, partialSum_terms]; rfl
  · refine squeeze_zero_norm (fun t => ?_) (Real.tendsto_exp_neg_atTop_nhds_zero)
    rw [form, (sine t).tsum_eq, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  · rintro ⟨l, h⟩
    refine cos_exp_no_limit (l + sinSums 0) ((h.add_const (sinSums 0)).congr fun t => ?_)
    rw [form, (rest t).tsum_eq, Real.exp_neg]
    field_simp
    ring
  · have e : (∃ j : ℕ, (4 : ℝ) ^ j ≤ n ∧ (n : ℝ) ≤ 4 ^ j + √(4 ^ j)) ↔ InBlock n := by
      refine exists_congr fun j => ?_
      have root : √((4 : ℝ) ^ j) = 2 ^ j := by
        rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        exact Real.sqrt_sq (by positivity)
      rw [root]
      exact and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)
    rw [e, partialSum_terms, rare]
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · refine ((rare_summable ht).mul_left (Real.exp t)).congr fun n => ?_
    rw [partialSum_terms, weight, Real.exp_neg]
    field_simp
  · have h := hump_high j
    rw [Real.exp_neg, show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul, ← one_div] at h
    push_cast at h
    simpa only [hump, partialSum_terms] using h
  · simpa only [hump, partialSum_terms] using hump_low j hj
  · rintro ⟨l, h⟩
    exact rare_no_limit l (h.congr fun t => by simp only [hump, partialSum_terms])

end Arche.Developments.DoublingForEver.Claim12
