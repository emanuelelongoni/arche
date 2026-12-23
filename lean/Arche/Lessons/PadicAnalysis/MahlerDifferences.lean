import Arche.Lessons.PadicAnalysis.Shared

/-! The proof with differences. Mathlib's own theorem of Mahler is not used. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.MahlerDifferences
open Shared

variable {p : ℕ} [hp : Fact p.Prime]

/-- The function is uniformly continuous: a shift by `p ^ t` changes it by at most `p ^ (-s)`. -/
lemma shift_small {f : ℤ_[p] → ℚ_[p]} (hf : Continuous f) (s : ℕ) :
    ∃ t : ℕ, ∀ x : ℤ_[p], ‖f (x + p^t) - f x‖ ≤ ((p:ℝ)⁻¹)^s := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have u := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp u (((p:ℝ)⁻¹)^s) (by positivity)
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hδ
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p))
  refine ⟨t, fun x => ?_⟩
  rw [← dist_eq_norm]
  refine (h ?_).le
  rw [dist_eq_norm, add_sub_cancel_left, norm_pow, PadicInt.norm_p]
  exact ht

lemma nat_mul_le (m : ℕ) (x : ℚ_[p]) : ‖(m:ℚ_[p]) * x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := p) m)

/-- `∑_{j=1}^{m} (m choose j) a (n+j) = ∑ₖ (-1)^(n-k) (n choose k) (f(k+m) - f(k))`. -/
lemma recursion (f : ℤ_[p] → ℚ_[p]) (n m : ℕ) :
    ∑ j ∈ range m, (m.choose (j+1) : ℚ_[p]) * coeffs f (n+(j+1)) =
      ∑ k ∈ range (n+1), (-1)^(n-k) * n.choose k * (f (k+m) - f k) := by
  -- both sides are `(Δ^n f)(m) - (Δ^n f)(0)`
  have a := shift_eq_sum_fwdDiff_iter (1 : ℤ_[p]) ((fwdDiff 1)^[n] f) m 0
  rw [sum_range_succ'] at a
  have it (k : ℕ) : coeffs ((fwdDiff 1)^[n] f) k = coeffs f (n+k) := by
    rw [← coeffs_eq, ← coeffs_eq, ← Function.iterate_add_apply, add_comm]
  simp only [nsmul_eq_mul, coeffs_eq, it] at a
  have b := fwdDiff_iter_eq_sum_shift (1 : ℤ_[p]) f n (0 + (m:ℤ_[p]) * 1)
  rw [a] at b
  have c : ∑ j ∈ range m, (m.choose (j+1) : ℚ_[p]) * coeffs f (n+(j+1)) =
      (∑ k ∈ range (n+1), (-1)^(n-k) * n.choose k * f (k+m)) - coeffs f n := by
    rw [eq_sub_iff_add_eq]
    convert b using 1
    · simp [add_comm]
    · exact sum_congr rfl fun k _ => by simp [zsmul_eq_mul, add_comm]
  rw [c, coeffs, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Step 1. With `q = p ^ t`: if `|a (n+j)| ≤ c` for `0 < j < q`, then
`|a (n+q)| ≤ max (c/p) (p ^ (-s))`. -/
lemma step {f : ℤ_[p] → ℚ_[p]} {s t : ℕ}
    (h : ∀ x : ℤ_[p], ‖f (x + p^t) - f x‖ ≤ ((p:ℝ)⁻¹)^s) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (b : ∀ j, 0 < j → j < p^t → ‖coeffs f (n+j)‖ ≤ c) :
    ‖coeffs f (n+p^t)‖ ≤ max ((p:ℝ)⁻¹ * c) (((p:ℝ)⁻¹)^s) := by
  obtain ⟨q, hq⟩ : ∃ q, p^t = q+1 := ⟨p^t-1, by have := hp.out.pos; have := pow_pos this t; omega⟩
  have r := recursion f n (p^t)
  rw [hq, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, ← hq] at r
  rw [eq_sub_of_add_eq' r]
  refine norm_sub_le ?_ ?_
  · refine le_max_of_le_right
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_)
    rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (nat_mul_le _ _).trans ?_
    simpa using h k
  · refine le_max_of_le_left
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_)
    have jq := mem_range.mp hj
    -- the other binomial coefficients are divisible by `p`
    obtain ⟨d, hd⟩ := hp.out.dvd_choose_pow (n := t) (k := j+1) (by omega) (by omega)
    rw [hd, Nat.cast_mul, mul_assoc, norm_mul, Padic.norm_p]
    gcongr
    exact (nat_mul_le _ _).trans (b _ (by omega) (by omega))

/-- Step 2. The numbers `a n` tend to zero. -/
lemma tends {f : ℤ_[p] → ℚ_[p]} (hf : Continuous f) (one : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (coeffs f) atTop (𝓝 0) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have bound (n : ℕ) : ‖coeffs f n‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (nat_mul_le _ _).trans (one k)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ pp)
  obtain ⟨t, ht⟩ := shift_small hf s
  have small (i : ℕ) (hi : i ≤ s) : ∀ n, i * p^t ≤ n → ‖coeffs f n‖ ≤ ((p:ℝ)⁻¹)^i := by
    induction i with
    | zero => simpa using bound
    | succ i ih =>
      intro n hn
      rw [add_mul, one_mul] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + p^t := ⟨n - p^t, by omega⟩
      refine (step ht m (c := ((p:ℝ)⁻¹)^i) (by positivity) fun j _ _ =>
        ih (by omega) _ (by omega)).trans (max_le (pow_succ' _ _).ge ?_)
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ pp.le) hi
  exact ⟨s * p^t, fun n hn => by
    rw [dist_zero_right]
    exact (small s le_rfl n hn).trans_lt hs⟩

/-- A series of binomial coefficients whose coefficients tend to zero converges uniformly to a
continuous function. -/
lemma series_continuous {a : ℕ → ℚ_[p]} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ g : ℤ_[p] → ℚ_[p], Continuous g ∧ ∀ x, Sums (fun n => a n * binom x n) (g x) := by
  have le (x : ℤ_[p]) (n : ℕ) : ‖a n * binom x n‖ ≤ ‖a n‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (binom_norm x n)
  choose g hg using fun x : ℤ_[p] => converges (squeeze_zero_norm (le x)
    (tendsto_zero_iff_norm_tendsto_zero.mp ha))
  refine ⟨g, ?_, hg⟩
  have unif : TendstoUniformly (fun N (x : ℤ_[p]) => ∑ n ∈ range N, a n * binom x n) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε/2) (half_pos he)
    filter_upwards [eventually_ge_atTop N] with M hM x
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self he)
    have rest := (hg x).sub (sums_finite (x := fun n => if n < M then a n * binom x n else 0) M
      fun n hn => ite_eq_right (by omega))
    rw [sum_congr rfl fun n hn => ite_eq_left (mem_range.mp hn)] at rest
    refine rest.norm_le fun n => ?_
    split_ifs with h
    · simpa using (half_pos he).le
    · rw [sub_zero]
      exact (le x n).trans (by simpa using (hN n (by omega)).le)
  refine unif.continuous (Frequently.of_forall fun N => ?_)
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (binom_continuous n)

/-- At a natural number `m` a series of binomial coefficients is a finite sum. -/
lemma at_nat {b : ℕ → ℚ_[p]} {m : ℕ} {l : ℚ_[p]}
    (h : Sums (fun n => b n * binom (m : ℤ_[p]) n) l) : l = ∑ n ∈ range (m+1), m.choose n * b n := by
  rw [h.unique (sums_finite (m+1) fun n hn => ?_)]
  · exact sum_congr rfl fun n _ => by rw [binom_nat, mul_comm]
  · rw [binom_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Step 3. The function is the sum of its series. -/
lemma represents {f : ℤ_[p] → ℚ_[p]} (hf : Continuous f) (ha : Tendsto (coeffs f) atTop (𝓝 0))
    (x : ℤ_[p]) : Sums (fun n => coeffs f n * binom x n) (f x) := by
  obtain ⟨g, cg, hg⟩ := series_continuous ha
  have : g = f := eq_of_nat cg hf fun m => by
    have newton := shift_eq_sum_fwdDiff_iter (1 : ℤ_[p]) f m 0
    rw [at_nat (hg m)]
    simpa [coeffs_eq] using newton.symm
  exact this ▸ hg x

/-- The values at the natural numbers determine the coefficients one after the other. -/
lemma unique_coeffs {f : ℤ_[p] → ℚ_[p]} {a b : ℕ → ℚ_[p]}
    (ha : ∀ x, Sums (fun n => a n * binom x n) (f x))
    (hb : ∀ x, Sums (fun n => b n * binom x n) (f x)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have := (at_nat (ha m)).symm.trans (at_nat (hb m))
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl fun n hn => by rw [ih n (mem_range.mp hn)]] at this
    simpa using this

/-- nt.padic-analysis.mahler.proof-by-differences -/
theorem mahler (f : ℤ_[p] → ℚ_[p]) (hf : Continuous f) :
    ∃ a : ℕ → ℚ_[p], Tendsto a atTop (𝓝 0) ∧ (∀ x, Sums (fun n => a n * binom x n) (f x)) ∧
      (∀ b : ℕ → ℚ_[p], Tendsto b atTop (𝓝 0) →
        (∀ x, Sums (fun n => b n * binom x n) (f x)) → b = a) ∧
      (∀ n, a n = ∑ k ∈ range (n+1), (-1)^(n-k) * n.choose k * f k) ∧
      ∃ M : ℝ, IsGreatest (Set.range fun x => ‖f x‖) M ∧
        IsGreatest (Set.range fun n => ‖a n‖) M := by
  have lim : Tendsto (coeffs f) atTop (𝓝 0) := by
    -- multiply by a power of `p`
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p)
    have pp : (0:ℝ) < (p:ℝ)^N := pow_pos (by exact_mod_cast hp.out.pos) N
    have nz : (p:ℚ_[p])^N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have h := tends (f := fun x => (p:ℚ_[p])^N * f x) (continuous_const.mul hf) fun x => by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ pp, mul_one]
      exact (hC x (Set.mem_univ x)).trans hN.le
    have := h.const_mul (((p:ℚ_[p])^N)⁻¹)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [coeffs, coeffs, mul_sum]
    exact sum_congr rfl fun k _ => by field_simp
  have rep := represents hf lim
  exact ⟨coeffs f, lim, rep, fun b _ hb => unique_coeffs hb rep, fun _ => rfl, maxima hf rep⟩

end Arche.Lessons.PadicAnalysis.MahlerDifferences
