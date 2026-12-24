import Arche.Lessons.PadicAnalysis.Insert
import Arche.Lessons.PadicAnalysis.LogarithmTerms

open Filter Topology Finset PowerSeries
namespace Arche.Lessons.PadicAnalysis.Logarithm
open Shared LogarithmTerms PadicAnalysis.Insert

section coefficients
variable {K : Type*} [NormedField K] [CharZero K]

lemma coeff_log' (n : ℕ) : coeff n (PowerSeries.log K) = (-1)^(n+1) / n := by
  rw [coeff_log]
  split_ifs with h
  · simp [h]
  · simp

lemma coeff_exp' (n : ℕ) : coeff n (PowerSeries.exp K) = (n.factorial : K)⁻¹ := by
  simp [PowerSeries.coeff_exp]

end coefficients

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

include p

omit [NormedAlgebra ℚ_[p] K] in
/-- Step 2. If the terms of `g(x)` have the size `≤ ρ θ^n` with `θ < 1`, and the coefficients of `f`
satisfy `|c k| ρ^k ≤ 1`, then all products that belong to the total exponent `N` have a size at
most `θ^N`, and `g(x)` may be inserted in `f`. -/
lemma insert_small {f g : K⟦X⟧} (g0 : constantCoeff g = 0) {x y : K} (hx : ‖x‖ < rho p)
    (h : Sums (fun n => coeff n g * x^n) y)
    (hg : ∀ n, ‖coeff n g * x^n‖ ≤ rho p * (‖x‖ / rho p)^n)
    (hf : ∀ k, ‖coeff k f‖ * rho p ^ k ≤ 1) :
    ∃ s, Sums (fun k => coeff k f * y^k) s ∧ Sums (fun N => coeff N (f.subst g) * x^N) s := by
  have r := rho_pos p
  refine insert g0 h (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (quot_lt p hx))
    fun k N _ => ?_
  have pow := coeff_pow_le (g := rescale x g) r.le (by positivity : 0 ≤ ‖x‖ / rho p)
    (fun n => by rw [coeff_rescale, mul_comm]; exact hg n) k N
  rw [← map_pow, coeff_rescale, mul_comm] at pow
  rw [norm_mul]
  calc _ ≤ ‖coeff k f‖ * (rho p ^ k * (‖x‖ / rho p)^N) := by gcongr
    _ = (‖coeff k f‖ * rho p ^ k) * (‖x‖ / rho p)^N := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (hf k)

variable [CharZero K]

/-- Step 2. `log (exp x) = x`. -/
lemma log_exp {x : K} (hx : ‖x‖ < rho p) : plog (pexp x) = x := by
  have r := rho_pos p
  have h := (exp_sums p hx).sub (sums_finite (x := fun n => if n = 0 then (1:K) else 0) 1
    fun n hn => ite_eq_right (by omega))
  simp only [sum_range_one, ite_true] at h
  have e (n : ℕ) : x^n / n.factorial - (if n = 0 then (1:K) else 0) =
      coeff n (PowerSeries.exp K - 1) * x^n := by
    rw [map_sub, coeff_exp', coeff_one, sub_mul, div_eq_mul_inv, mul_comm]
    split_ifs with h <;> simp [h]
  have h1 (n : ℕ) : ‖coeff n (PowerSeries.exp K - 1) * x^n‖ ≤ rho p * (‖x‖ / rho p)^n := by
    rw [← e]
    rcases n with _ | n
    · simpa using r.le
    · simpa using term_bound p (factorial_ge p n) x
  have h2 (k : ℕ) : ‖coeff k (PowerSeries.log K)‖ * rho p ^ k ≤ 1 := by
    rw [coeff_log']
    rcases k with _ | k
    · simp
    · rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact inv_bound p (nat_ge p k)
  obtain ⟨s, hs, ht⟩ := insert_small p (by simp) hx (h.congr e) h1 h2
  rw [subst_log_exp_sub_one] at ht
  have one := sums_finite (x := fun N => coeff N (X : K⟦X⟧) * x^N) 2 fun n hn => by
    rw [coeff_X, ite_eq_right (by omega), zero_mul]
  have : s = x := ht.unique (by simpa [sum_range_succ, coeff_X] using one)
  refine Eq.trans ?_ this
  exact ((log_sums p (by rw [exp_size p hx]; exact hx.trans (rho_lt_one p))).congr
    fun n => by rw [coeff_log']).unique hs

/-- Step 2. `exp (log (1+x)) = 1 + x`. -/
lemma exp_log {x : K} (hx : ‖x‖ < rho p) : pexp (plog (1+x)) = 1 + x := by
  have r := rho_pos p
  have h := log_sums p (u := 1+x) (by simpa using hx.trans (rho_lt_one p))
  simp only [add_sub_cancel_left] at h
  have h1 (n : ℕ) : ‖coeff n (PowerSeries.log K) * x^n‖ ≤ rho p * (‖x‖ / rho p)^n := by
    rw [coeff_log']
    rcases n with _ | n
    · simpa using r.le
    · have := term_bound p (nat_ge p n) x
      rwa [div_mul_eq_mul_div, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
  have h2 (k : ℕ) : ‖coeff k (PowerSeries.exp K)‖ * rho p ^ k ≤ 1 := by
    rw [coeff_exp']
    rcases k with _ | k
    · simp
    · exact inv_bound p (factorial_ge p k)
  obtain ⟨s, hs, ht⟩ := insert_small p constantCoeff_log hx
    (h.congr fun n => by rw [coeff_log']) h1 h2
  rw [subst_exp_log] at ht
  have one := sums_finite (x := fun N => coeff N (1 + X : K⟦X⟧) * x^N) 2 fun n hn => by
    rw [map_add, coeff_one, coeff_X, ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
      zero_mul]
  have : s = 1 + x := ht.unique (by simpa [sum_range_succ, coeff_X, coeff_one] using one)
  refine Eq.trans ?_ this
  exact ((exp_sums p (by rwa [log_size p hx])).congr
    fun n => by rw [coeff_exp', div_eq_mul_inv, mul_comm]).unique hs

/-- Step 3. If the coefficients of `g` satisfy `|g n| ≤ r^n` with `r < 1`, the terms that belong to
`k` and to the total exponent `N` have a size at most `N r^N`, so the logarithm of `1 + g(1)` is
the value of the formal series. -/
lemma log_insert {F : K⟦X⟧} (F0 : constantCoeff F = 1) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) {u : K}
    (hu : ‖u-1‖ < 1) (h : Sums (fun n => coeff n (F-1)) (u-1))
    (hF : ∀ n, ‖coeff n (F-1)‖ ≤ r^n) : Sums (fun N => coeff N (logOf F)) (plog u) := by
  obtain ⟨s, hs, ht⟩ := insert (f := PowerSeries.log K) (g := F-1) (by simp [F0]) (x := 1)
    (h.congr fun n => by simp) (tendsto_self_mul_const_pow_of_lt_one r0 r1) fun k N kN => by
      have := coeff_pow_le zero_le_one r0 (fun n => (hF n).trans_eq (one_mul _).symm) k N
      rw [one_pow, one_mul] at this
      rw [one_pow, mul_one, norm_mul, coeff_log', div_eq_mul_inv, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      gcongr
      exact (norm_nat_ge p k).trans (by exact_mod_cast kN)
  have : plog u = s := ((log_sums p hu).congr fun n => by rw [coeff_log']).unique hs
  rw [this]
  exact ht.congr fun n => by simp [logOf_eq]

/-- Step 3, part (a): `log (u v) = log u + log v`. The formal identity is used for
`(1 + x T)(1 + y T)`, so that the terms are ordered by the total degree in `x` and `y`. -/
lemma log_mul {u v : K} (hu : ‖u-1‖ < 1) (hv : ‖v-1‖ < 1) : plog (u*v) = plog u + plog v := by
  obtain ⟨x, rfl⟩ : ∃ x, u = 1+x := ⟨u-1, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = 1+y := ⟨v-1, by ring⟩
  rw [add_sub_cancel_left] at hu hv
  let r := max ‖x‖ ‖y‖
  have r0 : 0 ≤ r := (norm_nonneg x).trans (le_max_left _ _)
  have r1 : r < 1 := max_lt hu hv
  have xr : ‖x‖ ≤ r := le_max_left _ _
  have yr : ‖y‖ ≤ r := le_max_right _ _
  have xy : ‖x*y‖ ≤ r^2 := by
    rw [norm_mul, sq]
    gcongr
  have lin (z : K) (hz : ‖z‖ ≤ r) :
      Sums (fun N => coeff N (logOf (1 + C z * X))) (plog (1+z)) := by
    refine log_insert p (by simp) r0 r1 (by simpa using hz.trans_lt r1) ?_ fun n => ?_
    · have := sums_finite (x := fun n => coeff n (1 + C z * X - 1 : K⟦X⟧)) 2 fun n hn => by
        rw [add_sub_cancel_left, coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero]
      simpa [sum_range_succ, coeff_X] using this
    · rw [add_sub_cancel_left, coeff_C_mul, coeff_X]
      split_ifs with h
      · simpa [h] using hz
      · simpa using pow_nonneg r0 n
  have expand : (1 + C x * X) * (1 + C y * X) - 1 = C (x+y) * X + C (x*y) * X^2 := by
    rw [map_add, map_mul]
    ring
  have both : Sums (fun N => coeff N (logOf ((1 + C x * X) * (1 + C y * X)))) (plog ((1+x)*(1+y))) := by
    have value : (1+x)*(1+y) - 1 = (x+y) + x*y := by ring
    refine log_insert p (by simp) r0 r1 ?_ ?_ fun n => ?_
    · rw [value]
      exact (norm_add_le (norm_add_le xr yr) (xy.trans (by nlinarith))).trans_lt r1
    · rw [expand, value]
      have := sums_finite (x := fun n => coeff n (C (x+y) * X + C (x*y) * X^2 : K⟦X⟧)) 3
        fun n hn => by
          rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow, ite_eq_right (by omega),
            ite_eq_right (by omega), mul_zero, mul_zero, add_zero]
      have e : ∑ i ∈ range 3, coeff i (C (x+y) * X + C (x*y) * X^2 : K⟦X⟧) = x + y + x*y := by
        simp only [sum_range_succ, sum_range_zero, map_add (coeff _), coeff_C_mul, coeff_X,
          coeff_X_pow]
        norm_num
      exact e ▸ this
    · rw [expand, map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
      rcases n with _ | _ | _ | n
      · simp
      · simpa using norm_add_le xr yr
      · simpa using xy
      · simpa using pow_nonneg r0 (n+3)
  rw [formal_log_mul (by simp) (by simp)] at both
  exact both.unique (((lin x xr).add (lin y yr)).congr fun n => (map_add _ _ _).symm)

omit [CompleteSpace K] [CharZero K] in
/-- Step 4. `(1+x)^p - 1 = x^p + p x (⋯)`, so its size is at most `max (|x|^p) (|x|/p)`. -/
lemma pow_prime_size {x : K} (hx : ‖x‖ < 1) :
    ‖(1+x)^p - 1‖ ≤ max (‖x‖^p) ((p:ℝ)⁻¹ * ‖x‖) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q+1 := ⟨p-1, by have := hp.out.pos; omega⟩
  have e : (1+x)^p - 1 = x^p + ∑ i ∈ range q, x^(i+1) * (p.choose (i+1) : K) := by
    have := add_pow x 1 p
    simp only [one_pow, mul_one] at this
    rw [add_comm 1 x, this]
    conv_lhs => rw [sum_range_succ, hq, sum_range_succ', ← hq]
    simp
    ring
  rw [e]
  refine norm_add_le (by rw [norm_pow]; exact le_max_left _ _) (le_max_of_le_right ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  have iq := mem_range.mp hi
  obtain ⟨d, hd⟩ := hp.out.dvd_choose_self (k := i+1) (by omega) (by omega)
  have np : ‖(p:K)‖ = (p:ℝ)⁻¹ := by rw [norm_nat p, Padic.norm_p]
  rw [hd, Nat.cast_mul, norm_mul, norm_mul, np, pow_succ, norm_mul, norm_pow]
  calc ‖x‖^i * ‖x‖ * ((p:ℝ)⁻¹ * ‖(d:K)‖) = (‖x‖^i * ‖(d:K)‖) * ((p:ℝ)⁻¹ * ‖x‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le)).trans
        (norm_nat_le p d))

omit [CompleteSpace K] [CharZero K] in
/-- Step 4. `u ^ (p ^ k)` tends to `1`. -/
lemma pow_tendsto {u : K} (hu : ‖u-1‖ < 1) :
    Tendsto (fun k : ℕ => ‖u^(p^k) - 1‖) atTop (𝓝 0) := by
  let q := max ‖u-1‖ (p:ℝ)⁻¹
  have q0 : 0 ≤ q := (norm_nonneg _).trans (le_max_left _ _)
  have q1 : q < 1 := max_lt hu (inv_lt_one_of_one_lt₀ (LogarithmTerms.one_lt p))
  have bound (k : ℕ) : ‖u^(p^k) - 1‖ ≤ q^(k+1) := by
    induction k with
    | zero =>
      rw [pow_zero, pow_one, zero_add, pow_one]
      exact le_max_left _ _
    | succ k ih =>
      have small : ‖u^(p^k) - 1‖ ≤ q := ih.trans (pow_le_of_le_one q0 q1.le (Nat.succ_ne_zero k))
      have := pow_prime_size p (small.trans_lt q1)
      rw [add_sub_cancel, ← pow_mul, ← pow_succ] at this
      refine this.trans (max_le ?_ ?_)
      · calc _ ≤ ‖u^(p^k) - 1‖^2 := pow_le_pow_of_le_one (norm_nonneg _)
              (small.trans q1.le) hp.out.two_le
          _ = ‖u^(p^k) - 1‖ * ‖u^(p^k) - 1‖ := sq _
          _ ≤ q^(k+1) * q := by gcongr
      · rw [pow_succ q, mul_comm]
        gcongr
        exact le_max_right _ _
  exact squeeze_zero (fun _ => norm_nonneg _) bound
    ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).comp (tendsto_add_atTop_nat 1))

omit hp [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [CharZero K] in
omit p in
lemma pow_close {u : K} (hu : ‖u-1‖ < 1) (n : ℕ) : ‖u^n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one : ‖u‖ ≤ 1 := by
      have := norm_add_le hu.le (norm_one (α := K)).le
      rwa [sub_add_cancel] at this
    rw [show u^(n+1) - 1 = (u^n - 1) * u + (u - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hu)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) one).trans_lt ih

lemma log_pow {u : K} (hu : ‖u-1‖ < 1) (n : ℕ) : plog (u^n) = n * plog u := by
  induction n with
  | zero =>
    have := log_mul p (u := (1:K)) (v := 1) (by simp) (by simp)
    simpa using this
  | succ n ih =>
    rw [pow_succ, log_mul p (pow_close hu n) hu, ih]
    push_cast
    ring

/-- Step 4, part (c). -/
lemma log_zero {u : K} (hu : ‖u-1‖ < 1) : plog u = 0 ↔ ∃ k : ℕ, u^(p^k) = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := ((pow_tendsto p hu).eventually (gt_mem_nhds (rho_pos p))).exists
    refine ⟨k, ?_⟩
    have := exp_log p hk
    rw [add_sub_cancel, log_pow p hu, h, mul_zero] at this
    rw [← this, pexp, tsum_eq_single 0 fun n hn => by simp [hn]]
    simp
  · rintro ⟨k, hk⟩
    have := log_pow p hu (p^k)
    rw [hk, ← pow_zero u, log_pow p hu, Nat.cast_zero, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))

omit [CharZero K] [IsUltrametricDist K] in
/-- nt.padic-analysis.logarithm.proof: `K` is any complete field that contains `ℚ_p`, with an
absolute value that extends the one of `ℚ_p`. -/
theorem logarithm :
    (∀ x : K, ‖x‖ < 1 → Sums (fun n : ℕ => (-1)^(n+1) / n * x^n) (plog (1+x))) ∧
    (∀ u v : K, ‖u-1‖ < 1 → ‖v-1‖ < 1 → plog (u*v) = plog u + plog v) ∧
    (∀ x : K, ‖x‖ < (p:ℝ)^((-1:ℝ)/((p:ℝ)-1)) →
      Sums (fun n : ℕ => x^n / n.factorial) (pexp x) ∧
      ‖pexp x - 1‖ = ‖x‖ ∧ ‖plog (1+x)‖ = ‖x‖ ∧ plog (pexp x) = x ∧ pexp (plog (1+x)) = 1+x) ∧
    (∀ u : K, ‖u-1‖ < 1 → (plog u = 0 ↔ ∃ k : ℕ, u^(p^k) = 1)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  refine ⟨fun x hx => ?_, fun u v => log_mul p, fun x hx =>
    ⟨exp_sums p hx, exp_size p hx, log_size p hx, log_exp p hx, exp_log p hx⟩,
    fun u => log_zero p⟩
  simpa only [add_sub_cancel_left] using log_sums p (u := 1+x) (by simpa using hx)

end Arche.Lessons.PadicAnalysis.Logarithm
