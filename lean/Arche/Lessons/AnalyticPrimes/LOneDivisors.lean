import Mathlib

namespace Arche.Lessons.AnalyticPrimes.LOneDivisors
open ArithmeticFunction Filter
open scoped ComplexOrder Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma divisorSum (n : ℕ) :
    χ.zetaMul n = ∑ d ∈ n.divisors, χ d := by
  simp only [DirichletCharacter.zetaMul, coe_zeta_mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']

private lemma localSum (h : χ.IsQuadratic) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ χ.zetaMul (p^e) ∧ (Even e → 1 ≤ χ.zetaMul (p^e)) := by
  rw [divisorSum, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, map_pow]
  rcases h p with H | H | H
  · rw [Finset.sum_range_succ']
    simp [H, pow_succ]
  · simp only [H, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ⟨Nat.cast_nonneg _, fun _ => by exact_mod_cast Nat.succ_pos e⟩
  · simp only [H, neg_one_geom_sum]
    by_cases he : Even e <;> simp [Nat.even_add_one, he]

lemma coefficients (h : χ.IsQuadratic) :
    (∀ n, 0 ≤ χ.zetaMul n) ∧ (∀ k : ℕ, 0 < k → 1 ≤ χ.zetaMul (k^2)) := by
  have mult : χ.zetaMul.IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)
  constructor
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [mult.multiplicative_factorization χ.zetaMul hn]
    exact Finset.prod_nonneg fun p hp => (localSum χ h (Nat.prime_of_mem_primeFactors hp) _).1
  intro k hk
  rw [mult.multiplicative_factorization _ (pow_ne_zero 2 hk.ne')]
  refine Finset.one_le_prod₀ ?_
  intro p hp
  apply (localSum χ h (Nat.prime_of_mem_primeFactors hp) _).2
  simp [Nat.factorization_pow, two_mul]

/-- nt.analytic.l-one.proof-by-counting-divisors, step 2. Squares alone
force the weighted divisor sums to grow without bound. -/
theorem squareGrowth (h : χ.IsQuadratic) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (χ.zetaMul n).re / Real.sqrt n) atTop atTop := by
  obtain ⟨pos, sq⟩ := coefficients χ h
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨m, hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop B)).exists
  filter_upwards [eventually_ge_atTop (m^2)] with N hN
  let f := fun i : ℕ => (i+1)^2
  have inj : Function.Injective f := by
    intro i j e
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) e
    omega
  have sub : (Finset.range m).image f ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by unfold f; exact Nat.one_le_pow _ _ (by omega),
      (Nat.pow_le_pow_left (Finset.mem_range.mp hi) 2).trans hN⟩
  refine hm.trans (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun n => (χ.zetaMul n).re / Real.sqrt n)
    (fun n _ _ => div_nonneg (Complex.nonneg_iff.mp (pos n)).1 (Real.sqrt_nonneg _))))
  rw [Finset.sum_image inj.injOn]
  apply Finset.sum_le_sum
  intro i _
  simp only [f, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.sqrt_sq (show 0 ≤ (i : ℝ)+1 by positivity)]
  exact div_le_div_of_nonneg_right (Complex.le_def.mp (sq (i+1) (by omega))).1 (by positivity)

/-- Example in nt.analytic.l-one, accompanying nt.analytic.l-one.proof-by-counting-divisors.
An independent alternating-series estimate gives a positive lower bound. -/
theorem oddAlternating :
    ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n,
      (-1 : ℝ)^i * (1 / (2*i+1 : ℝ))) atTop (𝓝 l) ∧ l ≠ 0 := by
  let f := fun i : ℕ => 1 / (2*i+1 : ℝ)
  have mono : Antitone f := by
    intro i j h
    exact one_div_le_one_div_of_le (by positivity) (by linarith [show (i : ℝ) ≤ j by exact_mod_cast h])
  have t : Tendsto f atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (show Tendsto (fun i : ℕ => 2*i) atTop atTop from
        tendsto_atTop_mono (fun i => show id i ≤ 2*i by change i ≤ 2*i; omega) tendsto_id)
    simpa [f, Function.comp_def] using H
  obtain ⟨l, hl⟩ := mono.tendsto_alternating_series_of_tendsto_zero t
  refine ⟨l, hl, ?_⟩
  have B := mono.alternating_series_le_tendsto hl 1
  norm_num [Finset.sum_range_succ, f] at B
  linarith


open Complex EulerProduct
open scoped LSeries.notation
noncomputable section

private def w (s : ℝ) (p : Nat.Primes) : ℂ := χ p * (p : ℂ)^(-(s : ℂ))

private lemma series {s : ℝ} (hs : 1 < s) :
    Summable (fun p => -Complex.log (1 - w χ s p)) ∧
    ∀ p, ‖w χ s p‖ < 1 := by
  have B (p : Nat.Primes) : ‖w χ s p‖ ≤ (p : ℝ)^(-s) := by
    rw [w, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re, ofReal_re]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  refine ⟨((Nat.Primes.summable_rpow.mpr (neg_lt_neg hs)).of_nonneg_of_le
    (fun _ => norm_nonneg _) B).of_norm.clog_one_sub.neg, fun p => (B p).trans_lt ?_⟩
  rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
  exact .inr (Real.one_lt_rpow (by exact_mod_cast p.prop.one_lt) (by linarith))

private lemma atPrime [NeZero q] {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    0 ≤ ∑ ψ : DirichletCharacter ℂ q, -Complex.log (1 - w ψ s p) := by
  have H (ψ : DirichletCharacter ℂ q) (_ : ψ ∈ Finset.univ) :=
    (Complex.hasSum_taylorSeries_neg_log' ((series ψ hs).2 p)).summable
  simp_rw [fun ψ : DirichletCharacter ℂ q =>
    (Complex.hasSum_taylorSeries_neg_log' ((series ψ hs).2 p)).tsum_eq.symm]
  rw [← Summable.tsum_finsetSum H]
  apply tsum_nonneg
  intro n
  simp only [w, mul_pow, ← map_pow, ← Finset.sum_div, ← Finset.sum_mul,
    DirichletCharacter.sum_characters_eq ℂ]
  apply div_nonneg _ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  apply mul_nonneg
  · split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · apply pow_nonneg
    rw [cpow_neg]
    exact (inv_natCast_cpow_ofReal_pos p.prop.ne_zero s).le

/-- nt.analytic.l-one.proof-by-counting-divisors, step 1. Orthogonality in
the prime-power logarithm makes the full product at least one. -/
theorem productLower (q : ℕ) [NeZero q] {s : ℝ} (hs : 1 < s) :
    1 ≤ ∏ ψ : DirichletCharacter ℂ q, LSeries ↗ψ (s : ℂ) := by
  have E (ψ : DirichletCharacter ℂ q) :
      LSeries ↗ψ (s : ℂ) = Complex.exp (∑' p, -Complex.log (1 - w ψ s p)) := by
    have H : 1 < (s : ℂ).re := hs
    rw [← tsum_dirichletSummand ψ H]
    exact (exp_tsum_primes_log_eq_tsum (f := dirichletSummandHom ψ (ne_zero_of_one_lt_re H))
      (summable_dirichletSummand ψ H)).symm
  simp_rw [E]
  rw [← Complex.exp_sum, ← Summable.tsum_finsetSum
    (fun ψ (_ : ψ ∈ Finset.univ) => (series ψ hs).1)]
  have bound (z : ℂ) (hz : 0 ≤ z) : 1 ≤ Complex.exp z := by
    obtain ⟨hb, hi⟩ := Complex.nonneg_iff.mp hz
    have e : z = (z.re : ℂ) := Complex.ext rfl hi.symm
    rw [e, ← Complex.ofReal_exp]
    exact_mod_cast Real.one_le_exp_iff.mpr hb
  exact bound _ (tsum_nonneg (atPrime (q := q) hs))

end
end Arche.Lessons.AnalyticPrimes.LOneDivisors
