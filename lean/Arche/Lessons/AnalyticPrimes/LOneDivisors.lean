import Mathlib
import Arche.Lessons.AnalyticPrimes.DivisorSums

namespace Arche.Lessons.AnalyticPrimes.LOneDivisors
open Filter DivisorSums
open scoped ComplexOrder Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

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

lemma value_inv [NeZero q] (h : χ ≠ 1) :
    Shared.value χ⁻¹ 1 = (starRingEnd ℂ) (Shared.value χ 1) := by
  have h' : χ⁻¹ ≠ 1 := inv_ne_one.mpr h
  refine tendsto_nhds_unique (Shared.value_one χ⁻¹ h') ?_
  refine ((continuous_conj.tendsto _).comp (Shared.value_one χ h)).congr fun N => ?_
  simp only [Function.comp_apply, map_sum, map_div₀, map_add, map_one, map_natCast]
  exact Finset.sum_congr rfl fun n _ => by rw [← MulChar.star_apply' χ]; rfl

/-- nt.analytic.l-one.proof-by-counting-divisors, step 1. A zero at a character with a
nonreal value gives a second zero, and the single pole cannot compensate both. -/
theorem complexCase [NeZero q] (h : χ ≠ 1) (a : ZMod q) (ha : (χ a).im ≠ 0) :
    Shared.value χ 1 ≠ 0 := by
  intro zero
  have h' : χ⁻¹ ≠ 1 := inv_ne_one.mpr h
  have ne : χ ≠ χ⁻¹ := by
    intro e
    apply ha
    have := congrArg (fun ψ : DirichletCharacter ℂ q => ψ a) e
    simp only [← MulChar.star_apply' χ] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  have zero' : Shared.value χ⁻¹ 1 = 0 := by rw [value_inv χ h, zero, _root_.map_zero]
  let T : Finset (DirichletCharacter ℂ q) := {1, χ, χ⁻¹}
  let Φ : ℂ → ℂ := fun s => (∏ ψ ∈ Finset.univ \ T, Shared.value ψ s) *
    (Shared.G q s * (dslope (Shared.value χ) 1 s * Shared.value χ⁻¹ s))
  have mem1 : Shared.H ∈ 𝓝 (1 : ℂ) := Shared.openH.mem_nhds (by simp [Shared.H])
  have diff (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
      DifferentiableAt ℂ (Shared.value ψ) 1 :=
    (Shared.value_differentiableOn ψ hψ).differentiableAt mem1
  have cont : ContinuousAt Φ 1 := by
    refine ContinuousAt.mul (tendsto_finsetProd _ fun ψ hψ => (diff ψ ?_).continuousAt)
      ((Shared.G_differentiableOn.differentiableAt mem1).continuousAt.mul
        ((continuousAt_dslope_same.mpr (diff χ h)).mul (diff _ h').continuousAt))
    rintro rfl
    simp [T] at hψ
  have val : Φ 1 = 0 := by simp [Φ, zero']
  have eq (s : ℝ) (hs : 1 < s) : ∏ ψ : DirichletCharacter ℂ q, LSeries ↗ψ (s : ℂ) = Φ s := by
    have hs' : 1 < (s : ℂ).re := hs
    have hn : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
    rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    congr 1
    · refine Finset.prod_congr rfl fun ψ hψ => Shared.value_eq ψ ?_ hs'
      rintro rfl
      simp [T] at hψ
    · rw [Finset.prod_insert (by simp [h.symm, h'.symm]), Finset.prod_insert (by simpa using ne),
        Finset.prod_singleton, Shared.value_eq χ h hs', Shared.value_eq χ⁻¹ h' hs',
        Shared.G_eq hs', dslope_of_ne _ (sub_ne_zero.mp hn), slope_def_field, zero, sub_zero]
      field_simp
  have lim : Tendsto (fun s : ℝ => (Φ s).re) (𝓝[>] 1) (𝓝 0) := by
    have := (continuous_re.tendsto _).comp (cont.tendsto.comp
      ((continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))))
    simpa [val, Function.comp_def] using this
  have low := ge_of_tendsto lim (b := 1) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := productLower q (s := s) hs
    rw [eq s hs] at this
    exact (Complex.le_def.mp this).1)
  linarith

/-- A character with real values has only the values 0, 1 and -1. -/
private lemma quadratic (h : ∀ a, (χ a).im = 0) : χ.IsQuadratic := by
  intro a
  by_cases u : IsUnit a
  · right
    have n : ‖χ a‖ = 1 := χ.unit_norm_eq_one u.unit
    have e : χ a = ((χ a).re : ℂ) := Complex.ext rfl (h a)
    rw [e, norm_real, Real.norm_eq_abs] at n
    rw [e]
    rcases eq_or_eq_neg_of_abs_eq n with n | n <;> simp [n]
  · exact .inl (χ.map_nonunit u)

/-- nt.analytic.l-one.proof-by-counting-divisors, step 4. A zero would bound the divisor
sums, against their growth along the squares. -/
theorem realCase [NeZero q] (h : χ ≠ 1) (hr : χ.IsQuadratic) : Shared.value χ 1 ≠ 0 := by
  intro zero
  obtain ⟨C, hC⟩ := divisorAsymptotic χ h
  obtain ⟨N, hN, h1⟩ := (((squareGrowth χ hr).eventually (eventually_gt_atTop C)).and
    (eventually_ge_atTop 1)).exists
  have b := hC N (by exact_mod_cast h1)
  rw [zero, mul_zero, sub_zero, Nat.floor_natCast] at b
  have := (re_le_norm _).trans b
  rw [re_sum] at this
  simp only [div_ofReal_re] at this
  exact absurd (hN.trans_le this) (lt_irrefl _)

/-- nt.analytic.l-one.proof-by-counting-divisors, the statement nt.analytic.l-one with its
example: for a nonprincipal character the ordered series of χ(n)/n converges to a
nonzero number, and so does the alternating series of the odd reciprocals. -/
theorem lOne :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∃ l : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, χ ((n : ZMod q)+1) / ((n : ℂ)+1))
        atTop (𝓝 l) ∧ l ≠ 0) ∧
    ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n,
      (-1 : ℝ)^i * (1 / (2*i+1 : ℝ))) atTop (𝓝 l) ∧ l ≠ 0 := by
  refine ⟨fun q _ χ h => ⟨Shared.value χ 1, Shared.value_one χ h, ?_⟩, oddAlternating⟩
  by_cases hr : ∀ a, (χ a).im = 0
  · exact realCase χ h (quadratic χ hr)
  · push Not at hr
    obtain ⟨a, ha⟩ := hr
    exact complexCase χ h a ha

end
end Arche.Lessons.AnalyticPrimes.LOneDivisors
