import Mathlib

namespace Arche.Lessons.AnalyticPrimes.Zeta
open Complex Filter EulerProduct
open scoped Topology
noncomputable section

def P (N : ℕ) (s : ℂ) := ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹

private lemma major {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : a ≤ s.re) (n : ℕ) :
    ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-a) := by
  rw [norm_natCast_cpow_of_re_ne_zero _ (by rw [neg_re]; linarith), neg_re]
  by_cases h : n = 0
  · simp [h, Real.zero_rpow (show -s.re ≠ 0 by linarith),
      Real.zero_rpow (show -a ≠ 0 by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    (neg_le_neg hs)

/-- nt.analytic.zeta.proof (a), by a summable majorant on each smaller half-plane. -/
theorem series {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(n : ℂ) ^ (-s)‖) ∧ DifferentiableAt ℂ riemannZeta s := by
  obtain ⟨a, ha, h⟩ := exists_between hs
  have H := Real.summable_nat_rpow.mpr (show -a < -1 by linarith)
  refine ⟨H.of_nonneg_of_le (fun _ => norm_nonneg _) (major ha h.le), ?_⟩
  have U : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const continuous_re
  have D := differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (w : ℂ) => (n : ℂ) ^ (-w)) H
    (fun n w hw => (((hasDerivAt_id' w).neg.const_cpow
      (Or.inr (neg_ne_zero.mpr (ne_zero_of_one_lt_re (ha.trans hw))))).differentiableAt
        ).differentiableWithinAt) U (fun n w hw => major ha (le_of_lt hw) n)
  exact (D.congr fun w hw => (tsum_riemannZetaSummand (ha.trans hw)).symm).differentiableAt
    (U.mem_nhds h)

private lemma uniform {a : ℝ} (ha : 1 < a) :
    TendstoUniformlyOn P riemannZeta atTop {w | a < w.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have H := Real.summable_nat_rpow.mpr (show -a < -1 by linarith)
  obtain ⟨M, hM⟩ := norm_tsum_smoothNumbers_sub_tsum_lt H
    (by simp [Real.zero_rpow (show -a ≠ 0 by linarith)]) he
  filter_upwards [eventually_ge_atTop M] with N hN
  intro w hw
  have hw' := ha.trans (show a < w.re from hw)
  let f := riemannZetaSummandHom (ne_zero_of_one_lt_re hw')
  have hf : Summable (fun n => ‖f n‖) := (series hw').1
  have e : P N w = ∑' n : N.smoothNumbers, f n :=
    prod_primesBelow_geometric_eq_tsum_smoothNumbers (f := f.toMonoidHom) hf.of_norm N
  rw [dist_eq, e, ← tsum_riemannZetaSummand hw',
    ← hf.of_norm.tsum_subtype_add_tsum_subtype_compl N.smoothNumbers, add_sub_cancel_left]
  have t := hM N hN
  rw [← H.tsum_subtype_add_tsum_subtype_compl N.smoothNumbers, add_sub_cancel_left] at t
  exact lt_of_le_of_lt ((norm_tsum_le_tsum_norm (hf.subtype _)).trans
    (((hf.subtype _).tsum_le_tsum (fun n : ↥(N.smoothNumbersᶜ) => major ha (le_of_lt hw) n) (H.subtype _)).trans
      (le_abs_self _))) t

private lemma small {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  refine (major hs le_rfl p).trans_lt ?_
  rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
  exact .inr (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith))

/-- nt.analytic.zeta.proof (b), via smooth integers and the denominator bound. -/
theorem product {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => P N s) atTop (𝓝 (riemannZeta s)) ∧ riemannZeta s ≠ 0 := by
  obtain ⟨a, ha, h⟩ := exists_between hs
  have A := (uniform ha).tendsto_at (x := s) h
  have B := (uniform ha).tendsto_at (x := (s.re : ℂ)) h
  refine ⟨A, ?_⟩
  have bound : 1 ≤ ‖riemannZeta s‖ * ‖riemannZeta s.re‖ := by
    apply ge_of_tendsto (A.norm.mul B.norm)
    refine Eventually.of_forall fun N => ?_
    simp only [P, norm_prod, ← Finset.prod_mul_distrib]
    apply Finset.one_le_prod₀
    intro p hp
    have pr := (Nat.mem_primesBelow.mp hp).2
    have r := small hs pr
    have z := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one] at z
    have eq : (p : ℂ) ^ (-(s.re : ℂ)) = ↑‖(p : ℂ) ^ (-s)‖ := by
      rw [norm_natCast_cpow_of_re_ne_zero _ (by rw [neg_re]; linarith), neg_re,
        ofReal_cpow (by positivity), ofReal_natCast, ofReal_neg]
    rw [eq, norm_inv, norm_inv, ← mul_inv, ← ofReal_one, ← ofReal_sub,
      Complex.norm_of_nonneg (by linarith)]
    have nz : 0 < ‖1 - (p : ℂ) ^ (-s)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun e => by rw [← e, norm_one] at r; exact lt_irrefl _ r))
    rw [ofReal_one, one_le_inv₀ (mul_pos nz (sub_pos.mpr r))]
    refine (mul_le_mul_of_nonneg_right z (sub_nonneg.mpr r.le)).trans ?_
    nlinarith [sq_nonneg ‖(p : ℂ) ^ (-s)‖]
  intro e
  simp [e] at bound; linarith

private def factor (p : ℕ) (s : ℂ) := (1 - (p : ℂ) ^ (-s))⁻¹
private def term (s : ℂ) (p : ℕ) :=
  log (p : ℂ) * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))

private lemma fd {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    factor p s ≠ 0 ∧ DifferentiableAt ℂ (factor p) s ∧ -logDeriv (factor p) s = term s p := by
  have hn : 1 - (p : ℂ) ^ (-s) ≠ 0 :=
    sub_ne_zero.mpr (fun e => by have h := small hs hp; rw [← e, norm_one] at h; exact lt_irrefl _ h)
  have D := ((((hasDerivAt_id' s).neg.const_cpow (c := (p : ℂ))
    (.inl (by exact_mod_cast hp.ne_zero))).const_sub 1).inv hn)
  refine ⟨inv_ne_zero hn, D.differentiableAt, ?_⟩
  rw [logDeriv_apply, (show deriv (factor p) s = _ from D.deriv)]
  unfold factor term
  simp only [Pi.neg_apply]
  field_simp


private lemma finiteLog (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    -deriv (P N) s / P N s = ∑ p ∈ N.primesBelow, term s p := by
  have e : P N = ∏ p ∈ N.primesBelow, factor p := by ext; simp [P, factor]
  rw [neg_div, ← logDeriv_apply, e, logDeriv_prod
    (fun p hp => (fd hs (Nat.mem_primesBelow.mp hp).2).1)
    (fun p hp => (fd hs (Nat.mem_primesBelow.mp hp).2).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p hp => (fd hs (Nat.mem_primesBelow.mp hp).2).2.2

open ArithmeticFunction hiding log
open scoped ArithmeticFunction.vonMangoldt

private def coeff (s : ℂ) (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s

private lemma coeffSum {s : ℂ} (hs : 1 < s.re) : Summable (coeff s) := by
  refine (LSeriesSummable_vonMangoldt hs).congr fun n => ?_
  by_cases h : n = 0
  · simp [h, coeff]
  exact LSeries.term_of_ne_zero h (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s

private def pair (s : ℂ) (u : Nat.Primes × ℕ) := coeff s (Nat.Primes.prodNatEquiv u)

private lemma row {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    term s p = ∑' k, pair s (p,k) := by
  have g := (hasSum_geometric_of_norm_lt_one (small hs p.property)).mul_left
    (log (p : ℂ) * (p : ℂ) ^ (-s))
  rw [term, div_eq_mul_inv, ← g.tsum_eq]
  apply tsum_congr
  intro k
  simp only [pair, coeff, Nat.Primes.coe_prodNatEquiv_apply, vonMangoldt_apply_pow
    (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.property, div_eq_mul_inv, ← cpow_neg]
  have m : ((↑((p : ℕ) ^ (k+1))) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ (k+1) :=
    map_pow (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)) (p : ℕ) (k+1)
  rw [m, pow_succ, ← ofReal_natCast, ofReal_log (by positivity)]
  ring

private lemma regroup (c : ℕ → ℂ) (H : Summable c)
    (sup : Function.support c ⊆ {n | IsPrimePow n}) :
    HasSum (fun p : Nat.Primes => ∑' k, c (Nat.Primes.prodNatEquiv (p,k))) (∑' n, c n) := by
  let g : {n : ℕ // IsPrimePow n} → ℂ := fun n => c n.val
  have G : Summable g := H.subtype _
  have S := (Nat.Primes.prodNatEquiv.summable_iff (f := g)).mpr G
  have e : ∑' u, (g ∘ Nat.Primes.prodNatEquiv) u = ∑' n, c n :=
    (Nat.Primes.prodNatEquiv.tsum_eq g).trans (tsum_subtype_eq_of_support_subset sup)
  exact S.prod.hasSum_iff.mpr (S.tsum_prod.symm.trans e)

private lemma expand {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => term s p) (∑' n, coeff s n) := by
  have H := coeffSum hs
  have sup : Function.support (coeff s) ⊆ {n | IsPrimePow n} := by
    intro n hn
    change IsPrimePow n
    by_contra h
    exact hn (by simp [coeff, vonMangoldt_eq_zero_iff.mpr h])
  have E : (fun p : Nat.Primes => term s p) = fun p => ∑' k, pair s (p,k) := funext (row hs)
  rw [E]
  exact regroup _ H sup

/-- nt.analytic.zeta.proof (c), by the derivative limit and prime-power expansion. -/
theorem logarithmic {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s := by
  obtain ⟨a, ha, h⟩ := exists_between hs
  have D (N : ℕ) : DifferentiableOn ℂ (P N) {w | a < w.re} :=
    DifferentiableOn.fun_finsetProd (f := factor) fun p hp w hw =>
      (fd (ha.trans hw) (Nat.mem_primesBelow.mp hp).2).2.1.differentiableWithinAt
  have A := ((uniform ha).tendstoLocallyUniformlyOn.deriv (Eventually.of_forall D)
    (isOpen_lt continuous_const continuous_re)).tendsto_at (a := s) h
  have B := A.neg.div (product hs).1 (product hs).2
  have C := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime}) (f := term s)).mp
    (expand hs)
  apply tendsto_nhds_unique B
  exact C.tendsto_sum_nat.congr (fun N => by
    simp only [Pi.div_apply, Function.comp_apply]
    rw [finiteLog N hs, Nat.primesBelow, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Nat.Prime i <;> simp [hi])

/-- nt.analytic.zeta.proof. Absolute convergence, Euler product and logarithmic derivative. -/
theorem certificate {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(n : ℂ) ^ (-s)‖) ∧
    (∑' n : ℕ, (n : ℂ) ^ (-s)) = riemannZeta s ∧
    DifferentiableAt ℂ riemannZeta s ∧
    Tendsto (fun N => P N s) atTop (𝓝 (riemannZeta s)) ∧ riemannZeta s ≠ 0 ∧
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^s) ∧
    -deriv riemannZeta s / riemannZeta s =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^s :=
  ⟨(series hs).1, tsum_riemannZetaSummand hs, (series hs).2, (product hs).1,
    (product hs).2, coeffSum hs, logarithmic hs⟩

end
end Arche.Lessons.AnalyticPrimes.Zeta
