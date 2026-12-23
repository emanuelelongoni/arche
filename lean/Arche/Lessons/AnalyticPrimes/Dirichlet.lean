import Mathlib

namespace Arche.Lessons.AnalyticPrimes.Dirichlet
open Complex Filter EulerProduct
open scoped LSeries.notation Topology
noncomputable section

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def z (s : ℝ) (p : Nat.Primes) : ℂ := χ p * (p : ℂ)^(-(s : ℂ))
def P (s : ℝ) := ∑' p, z χ s p
def ell (s : ℝ) := ∑' p, -log (1 - z χ s p)

private lemma major (s : ℝ) (p : Nat.Primes) : ‖z χ s p‖ ≤ (p : ℝ)^(-s) := by
  rw [z, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re, ofReal_re]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

lemma summable {s : ℝ} (hs : 1 < s) : Summable (z χ s) :=
  ((Nat.Primes.summable_rpow.mpr (neg_lt_neg hs)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (major χ s)).of_norm

/-- nt.analytic.dirichlet.proof, step 1. Exponentiating the logarithmic prime sum. -/
theorem exponential {s : ℝ} (hs : 1 < s) : exp (ell χ s) = LSeries ↗χ s := by
  have H : 1 < (s : ℂ).re := hs
  rw [← tsum_dirichletSummand χ H]
  exact exp_tsum_primes_log_eq_tsum (f := dirichletSummandHom χ (ne_zero_of_one_lt_re H))
    (summable_dirichletSummand χ H)

private def diff (n : ℕ) : ℝ := 1 / (n+1 : ℝ) - 1 / ((n : ℝ)+1+1)

private lemma telescopes : HasSum diff 1 := by
  have pos (n : ℕ) : 0 ≤ diff n := by
    unfold diff
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg pos]
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have E (N : ℕ) : ∑ n ∈ Finset.range N, diff n = 1 - 1 / ((N : ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, diff, Nat.cast_succ]; ring
  simp_rw [E]
  simpa using t.const_sub 1

private lemma remainder {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    ‖-log (1 - z χ s p) - z χ s p‖ ≤ diff (p.val - 2) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h : ‖z χ s p‖ ≤ (p : ℝ)⁻¹ := by
    refine (major χ s p).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs.le)
  have half := h.trans (inv_anti₀ (by norm_num) hp)
  have ht := norm_log_one_add_sub_self_le (z := -z χ s p)
    (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, ← norm_neg (log _ - _), neg_sub] at ht
  rw [sub_eq_neg_add] at ht
  have B : ‖-log (1 - z χ s p) - z χ s p‖ ≤ ‖z χ s p‖ ^ 2 := by
    have hh : (1 - ‖z χ s p‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    convert ht.trans (show ‖z χ s p‖ ^ 2 * (1 - ‖z χ s p‖)⁻¹ / 2 ≤ ‖z χ s p‖ ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z χ s p‖)]) using 2
  refine B.trans ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_)
  rw [diff, Nat.cast_sub p.prop.two_le, Nat.cast_ofNat, show (p : ℝ)-2+1 = p-1 by ring,
    sub_add_cancel]
  have h1 : 0 < (p : ℝ)-1 := by linarith
  field_simp
  linarith

/-- nt.analytic.dirichlet.proof, step 1. Uniform bound for all higher prime powers. -/
theorem errorBound {s : ℝ} (hs : 1 < s) : ‖ell χ s - P χ s‖ ≤ 1 := by
  have H := summable χ hs
  have logs := H.clog_one_sub.neg
  rw [ell, P, ← logs.tsum_sub H]
  refine le_trans ?_ telescopes.tsum_eq.le
  refine (norm_tsum_le_tsum_norm (logs.sub H).norm).trans
    (Summable.tsum_le_tsum_of_inj (fun p : Nat.Primes => p.val-2) ?_ ?_
      (remainder χ hs) (logs.sub H).norm telescopes.summable)
  · intro p r h
    exact Subtype.ext (by have := p.prop.two_le; have := r.prop.two_le; dsimp at h; omega)
  · intro n _
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- nt.analytic.dirichlet.proof, step 2. Orthogonality picks out exactly the desired primes. -/
theorem filterPrimes [NeZero q] {a : ZMod q} (ha : IsUnit a) {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, if a = (p : ZMod q) then (p : ℂ)^(-(s : ℂ)) else 0) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, ψ a⁻¹ * P ψ s := by
  have H (ψ : DirichletCharacter ℂ q) (_ : ψ ∈ Finset.univ) :=
    (summable ψ hs).mul_left (ψ a⁻¹)
  simp_rw [P, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum H, ← tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [z, ← mul_assoc, ← Finset.sum_mul,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  have ht : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  split <;> simp [ht]

end
end Arche.Lessons.AnalyticPrimes.Dirichlet
