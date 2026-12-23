import Arche.Lessons.AnalyticPrimes.Zeta
import Arche.Lessons.AnalyticPrimes.ZetaStrip
import Arche.Lessons.AnalyticPrimes.LineOne

/-! Step 1 of `nt.analytic.theta-integral.proof`: with `Φ(s) = ∑ ln p / p^s`, the function
`Φ(s) - 1/(s-1)` continues to an open set that contains the half plane `Re s ≥ 1`. -/

namespace Arche.Lessons.AnalyticPrimes.ThetaContinuation
open Complex Filter Set
open scoped Topology
noncomputable section

/-- `ln n` for a prime `n`, and `0` otherwise. -/
def c (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- `Φ(s) = ∑_p ln p / p^s`. -/
def Φ (s : ℂ) := ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)

/-- The summand `ln p / (p^s (p^s - 1))`, written with `p^{-s}`. -/
def Q (n : ℕ) (s : ℂ) := (c n : ℂ) * ((n : ℂ) ^ (-s))^2 / (1 - (n : ℂ) ^ (-s))

/-- The sum of `ln p / (p^s (p^s - 1))` over the primes. -/
def R (s : ℂ) := ∑' n : ℕ, Q n s

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  split_ifs
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

lemma c_sum {a : ℝ} (ha : 1 < a) : Summable fun n : ℕ => c n * (n:ℝ) ^ (-a) := by
  have he : 0 < (a-1)/2 := by linarith
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (c_nonneg n) (by positivity)) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (show -((a+1)/2) < -1 by linarith)).div_const ((a-1)/2))
  unfold c
  split_ifs with h
  · have hn : 0 < (n:ℝ) := by exact_mod_cast h.pos
    calc _ ≤ (n:ℝ)^((a-1)/2) / ((a-1)/2) * (n:ℝ)^(-a) :=
          mul_le_mul_of_nonneg_right (Real.log_natCast_le_rpow_div n he) (by positivity)
      _ = _ := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hn]
        congr 2
        ring
  · rw [zero_mul]; positivity

lemma norm_pow_prime {n : ℕ} (hn : n.Prime) (s : ℂ) : ‖(n:ℂ)^(-s)‖ = (n:ℝ)^(-s.re) := by
  rw [norm_natCast_cpow_of_pos hn.pos, neg_re]

lemma norm_term (n : ℕ) (s : ℂ) : ‖(c n : ℂ) * (n:ℂ)^(-s)‖ = c n * (n:ℝ)^(-s.re) := by
  by_cases h : n.Prime
  · rw [norm_mul, norm_pow_prime h, Complex.norm_of_nonneg (c_nonneg n)]
  · simp [c, h]

lemma Φ_sum {s : ℂ} (hs : 1 < s.re) : Summable fun n : ℕ => (c n : ℂ) * (n:ℂ)^(-s) :=
  Summable.of_norm ((c_sum hs).congr fun n => (norm_term n s).symm)

/-- The majorant of the last series for `Re s ≥ a > 1/2`. -/
lemma Q_bound {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) (n : ℕ) :
    (n.Prime → 1 - (n:ℂ)^(-s) ≠ 0) ∧
    ‖Q n s‖ ≤ c n * (n:ℝ)^(-(2*a)) / (1 - (2:ℝ)^(-a)) := by
  have h2 : (2:ℝ)^(-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos ha)
  by_cases h : n.Prime
  · have hn : (2:ℝ) ≤ n := by exact_mod_cast h.two_le
    have b1 : ‖(n:ℂ)^(-s)‖ ≤ (n:ℝ)^(-a) := by
      rw [norm_pow_prime h]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    have b2 : (n:ℝ)^(-a) ≤ (2:ℝ)^(-a) :=
      Real.rpow_le_rpow_of_nonpos two_pos hn (neg_nonpos.mpr ha.le)
    have b3 : 1 - (2:ℝ)^(-a) ≤ ‖1 - (n:ℂ)^(-s)‖ := by
      have := norm_sub_norm_le (1:ℂ) ((n:ℂ)^(-s))
      rw [norm_one] at this
      linarith
    refine ⟨fun _ => norm_pos_iff.mp (by linarith), ?_⟩
    rw [Q, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg (c_nonneg n)]
    have e : (n:ℝ)^(-(2*a)) = ((n:ℝ)^(-a))^2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      ring
    rw [e]
    exact div_le_div₀ (mul_nonneg (c_nonneg n) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b1 2) (c_nonneg n))
      (by linarith) b3
  · exact ⟨fun h' => absurd h' h, by simp [Q, c, h]⟩

/-- The last series is holomorphic for `Re s > 1/2`, by uniform convergence. -/
lemma R_holo {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ R s := by
  obtain ⟨a, ha, h⟩ := exists_between hs
  have ha0 : 0 < a := by linarith
  have U : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const continuous_re
  refine (differentiableOn_tsum_of_summable_norm (F := Q)
    ((c_sum (show 1 < 2*a by linarith)).div_const (1 - (2:ℝ)^(-a))) (fun n w hw => ?_) U
    (fun n w hw => (Q_bound ha0 (le_of_lt hw) n).2)).differentiableAt (U.mem_nhds h)
  by_cases p : n.Prime
  · have d : DifferentiableAt ℂ (fun w : ℂ => (n:ℂ)^(-w)) w :=
      ((hasDerivAt_id' w).neg.const_cpow
        (.inl (by exact_mod_cast p.ne_zero))).differentiableAt
    exact (((d.pow 2).const_mul (c n : ℂ)).div (d.const_sub 1)
      ((Q_bound ha0 (le_of_lt hw) n).1 p)).differentiableWithinAt
  · have : Q n = fun _ => 0 := by ext; simp [Q, c, p]
    rw [this]
    exact differentiableWithinAt_const _

open private expand term from Arche.Lessons.AnalyticPrimes.Zeta in
/-- `-ζ'/ζ = ∑_p ln p/(p^s - 1) = Φ + ∑_p ln p/(p^s(p^s - 1))` for `Re s > 1`. -/
theorem logarithmic {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s = Φ s + R s := by
  have H := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime}) (f := term s)).mp (expand hs)
  have sQ : Summable fun n => Q n s :=
    Summable.of_norm_bounded ((c_sum (show 1 < 2*1 by norm_num)).div_const (1 - (2:ℝ)^(-1:ℝ)))
      fun n => (Q_bound one_pos hs.le n).2
  rw [Zeta.logarithmic hs, Φ, R, ← (Φ_sum hs).tsum_add sQ]
  refine H.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  by_cases h : n.Prime
  · have nz := (Q_bound one_pos hs.le n).1 h
    rw [indicator_of_mem (show n ∈ {n : ℕ | n.Prime} from h)]
    simp only [term, Q, c, h, ite_true]
    rw [ofReal_log (by positivity), ofReal_natCast]
    field_simp
    ring
  · rw [indicator_of_notMem (show n ∉ {n : ℕ | n.Prime} from h)]
    simp [Q, c, h]

/-- `(s-1)ζ(s)`, with the value `1` at `s = 1`, by the formula for the continuation. -/
def k (s : ℂ) := s - s * (s-1) * ZetaStrip.J s

lemma k_eq {s : ℂ} (hs : s ≠ 1) : k s = (s-1) * ZetaStrip.continuation s := by
  have := sub_ne_zero.mpr hs
  unfold k ZetaStrip.continuation
  field_simp

lemma k_holo {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ k s := by
  have d : DifferentiableAt ℂ (fun w : ℂ => w) s := differentiableAt_id
  exact d.sub ((d.mul (d.sub_const 1)).mul (ZetaStrip.holo hs))

/-- The continuation is the zeta function up to the line `Re s = 1`. -/
lemma zeta_eq {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    riemannZeta s = ZetaStrip.continuation s := by
  have hc : s ∈ closure {w : ℂ | 1 < w.re} := by rw [closure_setOfPred_lt_re]; exact hs
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  have o : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    (isOpen_lt continuous_const continuous_re : IsOpen {w : ℂ | 0 < w.re}).inter isOpen_ne
  have A := (differentiableAt_riemannZeta h1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {w : ℂ | 1 < w.re}))
  have B := (ZetaStrip.extension.1.differentiableAt (o.mem_nhds
    ⟨by linarith, h1⟩)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {w : ℂ | 1 < w.re}))
  refine tendsto_nhds_unique A (B.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw using (ZetaStrip.formula hw).symm

/-- No zeros for `Re s ≥ 1`: the Euler product, the theorem on the line, and the pole at `1`. -/
lemma k_ne {s : ℂ} (hs : 1 ≤ s.re) : k s ≠ 0 := by
  by_cases h1 : s = 1
  · simp [k, h1]
  rw [k_eq h1, ← zeta_eq hs h1]
  refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
  rcases hs.lt_or_eq with h | h
  · exact (Zeta.product h).2
  have e : s = 1 + I * (s.im : ℂ) := by apply Complex.ext <;> simp [← h]
  rw [e]
  refine LineOne.nonzero _ fun h0 => h1 ?_
  rw [e, h0]
  simp

/-- The continuation of `Φ(s) - 1/(s-1)`. -/
def Ψ (s : ℂ) := -deriv k s / k s - R s

/-- nt.analytic.theta-integral.proof, step 1. -/
theorem continuation : ∃ W : Set ℂ, IsOpen W ∧ {s : ℂ | 1 ≤ s.re} ⊆ W ∧
    (∀ s ∈ W, 1/2 < s.re) ∧ DifferentiableOn ℂ Ψ W ∧
    ∀ s : ℂ, 1 < s.re → Φ s - 1 / (s-1) = Ψ s := by
  have o : IsOpen {s : ℂ | 1/2 < s.re} := isOpen_lt continuous_const continuous_re
  have dk : DifferentiableOn ℂ k {s : ℂ | 1/2 < s.re} := fun s (hs : 1/2 < s.re) =>
    (k_holo (by linarith)).differentiableWithinAt
  refine ⟨{s : ℂ | 1/2 < s.re} ∩ k ⁻¹' {0}ᶜ,
    dk.continuousOn.isOpen_inter_preimage o isOpen_compl_singleton,
    fun s (hs : 1 ≤ s.re) => ⟨show 1/2 < s.re by linarith, k_ne hs⟩, fun s hs => hs.1, ?_, ?_⟩
  · rintro s ⟨hs, nz⟩
    have dd := (dk.deriv o).differentiableAt (o.mem_nhds hs)
    exact ((dd.neg.div (dk.differentiableAt (o.mem_nhds hs)) nz).sub
      (R_holo hs)).differentiableWithinAt
  · intro s hs
    have h1 : s ≠ 1 := by rintro rfl; simp at hs
    have nz := (Zeta.product hs).2
    have n1 := sub_ne_zero.mpr h1
    have ev : k =ᶠ[𝓝 s] fun w => (w-1) * riemannZeta w := by
      filter_upwards [(isOpen_lt continuous_const continuous_re :
        IsOpen {w : ℂ | 1 < w.re}).mem_nhds hs] with w hw
      have hw : 1 < w.re := hw
      have w1 : w ≠ 1 := by rintro rfl; simp at hw
      rw [k_eq w1, zeta_eq hw.le w1]
    have D := ((hasDerivAt_id' s).sub_const 1).mul
      (differentiableAt_riemannZeta h1).hasDerivAt
    have L := logarithmic hs
    rw [Ψ, ev.deriv_eq, ev.eq_of_nhds, (show deriv (fun w => (w-1) * riemannZeta w) s = _
      from D.deriv), eq_sub_of_add_eq L.symm]
    field_simp
    ring

end
end Arche.Lessons.AnalyticPrimes.ThetaContinuation
