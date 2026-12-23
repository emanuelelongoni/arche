import Mathlib
import Arche.Lessons.AnalyticPrimes.Dirichlet

namespace Arche.Lessons.AnalyticPrimes.NaturalDensity
open Real Finset Filter Topology
noncomputable section

/-- The set of primes. -/
def primes : Set ℕ := {n | n.Prime}

/-- Dirichlet's sum of `p ^ (-s)` over the members of `A`. -/
def total (A : Set ℕ) (s : ℝ) : ℝ := ∑' n, A.indicator (fun n : ℕ => (n:ℝ)^(-s)) n

open scoped Classical in
/-- The part of the primes `p ≤ x` that lies in `A`. -/
def part (A : Set ℕ) (x : ℝ) : ℝ :=
  (#{p ∈ Nat.primesLE ⌊x⌋₊ | p ∈ A} : ℝ) / ⌊x⌋₊.primeCounting

lemma summable (A : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (A.indicator (fun n : ℕ => (n:ℝ)^(-s))) :=
  (summable_nat_rpow.mpr (by linarith)).indicator A

/-- The sum over all primes is `ln (1/(s-1)) + O(1)`. -/
theorem allPrimes : ∀ᶠ s : ℝ in 𝓝[>] 1, |total primes s - log (1/(s-1))| ≤ 2 := by
  have h : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    exact show (x : ℂ) ≠ 1 by exact_mod_cast hx.ne'
  have r := (riemannZeta_residue_one.comp h).norm
  rw [norm_one] at r
  have l := r.log one_ne_zero
  rw [log_one] at l
  filter_upwards [l (Metric.closedBall_mem_nhds 0 one_pos), self_mem_nhdsWithin] with s hz hs
  replace hs : 1 < s := hs
  let χ : DirichletCharacter ℂ 1 := 1
  have ex := congrArg norm (Dirichlet.exponential χ hs)
  rw [Complex.norm_exp, DirichletCharacter.LSeries_modOne_eq, LSeries_one_eq_riemannZeta (by simpa using hs)] at ex
  have real : Dirichlet.P χ s = (total primes s : ℂ) := by
    have e := tsum_subtype primes (fun n : ℕ => (n:ℝ)^(-s))
    rw [total, ← e, Complex.ofReal_tsum, Dirichlet.P]
    refine tsum_congr fun p => ?_
    rw [Dirichlet.z, DirichletCharacter.modOne_eq_one', one_mul,
      Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  have near := (Complex.abs_re_le_norm _).trans (Dirichlet.errorBound χ hs)
  rw [real, Complex.sub_re, Complex.ofReal_re] at near
  have s0 : 0 < s - 1 := by linarith
  have z0 : ‖riemannZeta s‖ ≠ 0 := by rw [← ex]; positivity
  have n1 : ‖(s:ℂ) - 1‖ = s - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_of_pos s0]
  simp only [Set.mem_preimage, Function.comp_apply, Metric.mem_closedBall, dist_zero_right,
    norm_mul, n1, norm_eq_abs] at hz
  rw [log_mul s0.ne' z0, ← ex, log_exp] at hz
  rw [one_div, log_inv]
  rw [abs_le] at *
  constructor <;> linarith [hz.1, hz.2, near.1, near.2]

lemma scale : Tendsto (fun s : ℝ => log (1/(s-1))) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1-1)) := tendsto_id.sub_const 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) using sub_pos.mpr hs
  simp only [one_div]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- The sum over all primes, divided by `ln (1/(s-1))`, tends to one. -/
theorem normalised : Tendsto (fun s : ℝ => total primes s / log (1/(s-1))) (𝓝[>] 1) (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (total primes s - log (1/(s-1))) / log (1/(s-1)))
      (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (scale.const_div_atTop 2)
    filter_upwards [allPrimes, scale.eventually_gt_atTop 0] with s h1 h2
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos h2]
    gcongr
  have k := h.add_const 1
  rw [zero_add] at k
  refine k.congr' ?_
  filter_upwards [scale.eventually_gt_atTop 0] with s h2
  field_simp
  ring

/-- Partial summation: weights that decrease keep a lower bound for all partial sums. -/
lemma partialSummation {f g : ℕ → ℝ} {C : ℝ} (hf : Antitone f) (f0 : ∀ n, 0 ≤ f n)
    (hg : ∀ n, -C ≤ ∑ i ∈ range n, g i) (n : ℕ) :
    -C * f 0 ≤ ∑ i ∈ range n, f i * g i := by
  have key : f n * ∑ i ∈ range n, g i - C * (f 0 - f n) ≤ ∑ i ∈ range n, f i * g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a := hg (n+1)
      have b := mul_nonneg (sub_nonneg.mpr (hf n.le_succ))
        (by linarith : 0 ≤ ∑ i ∈ range (n+1), g i + C)
      rw [sum_range_succ] at b ⊢
      rw [sum_range_succ]
      linarith
  have := mul_le_mul_of_nonneg_left (hg n) (f0 n)
  linarith

open scoped Classical in
private lemma shifted {A : Set ℕ} (hA : A ⊆ primes) {s : ℝ} (hs : 1 < s) :
    HasSum (fun i : ℕ => ((i+1:ℕ):ℝ)^(-s) * if i+1 ∈ A then 1 else 0) (total A s) := by
  have h := (summable A hs).hasSum
  rw [← hasSum_nat_add_iff' 1] at h
  have z : (0:ℕ) ∉ A := fun h => Nat.not_prime_zero (hA h)
  rw [sum_range_one, Set.indicator_of_notMem z, sub_zero] at h
  refine h.congr_fun fun i => ?_
  by_cases hi : i+1 ∈ A <;> simp [Set.indicator, hi]

open scoped Classical in
private lemma counted {A : Set ℕ} (hA : A ⊆ primes) (n : ℕ) :
    (∑ i ∈ range n, if i+1 ∈ A then (1:ℝ) else 0) = #{p ∈ Nat.primesLE n | p ∈ A} := by
  have : {p ∈ Nat.primesLE n | p ∈ A} = {p ∈ range (n+1) | p ∈ A} := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hA h.2⟩, h.2⟩⟩
  rw [this, ← sum_boole, sum_range_succ', ite_eq_right fun h => Nat.not_prime_zero (hA h), add_zero]

open scoped Classical in
/-- nt.analytic.false-density.witness, "What is true": if the part of the primes `p ≤ x` in `A`
has a limit, the quotient of Dirichlet's sums has the same limit. -/
theorem dirichletOfNatural {A : Set ℕ} (hA : A ⊆ primes) {d : ℝ}
    (h : Tendsto (part A) atTop (𝓝 d)) :
    Tendsto (fun s => total A s / log (1/(s-1))) (𝓝[>] 1) (𝓝 d) := by
  -- the difference of the sums is small against the sum over all primes
  have bound : ∀ e > 0, ∃ C : ℝ, ∀ s > 1, |total A s - d * total primes s| ≤
      e * total primes s + C := by
    intro e he
    have ev := (h.comp tendsto_natCast_atTop_atTop) (Metric.closedBall_mem_nhds d he)
    obtain ⟨m, hm⟩ := eventually_atTop.mp ev
    let a : ℕ → ℝ := fun i => if i+1 ∈ A then 1 else 0
    let b : ℕ → ℝ := fun i => if i+1 ∈ primes then 1 else 0
    let C : ℝ := (1 + |d|) * m
    have C0 : 0 ≤ C := by positivity
    have small (n : ℕ) : |∑ i ∈ range n, a i - d * ∑ i ∈ range n, b i| ≤
        e * ∑ i ∈ range n, b i + C := by
      have eb : ∑ i ∈ range n, b i = n.primeCounting := by
        rw [counted (le_refl primes), ← Nat.primesLE_card_eq_primeCounting,
          filter_true_of_mem (p := (· ∈ primes)) fun p hp => (Nat.mem_primesLE.mp hp).2]
      have b0 : 0 ≤ ∑ i ∈ range n, b i := by rw [eb]; positivity
      have ab : ∑ i ∈ range n, a i ≤ ∑ i ∈ range n, b i := sum_le_sum fun i _ => by
        by_cases hi : i+1 ∈ A
        · simp [a, b, hi, hA hi]
        · simp only [a, b, hi, ite_false]; split <;> norm_num
      have a0 : 0 ≤ ∑ i ∈ range n, a i := by rw [counted hA]; positivity
      have bn : ∑ i ∈ range n, b i ≤ n := by
        calc _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => by
              simp only [b]; split <;> norm_num
          _ = n := by simp
      rcases le_or_gt m n with hn | hn
      · have q := hm n hn
        simp only [Function.comp_apply, part, Nat.floor_natCast,
          Metric.mem_closedBall, dist_eq] at q
        rw [← counted hA, ← eb] at q
        rcases b0.eq_or_lt with z | z
        · have : ∑ i ∈ range n, a i = 0 := by linarith
          rw [this, ← z]; simpa using C0
        · have : ∑ i ∈ range n, a i - d * ∑ i ∈ range n, b i =
              ((∑ i ∈ range n, a i) / (∑ i ∈ range n, b i) - d) * ∑ i ∈ range n, b i := by
            field_simp
          rw [this, abs_mul, abs_of_pos z]
          linarith [mul_le_mul_of_nonneg_right q z.le]
      · have nm : (n:ℝ) ≤ m := by exact_mod_cast hn.le
        calc _ ≤ |∑ i ∈ range n, a i| + |d * ∑ i ∈ range n, b i| := abs_sub _ _
          _ = ∑ i ∈ range n, a i + |d| * ∑ i ∈ range n, b i := by
            rw [abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
          _ ≤ m + |d| * m := by gcongr <;> linarith
          _ ≤ _ := by simp only [C]; nlinarith
    refine ⟨C, fun s hs => ?_⟩
    let f : ℕ → ℝ := fun i => ((i+1:ℕ):ℝ)^(-s)
    have fa : Antitone f := fun i j hij => rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij) (by linarith)
    have f1 : f 0 = 1 := by simp [f]
    have SA := shifted hA hs
    have SP := shifted (le_refl primes) hs
    have one (t : ℝ) (ht : |t| = 1) :
        -C ≤ e * total primes s + t * (total A s - d * total primes s) := by
      have lim := ((SP.mul_left e).add ((SA.sub (SP.mul_left d)).mul_left t)).tendsto_sum_nat
      refine ge_of_tendsto' lim fun n => ?_
      have p := partialSummation (f := f) (g := fun i => e * b i + t * (a i - d * b i)) (C := C)
        fa (fun i => by positivity) (fun n => by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum]
          have q := small n
          have r := neg_abs_le (t * (∑ i ∈ range n, a i - d * ∑ i ∈ range n, b i))
          rw [abs_mul, ht, one_mul] at r
          linarith) n
      rw [f1, mul_one] at p
      refine p.trans_eq (sum_congr rfl fun i _ => ?_)
      simp only [f, a, b]
      ring
    rw [abs_le]
    constructor <;> linarith [one 1 (by simp), one (-1) (by simp)]
  have diff : Tendsto (fun s => (total A s - d * total primes s) / log (1/(s-1)))
      (𝓝[>] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨C, hC⟩ := bound (e/4) (by positivity)
    filter_upwards [normalised.eventually_lt_const (by norm_num : (1:ℝ) < 2),
      (scale.const_div_atTop C).eventually_lt_const (by positivity : 0 < e/4),
      scale.eventually_gt_atTop 0, self_mem_nhdsWithin] with s h1 h2 h3 hs
    rw [dist_zero_right, norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos h3]
    calc _ ≤ (e/4 * total primes s + C) / log (1/(s-1)) := by gcongr; exact hC s hs
      _ = e/4 * (total primes s / log (1/(s-1))) + C / log (1/(s-1)) := by ring
      _ < e := by nlinarith
  have k := diff.add (normalised.const_mul d)
  rw [zero_add, mul_one] at k
  refine k.congr fun s => ?_
  ring

end
end Arche.Lessons.AnalyticPrimes.NaturalDensity
