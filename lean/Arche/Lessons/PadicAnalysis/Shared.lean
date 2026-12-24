import Arche.Lessons.Padic.Ultrametric

/-! Series in a field with a nonarchimedean absolute value. A series is always summed in the given
order: `Sums x l` says that its partial sums tend to `l`. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Shared

/-- The partial sums of `x 0 + x 1 + ⋯`, in this order, tend to `l`. -/
def Sums {K : Type*} [NormedField K] (x : ℕ → K) (l : K) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 l)

section general
variable {K : Type*} [NormedField K]

theorem Sums.unique {x : ℕ → K} {l m : K} (h : Sums x l) (g : Sums x m) : l = m :=
  tendsto_nhds_unique h g

theorem Sums.congr {x y : ℕ → K} {l : K} (h : Sums x l) (e : ∀ n, x n = y n) : Sums y l := by
  rwa [← funext e]

theorem Sums.add {x y : ℕ → K} {l m : K} (h : Sums x l) (g : Sums y m) :
    Sums (fun n => x n + y n) (l + m) := by
  unfold Sums
  simp only [sum_add_distrib]
  exact Tendsto.add h g

theorem Sums.sub {x y : ℕ → K} {l m : K} (h : Sums x l) (g : Sums y m) :
    Sums (fun n => x n - y n) (l - m) := by
  unfold Sums
  simp only [sum_sub_distrib]
  exact Tendsto.sub h g

theorem Sums.mul_left {x : ℕ → K} {l : K} (h : Sums x l) (c : K) :
    Sums (fun n => c * x n) (c * l) := by
  unfold Sums
  simp only [← mul_sum]
  exact Tendsto.const_mul c h

theorem Sums.mul_right {x : ℕ → K} {l : K} (h : Sums x l) (c : K) :
    Sums (fun n => x n * c) (l * c) :=
  (mul_comm c l ▸ h.mul_left c).congr fun _ => mul_comm _ _

/-- A finite sum is a series. -/
theorem sums_finite {x : ℕ → K} (N : ℕ) (h : ∀ n, N ≤ n → x n = 0) :
    Sums x (∑ i ∈ range N, x i) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact sum_subset (range_mono hn) fun i _ hi => h i (by simpa using hi)

/-- Split off the first term. -/
theorem sums_succ {x : ℕ → K} {l : K} : Sums x l ↔ Sums (fun n => x (n+1)) (l - x 0) := by
  unfold Sums
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [sum_range_succ']
  constructor
  · intro h
    simpa using h.sub_const (x 0)
  · intro h
    simpa using h.add_const (x 0)

theorem Sums.tendsto {x : ℕ → K} {l : K} (h : Sums x l) : Tendsto x atTop (𝓝 0) := by
  have d := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [Function.comp_def, sum_range_succ] using d

theorem _root_.HasSum.sums {x : ℕ → K} {l : K} (h : HasSum x l) : Sums x l := h.tendsto_sum_nat

end general

section ultrametric
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_add_le {a b : K} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_le {a b : K} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact norm_add_le ha (by rwa [norm_neg])

/-- In a complete field a series converges when its terms tend to zero. -/
theorem converges [CompleteSpace K] {x : ℕ → K} (h : Tendsto x atTop (𝓝 0)) : ∃ l, Sums x l :=
  ((Padic.Ultrametric.laws K).2.2.2.2 x).mpr h

/-- A sum of terms of size at most `c` has size at most `c`, however many terms there are. -/
theorem Sums.norm_le {x : ℕ → K} {l : K} (h : Sums x l) {c : ℝ} (b : ∀ n, ‖x n‖ ≤ c) :
    ‖l‖ ≤ c :=
  le_of_tendsto (Tendsto.norm h) (.of_forall fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (b 0))
      fun i _ => b i)

/-- A sum of terms smaller than `c` is smaller than `c`, since the terms tend to zero. -/
theorem Sums.norm_lt {x : ℕ → K} {l : K} (h : Sums x l) {c : ℝ} (b : ∀ n, ‖x n‖ < c) :
    ‖l‖ < c := by
  have pos : 0 < c := (norm_nonneg _).trans_lt (b 0)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h.tendsto (c/2) (half_pos pos)
  let d := (range (N+1)).sup' ⟨0, by simp⟩ (fun n => ‖x n‖)
  have hd : d < c := (sup'_lt_iff _).mpr fun n _ => b n
  refine (h.norm_le (c := max d (c/2)) fun n => ?_).trans_lt (max_lt hd (half_lt_self pos))
  by_cases hn : n < N+1
  · exact le_max_of_le_left (le_sup' (fun n => ‖x n‖) (mem_range.mpr hn))
  · exact le_max_of_le_right (by simpa using (hN n (by omega)).le)

/-- If one term is larger than all others, it gives the size of the sum. -/
theorem Sums.norm_eq {x : ℕ → K} {l : K} (h : Sums x l) (k : ℕ)
    (b : ∀ n, n ≠ k → ‖x n‖ < ‖x k‖) : ‖l‖ = ‖x k‖ := by
  by_cases z : x k = 0
  · have : ∀ n, n = k := fun n => by
      by_contra ne
      have := b n ne
      rw [z, norm_zero] at this
      exact (norm_nonneg _).not_gt this
    have := (this 0).trans (this 1).symm
    omega
  have one : Sums (fun n => if n = k then x k else 0) (x k) := by
    have := sums_finite (x := fun n => if n = k then x k else 0) (k+1)
      fun n hn => ite_eq_right (by omega)
    simpa using this
  have small : ‖l - x k‖ < ‖x k‖ := (h.sub one).norm_lt fun n => by
    by_cases e : n = k
    · simp [e, z]
    · simpa [e] using b n e
  have := (Padic.Ultrametric.laws K).1 (l - x k) (x k) small.ne
  rwa [sub_add_cancel, max_eq_right small.le] at this

/-- A series whose terms tend to zero is also summable without regard to the order. -/
theorem hasSum_iff [CompleteSpace K] {x : ℕ → K} (h : Tendsto x atTop (𝓝 0)) {l : K} :
    HasSum x l ↔ Sums x l := by
  have s : Summable x := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by rwa [Nat.cofinite_eq_atTop])
  exact ⟨HasSum.sums, fun g => by rw [← s.hasSum.sums.unique g]; exact s.hasSum⟩

/-- The value `∑'` of a series whose terms tend to zero is its sum in the given order. -/
theorem sums_tsum [CompleteSpace K] {x : ℕ → K} (h : Tendsto x atTop (𝓝 0)) :
    Sums x (∑' n, x n) := by
  obtain ⟨l, hl⟩ := converges h
  rwa [((hasSum_iff h).mpr hl).tsum_eq]

theorem Sums.tsum_eq [CompleteSpace K] {x : ℕ → K} {l : K} (h : Sums x l) : ∑' n, x n = l :=
  (sums_tsum h.tendsto).unique h

end ultrametric

section binomial
variable {p : ℕ} [hp : Fact p.Prime]

/-- `x (x-1) ⋯ (x-n+1) / n!` for a `p`-adic integer `x`. -/
noncomputable def binom (x : ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  (∏ i ∈ range n, ((x:ℚ_[p]) - i)) / n.factorial

lemma binom_continuous (n : ℕ) : Continuous fun x : ℤ_[p] => binom x n := by
  unfold binom
  fun_prop

/-- For a natural number `m` this is the usual binomial coefficient. -/
lemma binom_nat (m n : ℕ) : binom (m : ℤ_[p]) n = m.choose n := by
  have desc : ∏ i ∈ range n, ((m:ℚ_[p]) - i) = m.descFactorial n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases h : n ≤ m
      · push_cast [Nat.cast_sub h]
        ring
      · simp [Nat.descFactorial_of_lt (not_le.mp h)]
  have := Nat.cast_ne_zero (R := ℚ_[p]).mpr n.factorial_ne_zero
  rw [binom, PadicInt.coe_natCast, desc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_div_cancel_left₀ _ this]

/-- Two continuous functions on the `p`-adic integers that agree at the natural numbers are equal. -/
lemma eq_of_nat {f g : ℤ_[p] → ℚ_[p]} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ m : ℕ, f m = g m) : f = g :=
  PadicInt.denseRange_natCast.equalizer hf hg (funext h)

/-- The binomial coefficients are `p`-adic integers, since they are limits of integers. -/
lemma binom_norm (x : ℤ_[p]) (n : ℕ) : ‖binom x n‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun x : ℤ_[p] => ‖binom x n‖ ≤ 1) x
    (isClosed_le (binom_continuous n).norm continuous_const) fun m => ?_
  rw [binom_nat]
  simpa using Padic.norm_int_le_one (p := p) (m.choose n)

lemma binom_zero (x : ℤ_[p]) : binom x 0 = 1 := by simp [binom]

/-- `Δ` lowers the index of a binomial coefficient by one. -/
lemma binom_succ (x : ℤ_[p]) (n : ℕ) : binom (x+1) (n+1) - binom x (n+1) = binom x n := by
  refine congrFun (eq_of_nat (f := fun x => binom (x+1) (n+1) - binom x (n+1)) ?_
    (binom_continuous n) fun m => ?_) x
  · exact ((binom_continuous _).comp (continuous_id.add continuous_const)).sub (binom_continuous _)
  · rw [← Nat.cast_succ, binom_nat, binom_nat, binom_nat, Nat.succ_eq_add_one, Nat.choose_succ_succ]
    push_cast
    ring

/-- The numbers `∑ (-1)^(n-k) (n choose k) f(k)`. -/
noncomputable def coeffs (f : ℤ_[p] → ℚ_[p]) (n : ℕ) : ℚ_[p] :=
  ∑ k ∈ range (n+1), (-1)^(n-k) * n.choose k * f k

/-- These numbers are the iterated differences `(Δ^n f)(0)`. -/
lemma coeffs_eq (f : ℤ_[p] → ℚ_[p]) (n : ℕ) : (fwdDiff 1)^[n] f 0 = coeffs f n := by
  rw [fwdDiff_iter_eq_sum_shift]
  exact sum_congr rfl fun k _ => by simp [zsmul_eq_mul]

/-- The two formulas `|f(x)| ≤ max |a n|` and `|a n| ≤ max |f(k)|` give equal maxima. -/
lemma maxima {f : ℤ_[p] → ℚ_[p]} (hf : Continuous f)
    (h : ∀ x, Sums (fun n => coeffs f n * binom x n) (f x)) :
    ∃ M : ℝ, IsGreatest (Set.range fun x => ‖f x‖) M ∧
      IsGreatest (Set.range fun n => ‖coeffs f n‖) M := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  have top (y : ℤ_[p]) : ‖f y‖ ≤ ‖f x‖ := hx (Set.mem_univ y)
  have le (n : ℕ) : ‖coeffs f n‖ ≤ ‖f x‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (top k)
    simpa using Padic.norm_int_le_one (p := p) (n.choose k)
  refine ⟨‖f x‖, ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact top y⟩, ?_,
    by rintro _ ⟨n, rfl⟩; exact le n⟩
  by_contra none
  refine lt_irrefl _ ((h x).norm_lt fun n => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (binom_norm x n)).trans_lt
    ((le n).lt_of_ne fun e => none ⟨n, e⟩)

end binomial

end Arche.Lessons.PadicAnalysis.Shared
