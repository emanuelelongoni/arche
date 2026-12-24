import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Tauberian.Karamata

open Polynomial MeasureTheory
open scoped Interval

def J (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t
def valP (p : ℝ[X]) (t : ℝ) := p.eval t

lemma cP (p : ℝ[X]) : Continuous (valP p) := p.continuous

def M (b : ℕ → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (1-x) * ∑' n, b n * x^n * g (x^n)

lemma near : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x q p
  exact ⟨p,q⟩

lemma powers (k : ℕ) :
    Tendsto (fun x : ℝ => x^(k+1)) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1)
      (tendsto_id (α := ℝ) (x := 𝓝 1))).pow (k+1)
  · filter_upwards [near] with x h using pow_lt_one₀ h.1.le h.2 (Nat.succ_ne_zero k)

lemma moment (b : ℕ → ℝ) (A : ℝ)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => b n * x^n))
    (lim : Tendsto (fun x : ℝ => (1-x) * ∑' n, b n * x^n) (𝓝[<] 1) (𝓝 A))
    (p : ℝ[X]) :
    (∀ x : ℝ, 0 < x → x < 1 → Summable (fun n => b n * x^n * valP p (x^n))) ∧
    Tendsto (M b (valP p)) (𝓝[<] 1) (𝓝 (A * J (valP p))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have E : valP (p+q) = fun t => valP p t + valP q t := by ext; simp [valP]
    rw [E]
    constructor
    · intro x l r
      simpa only [mul_add] using (hp.1 x l r).add (hq.1 x l r)
    · unfold J
      rw [intervalIntegral.integral_add ((cP p).intervalIntegrable _ _)
        ((cP q).intervalIntegrable _ _), mul_add]
      apply (hp.2.add hq.2).congr'
      filter_upwards [near] with x h
      simp only [M, mul_add, (hp.1 x h.1 h.2).tsum_add (hq.1 x h.1 h.2)]
  | monomial k a =>
    have E : valP (monomial k a) = fun t => a*t^k := by ext; simp [valP, eval_monomial]
    rw [E]
    have eq (x : ℝ) (n : ℕ) : b n*x^n*(a*(x^n)^k) = a*(b n*(x^(k+1))^n) := by
      rw [← pow_mul, ← pow_mul, Nat.add_mul, one_mul, Nat.mul_comm k, pow_add]
      ring
    simp only [eq]
    constructor
    · intro x l r
      exact (conv _ (by positivity) (pow_lt_one₀ l.le r (by omega))).mul_left _
    · let d (x : ℝ) := ∑ i ∈ range (k+1), x^i
      have hd : Tendsto d (𝓝[<] 1) (𝓝 ((k:ℝ)+1)) := by
        have c : Continuous d := by unfold d; fun_prop
        simpa [d] using c.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
      have t := ((lim.comp (powers k)).div hd (by positivity)).const_mul a
      unfold J
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega)]
      convert t.congr' _ using 2
      · ring
      filter_upwards [near] with x h
      have pos : 0 < d x := sum_pos (fun i _ => pow_pos h.1 i) (nonempty_range_iff.mpr (by omega))
      change a * (((1-x^(k+1)) * ∑' n, b n*(x^(k+1))^n) / d x) = _
      unfold M
      simp only [eq, tsum_mul_left]
      rw [← geom_sum_mul_neg]
      change a * (d x * _ * _ / d x) = _
      field_simp

def jump (L R : ℝ → ℝ) (c t : ℝ) := if t < c then L t else R t

def ramp (L R : ℝ → ℝ) (c a : ℝ) (n : ℕ) (t : ℝ) :=
  L t + min 1 (max 0 ((n:ℝ)*(t-c)+a)) * (R t-L t)

lemma rampLimit {L R : ℝ → ℝ} (l : Continuous L) (r : Continuous R) (c a : ℝ) :
    Tendsto (fun n => J (ramp L R c a n)) atTop (𝓝 (J (jump L R c))) := by
  unfold J
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := ramp L R c a) (fun t => ‖L t‖ + ‖R t-L t‖)
  · exact Eventually.of_forall fun n => (show Continuous (ramp L R c a n) by
      unfold ramp; fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_
    unfold ramp
    apply (norm_add_le _ _).trans
    gcongr
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _)
  · exact (l.norm.add (r.sub l).norm).intervalIntegrable _ _
  · have ne : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
      rw [ae_iff]
      simp
    filter_upwards [ne] with t ht _
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne ht with h|h
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (a/(c-t)))] with n hn
      have b := (div_le_iff₀ (by linarith : 0 < c-t)).mp hn
      simp [jump, h, ramp, max_eq_left (show (n:ℝ)*(t-c)+a ≤ 0 by linarith)]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((1-a)/(t-c)))] with n hn
      have b := (div_le_iff₀ (by linarith : 0 < t-c)).mp hn
      simp [jump, h.not_gt, ramp, min_eq_left (le_max_of_le_right
        (show 1 ≤ (n:ℝ)*(t-c)+a by linarith))]

lemma Jbound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (d : ℝ)
    (b : ∀ t ∈ Set.Icc (0:ℝ) 1, f t - g t ≤ d) : J f - J g ≤ d := by
  unfold J
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hf.sub hg).intervalIntegrable _ _) (intervalIntegrable_const (c := d)) b

lemma sandwich {L R : ℝ → ℝ} (l : Continuous L) (r : Continuous R)
    (ord : ∀ t, L t ≤ R t) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p q : ℝ[X], (∀ t ∈ Set.Icc (0:ℝ) 1, valP p t ≤ jump L R c t ∧
      jump L R c t ≤ valP q t) ∧
      J (jump L R c) - ε < J (valP p) ∧ J (valP q) < J (jump L R c) + ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hn'⟩ := ((Metric.tendsto_nhds.1 (rampLimit l r c 0) _ e).and
    (Metric.tendsto_nhds.1 (rampLimit l r c 1) _ e)).exists
  rw [Real.dist_eq, abs_lt] at hn hn'
  have cont (a : ℝ) : Continuous (ramp L R c a n) := by unfold ramp; fun_prop
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun t => ramp L R c 0 n t - ε/3) ((cont 0).sub continuous_const).continuousOn _ e
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun t => ramp L R c 1 n t + ε/3) ((cont 1).add continuous_const).continuousOn _ e
  refine ⟨p,q,?_,?_,?_⟩
  · intro t ht
    have P := abs_lt.mp (hp t ht)
    have Q := abs_lt.mp (hq t ht)
    unfold valP
    refine ⟨le_trans (show eval t p ≤ ramp L R c 0 n t by linarith) ?_,
      le_trans ?_ (show ramp L R c 1 n t ≤ eval t q by linarith)⟩
    · unfold ramp jump
      split_ifs with h
      · simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
          (sub_nonpos.mpr h.le))]
      · linarith [mul_le_of_le_one_left (sub_nonneg.mpr (ord t))
          (min_le_left (1:ℝ) (max 0 ((n:ℝ)*(t-c)+0)))]
    · unfold ramp jump
      split_ifs with h
      · exact le_add_of_nonneg_right (mul_nonneg (le_min zero_le_one (le_max_left _ _))
          (sub_nonneg.mpr (ord t)))
      · have b : 0 ≤ (n:ℝ)*(t-c) := mul_nonneg (by positivity) (sub_nonneg.mpr (le_of_not_gt h))
        rw [min_eq_left (le_max_of_le_right (by linarith)), one_mul]
        linarith
  · have B := Jbound (cont 0) (cP p) (2*(ε/3)) (by
      intro t ht
      unfold valP
      linarith [(abs_lt.mp (hp t ht)).1])
    linarith
  · have B := Jbound (cP q) (cont 1) (2*(ε/3)) (by
      intro t ht
      unfold valP
      linarith [(abs_lt.mp (hq t ht)).2])
    linarith

def cut := Real.exp (-1)
def right (t : ℝ) := 1 / max cut t
def g := jump (fun _ => 0) right cut

lemma cut_bounds : 0 < cut ∧ cut < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

lemma rightC : Continuous right := by
  unfold right
  exact continuous_const.div (continuous_const.max continuous_id)
    fun t => (cut_bounds.1.trans_le (le_max_left _ _)).ne'

lemma integralG : J g = 1 := by
  obtain ⟨p,q⟩ := cut_bounds
  have E : ∀ᵐ t : ℝ ∂volume, t ∈ Ι 0 cut → g t = 0 := by
    have ne : ∀ᵐ t : ℝ ∂volume, t ≠ cut := by rw [ae_iff]; simp
    filter_upwards [ne] with t ht h
    rw [Set.uIoc_of_le p.le] at h
    simp [g, jump, lt_of_le_of_ne h.2 ht]
  have F : Set.EqOn g right (Set.uIcc cut 1) := by
    rw [Set.uIcc_of_le q.le]
    intro t ht
    simp [g, jump, not_lt.mpr ht.1]
  have I : IntervalIntegrable g volume 0 cut :=
    (intervalIntegrable_const (c := (0:ℝ))).congr_ae
      (ae_restrict_iff' measurableSet_uIoc |>.mpr (E.mono fun _ h h' => (h h').symm))
  have D : IntervalIntegrable g volume cut 1 :=
    (rightC.continuousOn.congr F).intervalIntegrable
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals I D,
    intervalIntegral.integral_congr_ae E, intervalIntegral.integral_congr F,
    intervalIntegral.integral_congr (g := fun t => 1/t) (f := right) (by
      rw [Set.uIcc_of_le q.le]
      intro t ht
      exact congrArg (fun y : ℝ => 1/y) (max_eq_right ht.1)),
    integral_one_div (by rw [Set.uIcc_of_le q.le]; exact fun h => p.not_ge h.1)]
  simp [cut, Real.log_inv]

def sample (d : ℝ) (N : ℕ) := Real.exp (-d/N)

lemma sampleLim {d : ℝ} (hd : 0 < d) :
    Tendsto (sample d) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · unfold sample
    simpa [div_eq_mul_inv] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-d)).rexp
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))

lemma index {d : ℝ} (hd : 0 < d) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    Real.exp (-d) ≤ sample d N ^ n ↔ n ≤ N := by
  unfold sample
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [neg_mul, mul_neg, neg_le_neg_iff, mul_comm d, mul_le_mul_iff_left₀ hd]
  exact_mod_cast Iff.rfl

lemma gLimit (b : ℕ → ℝ) (A : ℝ) (hb : ∀ n, 0 ≤ b n)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => b n * x^n))
    (lim : Tendsto (fun x : ℝ => (1-x) * ∑' n, b n * x^n) (𝓝[<] 1) (𝓝 A)) :
    Tendsto (M b g) (𝓝[<] 1) (𝓝 A) := by
  have ha : 0 ≤ A := ge_of_tendsto lim (by
    filter_upwards [near] with x h
    exact mul_nonneg (sub_nonneg.mpr h.2.le) (tsum_nonneg fun n =>
      mul_nonneg (hb n) (pow_nonneg h.1.le _)))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε/(2*(A+1))
  have hd : 0 < d := by unfold d; positivity
  have small : A*d < ε/2 := by
    have H : d*(2*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [H,hd]
  obtain ⟨p,q,B,P,Q⟩ := sandwich continuous_const rightC
    (fun t => div_nonneg zero_le_one (cut_bounds.1.le.trans (le_max_left _ _))) cut hd
  change J g - d < _ at P
  change _ < J g + d at Q
  rw [integralG] at P Q
  have hp := moment b A conv lim p
  have hq := moment b A conv lim q
  filter_upwards [near, Metric.tendsto_nhds.1 hp.2 (ε/2) (by positivity),
    Metric.tendsto_nhds.1 hq.2 (ε/2) (by positivity)] with x h l r
  have t (n : ℕ) := B (x^n) ⟨pow_nonneg h.1.le _, pow_le_one₀ h.1.le h.2.le⟩
  have pos (n : ℕ) := mul_nonneg (hb n) (pow_nonneg h.1.le n)
  have low (n : ℕ) := mul_le_mul_of_nonneg_left (t n).1 (pos n)
  have high (n : ℕ) := mul_le_mul_of_nonneg_left (t n).2 (pos n)
  have S : Summable (fun n => b n * x^n * g (x^n)) := by
    apply Summable.of_nonneg_of_le _ high (hq.1 x h.1 h.2)
    intro n
    apply mul_nonneg (pos n)
    unfold jump
    split
    · exact le_rfl
    · exact div_nonneg zero_le_one (cut_bounds.1.le.trans (le_max_left _ _))
  have L : M b (valP p) x ≤ M b g x := mul_le_mul_of_nonneg_left
    ((hp.1 x h.1 h.2).tsum_le_tsum low S) (sub_nonneg.mpr h.2.le)
  have U : M b g x ≤ M b (valP q) x := mul_le_mul_of_nonneg_left
    (S.tsum_le_tsum high (hq.1 x h.1 h.2)) (sub_nonneg.mpr h.2.le)
  rw [Real.dist_eq, abs_lt] at l r ⊢
  constructor
  · linarith only [L,l,mul_le_mul_of_nonneg_left P.le ha,small]
  · linarith only [U,r,mul_le_mul_of_nonneg_left Q.le ha,small]

/-- ana.tauberian.karamata.proof — positive coefficients. -/
theorem karamata (b : ℕ → ℝ) (A : ℝ) (hb : ∀ n, 0 ≤ b n)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => b n * x^n))
    (lim : Tendsto (fun x : ℝ => (1-x) * ∑' n, b n * x^n) (𝓝[<] 1) (𝓝 A)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range (N+1), b n) atTop (𝓝 A) := by
  have T := (gLimit b A hb conv lim).comp (sampleLim (d := 1) zero_lt_one)
  have D : Tendsto (fun N : ℕ => (N:ℝ)*(1-sample 1 N)) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => (-1:ℝ)/N) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [neg_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      · filter_upwards [eventually_gt_atTop 0] with N hn
        exact div_ne_zero (by norm_num) (by positivity)
    have H := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).comp h
    rw [Real.exp_zero] at H
    apply H.congr
    intro N
    simp [sample, smul_eq_mul]
    ring
  have H := T.div D one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  let x := sample 1 N
  have p : 0 < x := Real.exp_pos _
  have q : x < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have I (n : ℕ) : cut ≤ x^n ↔ n ≤ N := index zero_lt_one hn n
  have eq : ∑' n, b n*x^n*g (x^n) = ∑ n ∈ range (N+1), b n := by
    rw [tsum_eq_sum (s := range (N+1)) (by
      intro n h
      simp only [mem_range] at h
      simp [g,jump,lt_of_not_ge (mt (I n).mp (by omega))])]
    apply sum_congr rfl
    intro n h
    have a := (I n).mpr (Nat.le_of_lt_succ (mem_range.mp h))
    simp [g,jump,a.not_gt,right,max_eq_right a, (pow_pos p n).ne']
  change (1-x) * _ / ((N:ℝ)*(1-x)) = _
  rw [eq]
  have : 0 < 1-x := sub_pos.mpr q
  field_simp

set_option maxHeartbeats 800000 in
/-- ana.tauberian.karamata.proof — partial sums represented by a real sequence. -/
theorem boundedBelow (a : ℕ → ℂ) (s : ℂ) (u : ℕ → ℝ) (K : ℝ)
    (hu : ∀ n, (u n : ℂ) = ∑ i ∈ range (n+1), a i) (lo : ∀ n, -K ≤ u n)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x:ℂ)^n))
    (lim : Tendsto (fun x : ℝ => ∑' n, a n * (x:ℂ)^n) (𝓝[<] 1) (𝓝 s)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ n ∈ range N, ∑ i ∈ range (n+1), a i)
      atTop (𝓝 s) := by
  let b (n : ℕ) := u n + K
  let f (x : ℝ) := ∑' n, a n * (x:ℂ)^n
  have H (x : ℝ) (p : 0 ≤ x) (q : x < 1) :
      HasSum (fun n => ((b n*x^n : ℝ) : ℂ)) ((f x+K) * ((1-x:ℝ):ℂ)⁻¹) := by
    have A := conv x p q
    have G := hasSum_geometric_of_norm_lt_one (ξ := (x:ℂ))
      (by simpa [Real.norm_eq_abs,abs_of_nonneg p])
    have S := (summable_norm_sum_mul_range_of_summable_norm A.norm G.summable.norm).of_norm
    have E := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm A.norm G.summable.norm
    rw [G.tsum_eq] at E
    rw [Complex.ofReal_sub, Complex.ofReal_one, add_mul, show f x = ∑' n, a n * (x:ℂ)^n from rfl, E]
    convert S.hasSum.add (G.mul_left (K:ℂ)) using 1
    funext n
    simp only [b, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, hu, add_mul, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  have R (x : ℝ) (p : 0 ≤ x) (q : x < 1) :
      HasSum (fun n => b n*x^n) (((f x).re+K) * (1-x)⁻¹) := by
    simpa only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.add_re] using Complex.hasSum_re (H x p q)
  have L : Tendsto (fun x : ℝ => (1-x) * ∑' n, b n*x^n) (𝓝[<] 1) (𝓝 (s.re+K)) := by
    apply ((Complex.continuous_re.continuousAt.tendsto.comp lim).add_const K).congr'
    filter_upwards [near] with x h
    rw [(R x h.1.le h.2).tsum_eq]
    change (f x).re + K = _
    have : 0 < 1-x := sub_pos.mpr h.2
    field_simp
  have se : (s.re:ℂ) = s := by
    have t := Complex.continuous_ofReal.continuousAt.tendsto.comp L
    have eq : ((s.re+K:ℝ):ℂ) = s + K := by
      apply tendsto_nhds_unique t
      apply (lim.add_const (K:ℂ)).congr'
      filter_upwards [near] with x h
      change f x + K = (( (1-x) * ∑' n, b n*x^n : ℝ) : ℂ)
      rw [Complex.ofReal_mul, Complex.ofReal_tsum, (H x h.1.le h.2).tsum_eq]
      have nz : ((1-x:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr h.2).ne'
      field_simp
    rw [Complex.ofReal_add] at eq
    exact add_right_cancel eq
  have T := karamata b _ (fun n => by unfold b; linarith [lo n])
    (fun x p q => (R x p q).summable) L
  have t := (T.div ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
    (by norm_num)).sub_const K
  rw [add_zero, div_one, add_sub_cancel_right] at t
  apply (tendsto_add_atTop_iff_nat 1).mp
  nth_rw 1 [← se]
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp t).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Pi.div_apply, b, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← hu, Complex.real_smul, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- ana.tauberian.karamata.proof — combined certificate. -/
theorem certificate :
    (∀ (b : ℕ → ℝ) (A : ℝ) (_hb : ∀ n, 0 ≤ b n)
    (_conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => b n * x^n))
    (_lim : Tendsto (fun x : ℝ => (1-x) * ∑' n, b n * x^n) (𝓝[<] 1) (𝓝 A)),
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range (N+1), b n) atTop (𝓝 A)) ∧
    (∀ (a : ℕ → ℂ) (s : ℂ) (u : ℕ → ℝ) (K : ℝ)
    (_hu : ∀ n, (u n : ℂ) = ∑ i ∈ range (n+1), a i) (_lo : ∀ n, -K ≤ u n)
    (_conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x:ℂ)^n))
    (_lim : Tendsto (fun x : ℝ => ∑' n, a n * (x:ℂ)^n) (𝓝[<] 1) (𝓝 s)),
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ n ∈ range N, ∑ i ∈ range (n+1), a i)
      atTop (𝓝 s)) :=
  ⟨karamata, boundedBelow⟩

end Arche.Lessons.Tauberian.Karamata
