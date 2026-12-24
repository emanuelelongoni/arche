import Mathlib
import Arche.Lessons.ArithmeticFunctions.Mertens

namespace Arche.Lessons.AnalyticPrimes.Mertens
open Real MeasureTheory Filter Finset Topology
noncomputable section

def primes (x : ℝ) := (Icc 0 ⌊x⌋₊).filter Nat.Prime
def c (p : ℕ) : ℝ := if p.Prime then log p / p else 0
def A (x : ℝ) := ∑ p ∈ Icc 0 ⌊x⌋₊, c p
def S (x : ℝ) := ∑ p ∈ primes x, 1 / (p : ℝ)
def f (x : ℝ) := (log x)⁻¹
def F (x : ℝ) := S x - log (log x) - f x * A x

private lemma first {x : ℝ} (hx : 2 ≤ x) : |A x - log x| ≤ 4 := by
  have he : primes x = (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [primes, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1.2⟩, h.2⟩, fun h => ⟨⟨Nat.zero_le _, h.1.2⟩, h.2⟩⟩
  unfold A c
  rw [← sum_filter, show (Icc 0 ⌊x⌋₊).filter Nat.Prime = _ from he]
  exact ArithmeticFunctions.Mertens.mertensFirst x (by linarith)

private lemma df {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt f (-(x⁻¹) / log x ^ 2) x :=
  (hasDerivAt_log (by linarith : x ≠ 0)).inv (log_pos (by linarith)).ne'

private lemma abel {x y : ℝ} (hx : 2 ≤ x) (h : x ≤ y) :
    |F y - F x| ≤ 4 * (f x - f y) := by
  have hx0 : 0 ≤ x := by linarith
  have ht (t) (ht : t ∈ Set.Icc x y) : 2 ≤ t := hx.trans ht.1
  have cont : ContinuousOn (deriv f) (Set.Icc x y) := by
    refine ContinuousOn.congr (f := fun t : ℝ => -(t⁻¹) / log t ^ 2) ?_
      (fun t ht' => (df (ht t ht')).deriv)
    intro t ht'
    have h₁ : t ≠ 0 := by linarith [ht t ht']
    have h₂ : log t ≠ 0 := (log_pos (by linarith [ht t ht'] : 1 < t)).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hi : IntegrableOn (deriv f) (Set.Icc x y) := cont.integrableOn_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul c hx0 h
    (fun t h' => (df (ht t h')).differentiableAt) hi
  have hs (z : ℝ) : S z = ∑ p ∈ Icc 0 ⌊z⌋₊, f p * c p := by
    unfold S primes
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · have hlog := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
      simp only [c, hp, ite_true, f]
      field_simp
    · simp [c, hp]
  have hid : S y - S x = f y * A y - f x * A x -
      ∫ t in x..y, deriv f t * A t := by
    unfold A
    rw [hs, hs, intervalIntegral.integral_of_le h, sub_eq_iff_eq_add', ← ha]
    rw [← sum_union (by
      refine disjoint_left.mpr fun p hp hp' => ?_
      exact (mem_Ioc.mp hp').1.not_ge (mem_Icc.mp hp).2)]
    congr 1
    ext p
    simp only [mem_union, mem_Icc, mem_Ioc]
    have := Nat.floor_mono h
    omega
  have ia : IntervalIntegrable (fun t => deriv f t * A t) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
      (integrableOn_mul_sum_Icc c hx0 hi)
  have aux (d : ℝ) :
      IntervalIntegrable (fun t => deriv f t * (log t + d)) volume x y ∧
      (∫ t in x..y, deriv f t * (log t + d)) =
        (-log (log y) + f y * d) - (-log (log x) + f x * d) := by
    have i : IntervalIntegrable (fun t => deriv f t * (log t + d)) volume x y :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
        (cont.mul ((continuousOn_id.log (fun t h' => by
          change t ≠ 0
          linarith [ht t h'])).add continuousOn_const)).integrableOn_Icc
    refine ⟨i, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -log (log t) + f t * d) ?_ i⟩
    rw [Set.uIcc_of_le h]
    intro t h'
    have h₁ : t ≠ 0 := by linarith [ht t h']
    have h₂ := (log_pos (show 1 < t by linarith [ht t h'])).ne'
    convert (((hasDerivAt_log h₁).log h₂).neg.add ((df (ht t h')).mul_const d)) using 1
    rw [(df (ht t h')).deriv]
    field_simp
    ring
  have neg (t) (h' : t ∈ Set.Icc x y) : deriv f t ≤ 0 := by
    rw [(df (ht t h')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (hx0.trans h'.1))) (sq_nonneg _)
  have lo := intervalIntegral.integral_mono_on h (aux 4).1 ia fun t h' =>
    mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp (first (ht t h'))).2]) (neg t h')
  have up := intervalIntegral.integral_mono_on h ia (aux (-4)).1 fun t h' =>
    mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp (first (ht t h'))).1]) (neg t h')
  rw [(aux 4).2] at lo
  rw [(aux (-4)).2] at up
  unfold F
  rw [abs_le]
  constructor <;> linarith

private lemma small : Tendsto f atTop (𝓝 0) := tendsto_log_atTop.inv_tendsto_atTop

/-- nt.analytic.mertens.proof (a). The integral remainder is Cauchy with tail at most 4/log x. -/
theorem reciprocal : ∃ M : ℝ, ∀ x ≥ (2 : ℝ), |S x - log (log x) - M| ≤ 8 / log x := by
  have hc : Cauchy (map F atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((eventually_ge_atTop (2:ℝ)).and (small.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))))
    refine ⟨F '' Set.Ici N, image_mem_map (eventually_ge_atTop N), ?_⟩
    have pair (x y : ℝ) (hx : N ≤ x) (h : x ≤ y) : dist (F x) (F y) < ε := by
      rw [dist_comm, Real.dist_eq]
      have hp : 0 < f y := inv_pos.mpr (log_pos (by linarith [(hN x hx).1]))
      linarith [abel (hN x hx).1 h, show f x < ε/4 from (hN x hx).2]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rcases le_total x y with h|h
    · exact pair x y hx h
    · rw [dist_comm]
      exact pair y x hy h
  obtain ⟨L,hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨L + 1, fun x hx => ?_⟩
  have hl := log_pos (show 1 < x by linarith)
  have tail : |L - F x| ≤ 4 * (f x - 0) :=
    le_of_tendsto_of_tendsto ((hL.sub_const _).abs)
      ((small.const_sub _).const_mul _) ((eventually_ge_atTop x).mono fun _ h => abel hx h)
  have err := mul_le_mul_of_nonneg_left (first hx) (inv_nonneg.mpr hl.le)
  rw [← abs_of_pos (inv_pos.mpr hl), ← abs_mul, abs_of_pos (inv_pos.mpr hl),
    mul_sub, inv_mul_cancel₀ hl.ne'] at err
  unfold F f at tail
  rw [div_eq_mul_inv, abs_le]
  constructor <;> linarith [(abs_le.mp tail).1, (abs_le.mp tail).2,
    (abs_le.mp err).1, (abs_le.mp err).2]

def q (p : ℕ) := -log (1 - 1 / (p:ℝ)) - 1 / (p:ℝ)

private lemma remainder (p : ℕ) (hp : p.Prime) :
    0 < q p ∧ q p ≤ 1 / (2 * p * ((p:ℝ) - 1)) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let r : ℝ := 1 / p
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by unfold r; rw [div_lt_one (by linarith : (0:ℝ) < p)]; linarith
  have hs : HasSum (fun n : ℕ => r ^ (n + 1 + 1) / (↑(n+1 : ℕ) + 1)) (q p) := by
    have hh := (hasSum_nat_add_iff' 1).mpr
      (hasSum_pow_div_log_of_abs_lt_one ((abs_of_pos hr).trans_lt hr'))
    simpa [q, r] using hh
  have hg := (hasSum_geometric_of_lt_one hr.le hr').mul_left (r^2/2)
  constructor
  · rw [← hs.tsum_eq]
    exact hs.summable.tsum_pos (fun i => by positivity) 0 (by positivity)
  · have hb : r^2/2 * (1-r)⁻¹ = 1 / (2 * p * ((p:ℝ) - 1)) := by
      unfold r
      have hp' : (0:ℝ) < p := by linarith
      have hd : (p:ℝ) - 1 ≠ 0 := by linarith
      field_simp

    rw [← hb, ← hs.tsum_eq, ← hg.tsum_eq]
    refine hs.summable.tsum_le_tsum (fun n => ?_) hg.summable
    rw [pow_succ, pow_succ]
    push_cast
    calc
      _ ≤ r ^ n * r * r / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = _ := by ring

def P (x : ℝ) := log x * ∏ p ∈ primes x, (1 - 1 / (p:ℝ))

/-- nt.analytic.mertens.proof (b). Sum the higher logarithmic terms, then exponentiate. -/
theorem product : ∃ L : ℝ, 0 < L ∧ Tendsto P atTop (𝓝 L) := by
  let b (p : ℕ) := if p.Prime then q p else 0
  have hb : Summable b := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    · intro p
      unfold b
      split
      · exact (remainder p ‹_›).1.le
      · exact le_rfl
    intro p
    unfold b
    split
    next hp =>
      have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      exact (remainder p hp).2.trans (one_div_le_one_div_of_le (by positivity)
        (by nlinarith))
    next => positivity
  have hq : Tendsto (fun x : ℝ => ∑ p ∈ primes x, q p) atTop (𝓝 (∑' p, b p)) := by
    have hh := hb.hasSum.tendsto_sum_nat.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
    refine hh.congr fun x => ?_
    have he : range (⌊x⌋₊+1) = Icc 0 ⌊x⌋₊ := by ext; simp
    simp only [Function.comp_apply, he, primes, sum_filter, b]
  obtain ⟨M,hM⟩ := reciprocal
  have hm : Tendsto (fun x => S x - log (log x)) atTop (𝓝 M) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop (2:ℝ)).mono fun x hx => ?_) (show Tendsto
        (fun x => 8 * f x) atTop (𝓝 0) by simpa using small.const_mul 8)
    rw [Real.dist_eq]
    simpa [f, div_eq_mul_inv] using hM x hx
  refine ⟨exp (-M - ∑' p, b p), exp_pos _, (hm.neg.sub hq).rexp.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hp (p) (h : p ∈ primes x) : 0 < 1 - 1 / (p:ℝ) :=
    sub_pos.mpr ((div_lt_one (by exact_mod_cast (mem_filter.mp h).2.pos : (0:ℝ) < p)).mpr
      (by exact_mod_cast (mem_filter.mp h).2.one_lt))
  have hl := log_pos (show 1 < x by linarith)
  have he : log (P x) = -(S x - log (log x)) - ∑ p ∈ primes x, q p := by
    unfold P S q
    rw [log_mul hl.ne' (prod_pos hp).ne', log_prod (fun p h => (hp p h).ne'),
      sum_sub_distrib, sum_neg_distrib]
    ring
  exact (congrArg exp he.symm).trans (exp_log (mul_pos hl (prod_pos hp)))

/-- nt.analytic.mertens.proof. Both claims, with C = 8. -/
theorem certificate :
    (∃ M : ℝ, ∀ x ≥ (2 : ℝ), |S x - log (log x) - M| ≤ 8 / log x) ∧
    (∃ L : ℝ, 0 < L ∧ Tendsto P atTop (𝓝 L)) := ⟨reciprocal, product⟩
end
end Arche.Lessons.AnalyticPrimes.Mertens

