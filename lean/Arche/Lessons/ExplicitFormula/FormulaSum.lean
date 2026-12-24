import Mathlib
import Arche.Lessons.AnalyticPrimes.Zeta
import Arche.Lessons.ExplicitFormula.Perron
import Arche.Lessons.ExplicitFormula.Symmetry

/-! nt.explicit.formula.proof, Step 1: the count as an integral over a vertical line. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real ArithmeticFunction.vonMangoldt
noncomputable section
namespace Arche.Lessons.ExplicitFormula.FormulaSum
local notation "ζ" => riemannZeta

/-- `ψ₀(x)`: the count in which a jump at `x` is taken with half its size. -/
def psi0 (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n - if (⌊x⌋₊ : ℝ) = x then Λ ⌊x⌋₊ / 2 else 0

/-- The prime powers other than `x`. -/
def others (x : ℝ) : Set ℝ := {y | y ≠ x ∧ ∃ n : ℕ, IsPrimePow n ∧ y = n}
/-- `⟨x⟩`: the distance from `x` to the nearest prime power other than `x`. -/
def gap (x : ℝ) : ℝ := Metric.infDist x (others x)

lemma othersNe (x : ℝ) : (others x).Nonempty := by
  by_cases h : x = 2
  · exact ⟨3, by rw [h]; norm_num, 3, Nat.prime_three.isPrimePow, by norm_num⟩
  · exact ⟨2, Ne.symm h, 2, Nat.prime_two.isPrimePow, by norm_num⟩

lemma gapPos (x : ℝ) : 0 < gap x := by
  have c : IsClosed (others x) := by
    have : others x = (fun n : ℕ => (n : ℝ)) '' {n | (n : ℝ) ≠ x ∧ IsPrimePow n} := by
      ext y; constructor
      · rintro ⟨h, n, hn, rfl⟩; exact ⟨n, ⟨h, hn⟩, rfl⟩
      · rintro ⟨n, ⟨h, hn⟩, rfl⟩; exact ⟨h, n, hn, rfl⟩
    rw [this]
    exact Nat.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  exact (c.notMem_iff_infDist_pos (othersNe x)).mp fun h => h.1 rfl

lemma gapLe {x : ℝ} {n : ℕ} (hn : IsPrimePow n) (h : (n : ℝ) ≠ x) : gap x ≤ |x - n| := by
  have := Metric.infDist_le_dist_of_mem (x := x) (show (n : ℝ) ∈ others x from ⟨h, n, hn, rfl⟩)
  rwa [Real.dist_eq] at this

/-- The abscissa `c = 1 + 1/ln x`. -/
def ab (x : ℝ) : ℝ := 1 + 1 / Real.log x

variable {x T : ℝ}

lemma logPos (hx : 2 ≤ x) : 69/100 < Real.log x :=
  (by linarith [Real.log_two_gt_d9] : (69/100 : ℝ) < Real.log 2).trans_le
    (Real.log_le_log two_pos hx)

lemma abBounds (hx : 2 ≤ x) : 1 < ab x ∧ ab x < 5/2 := by
  have := logPos hx
  unfold ab
  constructor
  · have : 0 < 1 / Real.log x := by positivity
    linarith
  · have : 1 / Real.log x < 3/2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith

lemma abPow (hx : 2 ≤ x) : x ^ ab x = Real.exp 1 * x := by
  have := logPos hx
  rw [ab, Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_def_of_pos (by linarith),
    mul_one_div_cancel (by linarith), mul_comm]

/-- The integral over the line. -/
def line (x c T : ℝ) : ℂ := 1 / (2 * π * I) *
  (I * ∫ t in (-T)..T, -(deriv ζ (c + t * I) / ζ (c + t * I)) * Perron.f x (c + t * I))

/-- The series is uniformly convergent on the segment and is integrated term by term. -/
lemma exchange (hx : 0 < x) {c : ℝ} (hc : 1 < c) :
    HasSum (fun n : ℕ => (Λ n : ℂ) * Perron.J c T (x / n)) (line x c T) := by
  have cr : ∀ t : ℝ, (c + t * I : ℂ).re = c := fun t => by simp
  have nz : ∀ t : ℝ, (c + t * I : ℂ) ≠ 0 := fun t h => by
    have := cr t; rw [h] at this; simp at this; linarith
  have cn : ∀ t : ℝ, c ≤ ‖(c + t * I : ℂ)‖ := fun t => by
    have := re_le_norm (c + t * I : ℂ); rwa [cr] at this
  let F := fun (n : ℕ) (t : ℝ) => (Λ n : ℂ) * Perron.f (x / n) (c + t * I)
  let b := fun n : ℕ => Λ n / (n : ℝ) ^ c * (x ^ c / c)
  have F0 (t : ℝ) : F 0 t = 0 := by simp [F]
  have bound (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ b n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [F0]; simp [b]
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [F, b]
    rw [norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Perron.fNorm (by positivity), cr, Real.div_rpow hx.le n0.le]
    have : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    calc _ ≤ Λ n * (x ^ c / (n : ℝ) ^ c / c) := by gcongr; exact cn t
      _ = _ := by ring
  have S : Summable fun n : ℕ => Λ n / (n : ℝ) ^ c := by
    refine ((AnalyticPrimes.Zeta.certificate (s := c) (by simpa using hc)).2.2.2.2.2.1.norm).congr
      fun n => ?_
    rw [norm_div, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [norm_natCast_cpow_of_pos hn, ofReal_re]
  have fm (y : ℝ) (hy : 0 < y) : Continuous fun t : ℝ => Perron.f y (c + t * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (g := Perron.f y) (f := fun t : ℝ => (c : ℂ) + t * I)
      (Perron.fDiff hy (nz t)).continuousAt (by fun_prop)
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -T)
    (b := T) (F := F) (f := fun t : ℝ => -(deriv ζ (c + t * I) / ζ (c + t * I)) *
      Perron.f x (c + t * I)) (fun n _ => b n) (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [show F 0 = fun _ => 0 from funext F0]; exact aestronglyMeasurable_const
        · have n0 : (0 : ℝ) < n := by exact_mod_cast hn
          exact ((fm _ (div_pos hx n0)).const_mul _).aestronglyMeasurable)
    (fun n => .of_forall fun t _ => bound n t) (.of_forall fun _ _ => S.mul_right _)
    (by simp) (.of_forall fun t _ => by
      obtain ⟨-, -, -, -, -, sm, eq⟩ := AnalyticPrimes.Zeta.certificate (s := c + t * I)
        (by rw [cr]; exact hc)
      rw [neg_div] at eq
      rw [eq]
      refine (sm.hasSum.mul_right _).congr_fun fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [F0]; simp
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [F, Perron.f]
      rw [ofReal_div, ofReal_natCast, ← ofReal_natCast, Complex.div_cpow_ofReal_nonneg hx.le n0.le]
      ring)
  rw [line, ← mul_assoc]
  refine (H.mul_left (1 / (2 * π * I) * I)).congr_fun fun n => ?_
  simp only [F, Perron.J]
  rw [intervalIntegral.integral_const_mul]; ring

/-- `ψ₀(x) = ∑ Λ(n) δ(x/n)`. -/
lemma psiSum (hx : 2 ≤ x) : HasSum (fun n : ℕ => (Λ n : ℂ) * (Perron.δ (x / n) : ℂ)) (psi0 x) := by
  have x0 : 0 < x := by linarith
  have val (n : ℕ) (hn : 0 < n) : Perron.δ (x / n) =
      if (n : ℝ) < x then 1 else if (n : ℝ) = x then 1/2 else 0 := by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Perron.δ, one_lt_div n0, div_eq_one_iff_eq n0.ne', eq_comm (a := x)]
  have H : HasSum (fun n : ℕ => Λ n * Perron.δ (x / n)) (psi0 x) := by
    have e : psi0 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * Perron.δ (x / n) := by
      have t : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * Perron.δ (x / n) =
          Λ n - if n = ⌊x⌋₊ then (if (⌊x⌋₊ : ℝ) = x then Λ ⌊x⌋₊ / 2 else 0) else 0 := by
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have le : (n : ℝ) ≤ x := (Nat.le_floor_iff x0.le).mp h2
        rw [val n h1]
        rcases le.lt_or_eq with h | h
        · rw [ite_eq_left h]
          by_cases k : n = ⌊x⌋₊
          · rw [ite_eq_left k, ite_eq_right (by rw [← k]; exact h.ne)]; ring
          · rw [ite_eq_right k]; ring
        · have k : n = ⌊x⌋₊ := by rw [← h]; simp
          rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_left h, ite_eq_left k,
            ite_eq_left (by rw [← k]; exact h), ← k]; ring
      rw [Finset.sum_congr rfl t, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_Icc.mpr ⟨Nat.le_floor (by push_cast; linarith), le_rfl⟩), psi0]
    rw [e]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | h1
    · simp
    have gt : x < n := by
      refine not_le.mp fun h => hn (Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff x0.le).mpr h⟩)
    rw [val n h1, ite_eq_right gt.not_gt, ite_eq_right gt.ne', mul_zero]
  have := (Complex.hasSum_ofReal (f := fun n : ℕ => Λ n * Perron.δ (x / n))).mpr H
  simpa using this

/-- `(c-1)|ζ'(c)/ζ(c)|` is bounded for `1 < c ≤ 3`, because of the simple pole. -/
lemma nearPole : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, 1 < c → c ≤ 3 → ‖deriv ζ c / ζ c‖ ≤ K / (c - 1) := by
  have d := differentiable_riemannZeta₁
  have nz : ∀ c ∈ Icc (1 : ℝ) 3, riemannZeta₁ (c : ℂ) ≠ 0 := by
    intro c hc h
    rcases hc.1.eq_or_lt with k | k
    · rw [← k] at h; simp at h
    · have c1 : (c : ℂ) ≠ 1 := by exact_mod_cast k.ne'
      refine Symmetry.right (s := c) (by simpa using hc.1) c1 ?_
      rw [riemannZeta_eq_inv_sub_mul c1, h, mul_zero]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (f := fun c : ℝ => ((c : ℂ) - 1) * (deriv riemannZeta₁ c / riemannZeta₁ c) - 1) (by
      intro c hc
      have a := d.analyticAt (c : ℂ)
      have c1 : ContinuousAt (fun c : ℝ => riemannZeta₁ (c : ℂ)) c :=
        ContinuousAt.comp (g := riemannZeta₁) (f := ofReal) a.continuousAt
          continuous_ofReal.continuousAt
      have c2 : ContinuousAt (fun c : ℝ => deriv riemannZeta₁ (c : ℂ)) c :=
        ContinuousAt.comp (g := deriv riemannZeta₁) (f := ofReal) a.deriv.continuousAt
          continuous_ofReal.continuousAt
      exact (((continuous_ofReal.continuousAt.sub continuousAt_const).mul
        (c2.div c1 (nz c hc))).sub continuousAt_const).continuousWithinAt)
  refine ⟨K, (norm_nonneg _).trans (hK 1 (by simp)), fun c h1 h3 => ?_⟩
  have c1 : (c : ℂ) ≠ 1 := by exact_mod_cast h1.ne'
  have s := sub_ne_zero.mpr c1
  have z := nz c ⟨h1.le, h3⟩
  have k := hK c ⟨h1.le, h3⟩
  have e : ((c : ℂ) - 1) * (deriv riemannZeta₁ c / riemannZeta₁ c) - 1 =
      (c - 1) * (deriv ζ c / ζ c) := by
    have ev : ζ =ᶠ[𝓝 (c : ℂ)] fun s => (s - 1)⁻¹ * riemannZeta₁ s := by
      filter_upwards [isOpen_ne.mem_nhds c1] with s hs using riemannZeta_eq_inv_sub_mul hs
    have D := ((((hasDerivAt_id (c : ℂ)).sub_const 1).fun_inv s)).mul (d c).hasDerivAt
    have D' : HasDerivAt (fun s => (s - 1)⁻¹ * riemannZeta₁ s) _ (c : ℂ) := D
    rw [ev.deriv_eq, D'.deriv, ev.eq_of_nhds]
    simp only [id]
    field_simp
    ring
  rw [e, norm_mul] at k
  have n : ‖(c : ℂ) - 1‖ = c - 1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [n] at k
  rw [le_div_iff₀ (by linarith)]; linarith

/-- `|ln(x/n)| ≥ |x-n|/(2x)` for `n < 5x/4`. -/
lemma logLower {y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y < 5/4 * x) :
    |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  have a := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  have b := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [inv_div] at a
  rcases le_total y x with k | k
  · rw [abs_of_nonneg (by linarith)]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ a
    rw [div_le_iff₀ (by positivity)]
    have : (1 - y / x) * (2 * x) = 2 * (x - y) := by field_simp
    rw [this]; linarith
  · rw [abs_of_nonpos (by linarith)]
    refine le_trans ?_ (neg_le_abs _)
    have : Real.log (x / y) ≤ -(y - x) / y := by
      refine b.trans (le_of_eq ?_); field_simp; ring
    refine le_trans ?_ (neg_le_neg this)
    rw [show -(x - y) / (2 * x) = (y - x) / (2 * x) by ring,
      show -(-(y - x) / y) = (y - x) / y by ring]
    exact div_le_div_of_nonneg_left (by linarith) hy (by linarith)

/-- The term of the error with the index `n`. -/
def err (x T : ℝ) (n : ℕ) : ℝ := ‖Perron.J (ab x) T (x / n) - Perron.δ (x / n)‖

/-- The members with `n` far from `x`. -/
lemma farTerm (hx : 2 ≤ x) (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (h : (n : ℝ) ≤ 3/4 * x ∨ 5/4 * x ≤ n) :
    err x T n ≤ 5 * (x / n) ^ ab x / T := by
  have x0 : 0 < x := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l5 : (1/5 : ℝ) ≤ Real.log (5/4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5/4 by norm_num)
    norm_num at this ⊢; linarith
  have L : 1/5 ≤ |Real.log (x / n)| := by
    rcases h with h | h
    · refine l5.trans (le_trans (Real.log_le_log (by norm_num) ?_) (le_abs_self _))
      rw [le_div_iff₀ n0]; linarith
    · refine l5.trans (le_trans ?_ (neg_le_abs _))
      rw [← Real.log_inv, inv_div]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ x0]; linarith
  have ne : x / n ≠ 1 := fun k => by rw [k] at L; norm_num at L
  have P := (Perron.perron (by linarith [(abBounds hx).1] : 0 < ab x) hT).1 (x / n)
    (by positivity) ne
  refine P.trans ?_
  rw [mul_comm 5, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hT]
  nlinarith

/-- The members with `n` near `x`. -/
lemma nearTerm (hx : 2 ≤ x) (hT : 0 < T) {n : ℕ} (h1 : 3/4 * x < n) (h2 : (n : ℝ) < 5/4 * x)
    (h3 : (n : ℝ) ≠ x) : Λ n * err x T n ≤
      12 * Real.log x * min 1 (x / (T * |x - n|)) := by
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  have n0 : (0 : ℝ) < n := by linarith
  have hd : 0 < |x - n| := abs_pos.mpr (sub_ne_zero.mpr h3.symm)
  have ne : x / n ≠ 1 := fun k => h3 ((div_eq_one_iff_eq n0.ne').mp k).symm
  have P := (Perron.perron (by linarith [(abBounds hx).1] : 0 < ab x) hT).1 (x / n)
    (by positivity) ne
  have p3 : (x / n) ^ ab x ≤ 3 := by
    have b : x / n ≤ 4/3 := by rw [div_le_iff₀ n0]; linarith
    calc (x / n) ^ ab x ≤ (4/3 : ℝ) ^ ab x :=
          Real.rpow_le_rpow (by positivity) b (by linarith [(abBounds hx).1])
      _ ≤ (4/3 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [(abBounds hx).2])
      _ ≤ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have l2 : Λ n ≤ 2 * Real.log x := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rw [two_mul, ← Real.log_mul x0.ne' x0.ne']
    exact Real.log_le_log n0 (by nlinarith)
  have m : min 1 (1 / (T * |Real.log (x / n)|)) ≤ 2 * min 1 (x / (T * |x - n|)) := by
    have L := logLower x0 n0 h2
    rw [mul_min_of_nonneg _ _ zero_le_two]
    refine min_le_min (by norm_num) ?_
    calc 1 / (T * |Real.log (x / n)|) ≤ 1 / (T * (|x - n| / (2 * x))) := by gcongr
      _ = _ := by field_simp
  have mn : 0 ≤ min 1 (x / (T * |x - n|)) := le_min zero_le_one (by positivity)
  calc _ ≤ (2 * Real.log x) * (3 * (2 * min 1 (x / (T * |x - n|)))) := by
        refine mul_le_mul l2 (P.trans ?_) (norm_nonneg _) (by linarith)
        exact mul_le_mul p3 m (le_min zero_le_one (by positivity)) (by norm_num)
    _ = _ := by ring

/-- The nearest integer on each side has the distance at least `⟨x⟩` if it is a prime power, and
the integer that is `k` steps further has the distance at least `k`. -/
lemma nearSum (hx : 2 ≤ x) (hT : 0 < T) :
    ∑ n ∈ (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n : ℕ => 3/4 * x < n ∧ (n : ℝ) < 5/4 * x ∧
      (n : ℝ) ≠ x), Λ n * err x T n ≤
      24 * Real.log x * min 1 (x / (T * gap x)) + 72 * (x * Real.log x ^ 2 / T) := by
  classical
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  have gp := gapPos x
  let N := (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n : ℕ => 3/4 * x < n ∧ (n : ℝ) < 5/4 * x ∧
      (n : ℝ) ≠ x)
  let g := fun n : ℕ => if n ∈ N then Λ n * err x T n else 0
  have g0 (n : ℕ) : 0 ≤ g n := by
    simp only [g]; split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)
    · exact le_rfl
  have mg : 0 ≤ min 1 (x / (T * gap x)) := le_min zero_le_one (by positivity)
  have first (n : ℕ) : g n ≤ 12 * Real.log x * min 1 (x / (T * gap x)) := by
    by_cases hn : n ∈ N
    · simp only [g, ite_eq_left hn]
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hn
      by_cases pp : IsPrimePow n
      · refine (nearTerm hx hT h1 h2 h3).trans ?_
        have := gapLe pp h3
        gcongr
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp, zero_mul]; positivity
    · simp only [g, ite_eq_right hn]; positivity
  have further (n k : ℕ) (hk : 0 < k) (h : (k : ℝ) ≤ |x - n|) :
      g n ≤ 12 * Real.log x * (x / T) * (1 / k) := by
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    by_cases hn : n ∈ N
    · simp only [g, ite_eq_left hn]
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hn
      refine (nearTerm hx hT h1 h2 h3).trans ?_
      rw [mul_assoc (12 * Real.log x)]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by linarith)
      rw [div_mul_div_comm, mul_one]
      gcongr
    · simp only [g, ite_eq_right hn]; positivity
  let a := ⌊x⌋₊ + 1
  let b := ⌈x⌉₊ - 1
  let K := Finset.Icc 1 ⌊x⌋₊
  have ax : x < a := by simp only [a]; push_cast; exact Nat.lt_floor_add_one x
  have c1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr x0
  have bx : (b : ℝ) < x := by
    have := Nat.ceil_lt_add_one x0.le
    simp only [b]; rw [Nat.cast_sub c1]; push_cast; linarith
  have cover : N ⊆ ({a} ∪ {b}) ∪ (K.image (fun k => a + k) ∪ K.image fun k => b - k) := by
    intro n hn
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, K, Finset.mem_Icc]
    rcases lt_or_gt_of_ne h3 with h | h
    · have nb : n ≤ b := by
        have := Nat.lt_ceil.mpr h
        simp only [b]; omega
      rcases nb.eq_or_lt with e | e
      · exact .inl (.inr e)
      · refine .inr (.inr ⟨b - n, ⟨by omega, Nat.le_floor ?_⟩, by omega⟩)
        rw [Nat.cast_sub nb]; linarith
    · have na : a ≤ n := (Nat.floor_lt x0.le).mpr h
      rcases na.eq_or_lt with e | e
      · exact .inl (.inl e.symm)
      · refine .inr (.inl ⟨n - a, ⟨by omega, Nat.le_floor ?_⟩, by omega⟩)
        rw [Nat.cast_sub na]; linarith
  have harm : ∑ k ∈ K, (1 : ℝ) / k ≤ 3 * Real.log x := by
    have h := harmonic_le_one_add_log ⌊x⌋₊
    have e : ∑ k ∈ K, (1 : ℝ) / k = (harmonic ⌊x⌋₊ : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [K]
    have : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log
      (by exact_mod_cast Nat.floor_pos.mpr (by linarith)) (Nat.floor_le x0.le)
    rw [e]; linarith
  have B : ∀ (φ : ℕ → ℕ), (∀ k ∈ K, (φ k ∈ N) → (k : ℝ) ≤ |x - φ k|) →
      ∑ n ∈ K.image φ, g n ≤ 36 * (x * Real.log x ^ 2 / T) := by
    intro φ hφ
    have im : ∑ n ∈ K.image φ, g n ≤ ∑ k ∈ K, g (φ k) :=
      Finset.sum_image_le_of_nonneg fun n _ => g0 n
    refine im.trans ?_
    calc ∑ k ∈ K, g (φ k) ≤ ∑ k ∈ K, 12 * Real.log x * (x / T) * (1 / k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases h : φ k ∈ N
          · exact further _ k (Finset.mem_Icc.mp hk).1 (hφ k hk h)
          · simp only [g, ite_eq_right h]; positivity
      _ ≤ 12 * Real.log x * (x / T) * (3 * Real.log x) := by
          rw [← Finset.mul_sum]; gcongr
      _ = _ := by ring
  have B1 := B (fun k => a + k) fun k _ _ => by
    rw [abs_sub_comm]; push_cast
    exact le_trans (by linarith) (le_abs_self _)
  have B2 := B (fun k => b - k) fun k _ hN => by
    obtain ⟨-, h1, -, -⟩ := Finset.mem_filter.mp hN
    have kb : k ≤ b := by
      by_contra h
      rw [show b - k = 0 by omega] at h1
      push_cast at h1; linarith
    rw [Nat.cast_sub kb]
    exact le_trans (by linarith) (le_abs_self _)
  have e : ∑ n ∈ N, Λ n * err x T n = ∑ n ∈ N, g n :=
    Finset.sum_congr rfl fun n hn => by simp only [g, ite_eq_left hn]
  change ∑ n ∈ N, _ ≤ _
  rw [e]
  have un (A B : Finset ℕ) : ∑ n ∈ A ∪ B, g n ≤ ∑ n ∈ A, g n + ∑ n ∈ B, g n := by
    rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg fun n (_ : n ∈ A ∩ B) => g0 n]
  refine (Finset.sum_le_sum_of_subset_of_nonneg cover fun n _ _ => g0 n).trans ?_
  have u1 := un ({a} ∪ {b}) (K.image (fun k => a + k) ∪ K.image fun k => b - k)
  have u2 := un {a} {b}
  have u3 := un (K.image fun k => a + k) (K.image fun k => b - k)
  rw [Finset.sum_singleton, Finset.sum_singleton] at u2
  linarith [first a, first b]

/-- Step 1. -/
theorem sumStep : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 0 < T →
    ‖(psi0 x : ℂ) - line x (ab x) T‖ ≤
      C * (x * Real.log x ^ 2 / T + Real.log x * min 1 (x / (T * gap x))) := by
  classical
  obtain ⟨K, K0, hK⟩ := nearPole
  refine ⟨72 + 5 * Real.exp 1 * (3/2 * K) + 4, by positivity, fun x T hx hT => ?_⟩
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  obtain ⟨c1, c2⟩ := abBounds hx
  have gp := gapPos x
  have H := (psiSum hx).sub (exchange (T := T) x0 c1)
  let N := (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n : ℕ => 3/4 * x < n ∧ (n : ℝ) < 5/4 * x ∧
      (n : ℝ) ≠ x)
  let far := fun n : ℕ => Λ n / (n : ℝ) ^ ab x * (5 * x ^ ab x / T)
  let near := fun n : ℕ => if n ∈ N then Λ n * err x T n else 0
  let same := fun n : ℕ => if n = ⌊x⌋₊ then 5/2 * Real.log x / T else 0
  have far0 (n : ℕ) : 0 ≤ far n := by
    have : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    positivity
  have near0 (n : ℕ) : 0 ≤ near n := by
    simp only [near]; split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)
    · exact le_rfl
  have same0 (n : ℕ) : 0 ≤ same n := by
    simp only [same]; split_ifs <;> positivity
  have bound (n : ℕ) : ‖(Λ n : ℂ) * (Perron.δ (x / n) : ℂ) - Λ n * Perron.J (ab x) T (x / n)‖ ≤
      far n + near n + same n := by
    have e : ‖(Λ n : ℂ) * (Perron.δ (x / n) : ℂ) - Λ n * Perron.J (ab x) T (x / n)‖ =
        Λ n * err x T n := by
      rw [← mul_sub, norm_mul, norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_sub_rev]; rfl
    rw [e]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ArithmeticFunction.map_zero, zero_mul]
      linarith [far0 0, near0 0, same0 0]
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases f : (n : ℝ) ≤ 3/4 * x ∨ 5/4 * x ≤ n
    · have : Λ n * err x T n ≤ far n := by
        refine (mul_le_mul_of_nonneg_left (farTerm hx hT hn f)
          ArithmeticFunction.vonMangoldt_nonneg).trans (le_of_eq ?_)
        simp only [far]; rw [Real.div_rpow x0.le n0.le]; ring
      linarith [near0 n, same0 n]
    · push Not at f
      by_cases s : (n : ℝ) = x
      · have nf : n = ⌊x⌋₊ := by rw [← s]; simp
        have : Λ n * err x T n ≤ same n := by
          simp only [same, ite_eq_left nf]
          have one : x / n = 1 := by rw [s]; exact div_self x0.ne'
          have P := (Perron.perron (by linarith : 0 < ab x) hT).2
          have d1 : (Perron.δ 1 : ℂ) = 1/2 := by simp [Perron.δ]
          have l : Λ n ≤ Real.log x := by
            rw [← s]; exact ArithmeticFunction.vonMangoldt_le_log
          rw [err, one, d1]
          calc _ ≤ Real.log x * (ab x / T) := by gcongr
            _ ≤ Real.log x * (5/2 / T) := by gcongr
            _ = _ := by ring
        linarith [near0 n, far0 n]
      · have mN : n ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
          (Nat.le_floor (by linarith))), f.1, f.2, s⟩
        have : Λ n * err x T n = near n := by simp only [near, ite_eq_left mN]
        linarith [far0 n, same0 n]
  -- the three sums
  have S1 : HasSum far (‖deriv ζ (ab x) / ζ (ab x)‖ * (5 * x ^ ab x / T)) := by
    have C := (AnalyticPrimes.Zeta.certificate (s := (ab x : ℝ)) (by simpa using c1)).2.2.2.2.2
    have h : HasSum (fun n : ℕ => ((Λ n / (n : ℝ) ^ ab x : ℝ) : ℂ))
        (-deriv ζ (ab x) / ζ (ab x)) := by
      rw [C.2]
      refine C.1.hasSum.congr_fun fun n => ?_
      rw [ofReal_div, ofReal_cpow n.cast_nonneg]; push_cast; rfl
    obtain ⟨S, hS⟩ := (Complex.summable_ofReal.mp h.summable)
    have e := h.unique (Complex.hasSum_ofReal.mpr hS)
    have Sn : 0 ≤ S := hS.nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (by positivity)
    have : ‖deriv ζ (ab x) / ζ (ab x)‖ = S := by
      rw [← norm_neg, ← neg_div, e, norm_real, Real.norm_of_nonneg Sn]
    rw [this]; exact hS.mul_right _
  have S2 : HasSum near (∑ n ∈ N, Λ n * err x T n) := by
    have : HasSum near (∑ n ∈ N, near n) := hasSum_sum_of_ne_finset_zero fun n hn => by
      simp only [near, ite_eq_right hn]
    rwa [Finset.sum_congr rfl fun n hn => show near n = Λ n * err x T n by
      simp only [near, ite_eq_left hn]] at this
  have S3 : HasSum same (5/2 * Real.log x / T) := hasSum_ite_eq ⌊x⌋₊ _
  have total := H.tsum_eq ▸ tsum_of_norm_bounded ((S1.add S2).add S3) bound
  refine total.trans ?_
  have p1 : ‖deriv ζ (ab x) / ζ (ab x)‖ ≤ K * Real.log x := by
    refine (hK (ab x) c1 (by linarith)).trans (le_of_eq ?_)
    unfold ab; rw [add_sub_cancel_left]; field_simp
  have p2 := nearSum hx hT
  have l1 : Real.log x ≤ 3/2 * Real.log x ^ 2 := by nlinarith
  have q0 : 0 ≤ x * Real.log x ^ 2 / T := by positivity
  have q1 : ‖deriv ζ (ab x) / ζ (ab x)‖ * (5 * x ^ ab x / T) ≤
      5 * Real.exp 1 * (3/2 * K) * (x * Real.log x ^ 2 / T) := by
    rw [abPow hx]
    calc _ ≤ K * (3/2 * Real.log x ^ 2) * (5 * (Real.exp 1 * x) / T) := by
          gcongr; exact p1.trans (by gcongr)
      _ = _ := by ring
  have q2 : 5/2 * Real.log x / T ≤ 4 * (x * Real.log x ^ 2 / T) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hT.le
    have : 2 * Real.log x ^ 2 ≤ x * Real.log x ^ 2 := by gcongr
    linarith
  have m0 : 0 ≤ Real.log x * min 1 (x / (T * gap x)) :=
    mul_nonneg (by linarith) (le_min zero_le_one (by positivity))
  have q3 : 24 * Real.log x * min 1 (x / (T * gap x)) =
    24 * (Real.log x * min 1 (x / (T * gap x))) := by ring
  rw [q3] at p2
  have z : 0 ≤ 5 * Real.exp 1 * (3/2 * K) := by positivity
  have z' := mul_nonneg z m0
  calc _ ≤ 5 * Real.exp 1 * (3/2 * K) * (x * Real.log x ^ 2 / T) +
        (24 * (Real.log x * min 1 (x / (T * gap x))) + 72 * (x * Real.log x ^ 2 / T)) +
        4 * (x * Real.log x ^ 2 / T) := add_le_add (add_le_add q1 p2) q2
    _ ≤ _ := by linarith

end Arche.Lessons.ExplicitFormula.FormulaSum
