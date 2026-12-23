import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.QuadraticDiscriminant
import Arche.Lessons.SieveMethods.Shared

namespace Arche.Lessons.SieveMethods.LargeDifferentiation
open Finset MeasureTheory intervalIntegral
open Arche.Lessons.SieveMethods.Shared

/-- Step 1 on the right side. In the mean of `f α = f β - ∫ f'` over `α ≤ β ≤ α + h` the derivative
at `t` gets the weight `1 - (t - α) / h`, which is at most 1. -/
lemma rightSide {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (α : ℝ)
    {h : ℝ} (hh : 0 < h) :
    ‖f α‖ ≤ 1 / h * (∫ t in α..α+h, ‖f t‖) + ∫ t in α..α+h, ‖f' t‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hw : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((1 - (t - α) / h : ℝ) : ℂ)) ((-(1/h) : ℝ) : ℂ) t := by
    intro t
    have : HasDerivAt (fun t : ℝ => 1 - (t - α) / h) (-(1/h)) t := by
      simpa using (((hasDerivAt_id t).sub_const α).div_const h).const_sub 1
    exact this.ofReal_comp
  have key := integral_eq_sub_of_hasDerivAt (a := α) (b := α + h)
    (fun t _ => (hw t).mul (hf t)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e1 : f α = ((1/h : ℝ) : ℂ) * (∫ t in α..α+h, f t) -
      ∫ t in α..α+h, ((1 - (t - α) / h : ℝ) : ℂ) * f' t := by
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at key
    have : (α + h - α) / h = 1 := by field_simp; ring
    simp only [Pi.mul_apply, this, sub_self, Complex.ofReal_zero, zero_mul, zero_div, sub_zero,
      Complex.ofReal_one, one_mul, zero_sub] at key
    push_cast at key ⊢
    linear_combination key
  have hle : α ≤ α + h := by linarith
  rw [e1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hle) (by positivity)
  · refine (intervalIntegral.norm_integral_le_integral_norm hle).trans (integral_mono_on hle
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_)
    rw [norm_mul, Complex.norm_real]
    have h1 : 0 ≤ (t - α) / h := div_nonneg (by linarith [ht.1]) hh.le
    have h2 : (t - α) / h ≤ 1 := (div_le_one hh).mpr (by linarith [ht.2])
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (by linarith)]; linarith only [h1]

/-- nt.sieves.large.proof-by-differentiation, step 1: half of the sum of the bounds for both
sides. -/
theorem oneInterval {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖f α‖ ≤ 1 / δ * (∫ t in α-δ/2..α+δ/2, ‖f t‖) + 1 / 2 * ∫ t in α-δ/2..α+δ/2, ‖f' t‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have r := rightSide hf hc α (half_pos hδ)
  have l := rightSide (f := fun t => f (-t)) (f' := fun t => -f' (-t))
    (fun t => by simpa [Function.comp_def] using (hf (-t)).scomp t (hasDerivAt_neg t)) (by fun_prop) (-α) (half_pos hδ)
  simp only [norm_neg, neg_neg] at l
  rw [integral_comp_neg (fun t => ‖f t‖), integral_comp_neg (fun t => ‖f' t‖), neg_neg,
    show -(-α + δ/2) = α - δ/2 by ring] at l
  have i1 := integral_add_adjacent_intervals (a := α-δ/2) (b := α) (c := α+δ/2) (μ := volume)
    (f := fun t => ‖f t‖) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have i2 := integral_add_adjacent_intervals (a := α-δ/2) (b := α) (c := α+δ/2) (μ := volume)
    (f := fun t => ‖f' t‖) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← i1, ← i2]
  have e1 : 1 / (δ/2) = 2 * (1/δ) := by field_simp
  rw [e1] at l r
  linarith

/-- Modulo 1 the intervals of length `δ` around the points overlap at most at their ends. -/
lemma overlap {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : Separated s α δ) {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (hp : ∀ t, g (t + 1) = g t) :
    ∑ r ∈ s, ∫ t in α r-δ/2..α r+δ/2, g t ≤ ∫ t in (0:ℝ)..1, g t := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · rw [sum_empty]; exact integral_nonneg zero_le_one fun t _ => h0 t
  have hper : Function.Periodic g 1 := hp
  -- representatives of the points in the period that begins at `α o`
  let β : ι → ℝ := fun r => α r - ⌊α r - α o⌋
  have hβ : ∀ r, α o ≤ β r ∧ β r < α o + 1 := fun r =>
    ⟨by have := Int.floor_le (α r - α o); simp only [β]; linarith,
     by have := Int.lt_floor_add_one (α r - α o); simp only [β]; linarith⟩
  have hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → ∀ k : ℤ, δ ≤ |β r - β t - k| := by
    intro r hr t ht hrt k
    refine (hs r hr t ht hrt).trans ((round_le _ (⌊α r - α o⌋ - ⌊α t - α o⌋ + k)).trans (le_of_eq ?_))
    congr 1; simp only [β]; push_cast; ring
  have hβo : β o = α o := by simp [β]
  have hin : ∀ r ∈ s, Set.Ioc (β r-δ/2) (β r+δ/2) ⊆ Set.Ioc (α o-δ/2) (α o-δ/2+1) := by
    intro r hr t ht
    by_cases hro : r = o
    · subst hro; rw [hβo] at ht; exact ⟨ht.1, by linarith [ht.2]⟩
    · have a := hsep r hr o ho hro 0
      have b := hsep r hr o ho hro 1
      obtain ⟨c, d⟩ := hβ r
      rw [hβo] at a b
      push_cast at a b
      rw [abs_of_nonneg (by linarith)] at a
      rw [abs_of_nonpos (by linarith)] at b
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdis : Set.Pairwise (s : Set ι)
      (Function.onFun Disjoint fun r => Set.Ioc (β r-δ/2) (β r+δ/2)) := by
    intro r hr t ht hrt
    refine Set.disjoint_left.mpr fun u hu hv => ?_
    have a := hsep r hr t ht hrt 0
    push_cast at a
    have : |β r - β t - 0| < δ := by
      rw [abs_lt]; exact ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
    linarith
  have hshift : ∀ r, ∫ t in α r-δ/2..α r+δ/2, g t = ∫ t in Set.Ioc (β r-δ/2) (β r+δ/2), g t := by
    intro r
    rw [← integral_of_le (by linarith)]
    have : ∀ t, g (t + ⌊α r - α o⌋) = g t := fun t => by
      simpa using hper.int_mul ⌊α r - α o⌋ t
    rw [eq_comm, ← integral_congr (g := g) (fun t _ => this t), integral_comp_add_right]
    congr 1 <;> simp only [β] <;> ring
  rw [sum_congr rfl fun r _ => hshift r, ← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc)
    hdis fun r _ => (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self]
  have hfull : ∫ t in (0:ℝ)..1, g t = ∫ t in Set.Ioc (α o-δ/2) (α o-δ/2+1), g t := by
    rw [← integral_of_le (by linarith)]
    simpa using hper.intervalIntegral_add_eq 0 (α o - δ/2)
  rw [hfull]
  exact setIntegral_mono_set ((hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall (Set.iUnion₂_subset hin))

/-- Parseval's identity for a trigonometric sum with integers shifted by `m`. -/
lemma parseval (s : Finset ℤ) (b : ℤ → ℂ) (m : ℝ) :
    ∫ t in (0:ℝ)..1, ‖∑ n ∈ s, b n * e ((n - m) * t)‖ ^ 2 = ∑ n ∈ s, ‖b n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_ofReal]
  simp_rw [norm_sq_sum]
  rw [integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  have : ∀ j ∈ s, ∫ t in (0:ℝ)..1, b i * (starRingEnd ℂ) (b j) * e ((i - m) * t - (j - m) * t) =
      if i = j then b i * (starRingEnd ℂ) (b j) else 0 := by
    intro j _
    have h : ∀ t : ℝ, e ((i - m) * t - (j - m) * t) = e ((i - j : ℤ) * t) := fun t => by
      congr 1; push_cast; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_e]
    simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hi, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- The inequality of Cauchy and Schwarz for integrals. -/
lemma cauchySchwarz {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0:ℝ)..1, f t * g t ≤
      √(∫ t in (0:ℝ)..1, f t ^ 2) * √(∫ t in (0:ℝ)..1, g t ^ 2) := by
  have h : ∀ x : ℝ, 0 ≤ (∫ t in (0:ℝ)..1, f t ^ 2) * (x * x) +
      (2 * ∫ t in (0:ℝ)..1, f t * g t) * x + ∫ t in (0:ℝ)..1, g t ^ 2 := by
    intro x
    have h1 : 0 ≤ ∫ t in (0:ℝ)..1, (x * f t + g t) ^ 2 :=
      integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have h2 : ∀ t, (x * f t + g t) ^ 2 = x * x * f t ^ 2 + 2 * x * (f t * g t) + g t ^ 2 :=
      fun t => by ring
    simp_rw [h2] at h1
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have d := discrim_le_zero h
  rw [discrim] at d
  rw [← Real.sqrt_mul (integral_nonneg zero_le_one fun t _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- nt.sieves.large.proof-by-differentiation. The large sieve inequality with the factor
`π N + δ⁻¹`, so with the absolute constant `c = π`. -/
theorem large {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hs : Separated s α δ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) (a : ℤ → ℂ) :
    ∑ r ∈ s, ‖trig M N a (α r)‖ ^ 2 ≤ (Real.pi * N + δ⁻¹) * ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 ∧
    ∑ r ∈ s, ‖trig M N a (α r)‖ ^ 2 ≤
      Real.pi * (N + δ⁻¹) * ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 := by
  set A := ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have main : ∑ r ∈ s, ‖trig M N a (α r)‖ ^ 2 ≤ (Real.pi * N + δ⁻¹) * A := by
    -- shift the frequencies to the interval from `-N/2` to `N/2`
    let m : ℝ := M + (N + 1) / 2
    let T : ℝ → ℂ := fun t => ∑ n ∈ Ioc M (M+N), a n * e ((n - m) * t)
    let b : ℤ → ℂ := fun n => a n * ((2 * Real.pi * (n - m) : ℝ) * Complex.I)
    let T' : ℝ → ℂ := fun t => ∑ n ∈ Ioc M (M+N), b n * e ((n - m) * t)
    have hTS : ∀ t, T t = trig M N a t * e (-m * t) := fun t => by
      simp only [T, trig, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← e_add]; congr 2; ring
    have hnorm : ∀ t, ‖T t‖ = ‖trig M N a t‖ := fun t => by rw [hTS, norm_mul, norm_e, mul_one]
    have hT : ∀ t, HasDerivAt T (T' t) t := fun t => by
      have := HasDerivAt.fun_sum (u := Ioc M (M+N)) fun n _ =>
        (hasDerivAt_e (n - m) t).const_mul (a n)
      refine this.congr_deriv (sum_congr rfl fun n _ => ?_)
      simp only [b]; ring
    have hTc : Continuous T := by fun_prop
    have hTc' : Continuous T' := by fun_prop
    have hper : ∀ c : ℤ → ℂ, ∀ t, ‖∑ n ∈ Ioc M (M+N), c n * e ((n - m) * (t + 1))‖ =
        ‖∑ n ∈ Ioc M (M+N), c n * e ((n - m) * t)‖ := by
      intro c t
      have : ∑ n ∈ Ioc M (M+N), c n * e ((n - m) * (t + 1)) =
          (∑ n ∈ Ioc M (M+N), c n * e ((n - m) * t)) * e (-m) := by
        rw [sum_mul]
        refine sum_congr rfl fun n _ => ?_
        rw [show ((n:ℝ) - m) * (t + 1) = ((n - m) * t + -m) + n by ring, e_add_int, e_add, mul_assoc]
      rw [this, norm_mul, norm_e, mul_one]
    -- step 1 for the square
    have h1 : ∀ r ∈ s, ‖trig M N a (α r)‖ ^ 2 ≤ 1 / δ * (∫ t in α r-δ/2..α r+δ/2, ‖T t‖ ^ 2) +
        ∫ t in α r-δ/2..α r+δ/2, ‖T t‖ * ‖T' t‖ := by
      intro r _
      have := oneInterval (f := fun t => T t ^ 2) (f' := fun t => 2 * T t * T' t)
        (fun t => by simpa using (hT t).fun_pow 2) (by fun_prop) (α r) hδ
      simp only [norm_pow, norm_mul, Complex.norm_ofNat] at this
      rw [hnorm] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr fun t _ => by ring
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have o1 := overlap s α hδ (by linarith) hs (g := fun t => ‖T t‖ ^ 2) (by fun_prop)
      (fun t => by positivity) (fun t => by simp only [T, hper a t])
    have o2 := overlap s α hδ (by linarith) hs (g := fun t => ‖T t‖ * ‖T' t‖) (by fun_prop)
      (fun t => by positivity) (fun t => by simp only [T, T', hper a t, hper b t])
    have p1 : ∫ t in (0:ℝ)..1, ‖T t‖ ^ 2 = A := parseval _ a m
    have p2 : ∫ t in (0:ℝ)..1, ‖T' t‖ ^ 2 ≤ (Real.pi * N) ^ 2 * A := by
      refine (parseval _ b m).le.trans ?_
      rw [hA, mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨n1, n2⟩ := mem_Ioc.mp hn
      have n1' : (M:ℝ) + 1 ≤ n := by exact_mod_cast n1
      have n2' : (n:ℝ) ≤ M + N := by exact_mod_cast n2
      simp only [b]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_eq_abs, sq_abs]
      refine sq_le_sq' ?_ ?_ <;> simp only [m] <;> nlinarith [Real.pi_pos]
    have cs := cauchySchwarz (f := fun t => ‖T t‖) (g := fun t => ‖T' t‖) (by fun_prop) (by fun_prop)
    rw [p1] at cs o1
    have : √A * √(∫ t in (0:ℝ)..1, ‖T' t‖ ^ 2) ≤ Real.pi * N * A := by
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt p2) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [mul_left_comm, Real.mul_self_sqrt hA0]
    have := mul_le_mul_of_nonneg_left o1 (by positivity : 0 ≤ 1/δ)
    rw [one_div] at this ⊢
    linarith
  refine ⟨main, main.trans (mul_le_mul_of_nonneg_right ?_ hA0)⟩
  have : 0 ≤ δ⁻¹ := by positivity
  nlinarith [Real.two_le_pi]

end Arche.Lessons.SieveMethods.LargeDifferentiation
