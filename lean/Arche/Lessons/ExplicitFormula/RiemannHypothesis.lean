import Mathlib
import Arche.Lessons.ExplicitFormula.Formula
import Arche.Lessons.ExplicitFormula.PartialSums

/-! The Riemann hypothesis as a statement on primes. Steps 2 and 3 of the proof are in
`PartialSums.lean`. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real Chebyshev ArithmeticFunction.vonMangoldt
noncomputable section
namespace Arche.Lessons.ExplicitFormula.RiemannHypothesis
open Symmetry Zeros PartialSums
local notation "ζ" => riemannZeta

variable {x : ℝ}

/-- The sum of `1/|ρ|` over the zeros on the critical line up to the height `x`. -/
lemma inverseSum (h : ∀ ρ ∈ strip, ρ.re = 1/2) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 10 ≤ x →
    ∑ ρ ∈ box x, (ord ρ : ℝ) / ‖ρ‖ ≤ C * Real.log x ^ 2 := by
  classical
  obtain ⟨C, C0, hA, -, -⟩ := zerosControl
  refine ⟨24 * C, by positivity, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have L1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le x0]; linarith [Real.exp_one_lt_d9]
  let N := ⌊x⌋₊ + 1
  have Nx : (N : ℝ) ≤ x + 1 := by
    simp only [N]; push_cast; linarith [Nat.floor_le x0.le]
  have l : Real.log (x + 2) ≤ 2 * Real.log x := by
    rw [two_mul, ← Real.log_mul x0.ne' x0.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  have maps : ∀ ρ ∈ box x, ⌊|ρ.im|⌋₊ ∈ Finset.range N := fun ρ hρ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (memBox.mp hρ).2))
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  have one (j : ℕ) (hj : j ∈ Finset.range N) :
      ∑ ρ ∈ (box x).filter (fun ρ => ⌊|ρ.im|⌋₊ = j), (ord ρ : ℝ) / ‖ρ‖ ≤
        8 * C * Real.log x * ((j : ℝ) + 1)⁻¹ := by
    have jx : (j : ℝ) ≤ x := by
      have : j ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le x0.le)
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have fl {ρ : ℂ} (h : ⌊|ρ.im|⌋₊ = j) : (j : ℝ) ≤ |ρ.im| ∧ |ρ.im| < j + 1 := by
      rw [← h]; exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    have size {ρ : ℂ} (h1 : ρ ∈ strip) (h2 : ⌊|ρ.im|⌋₊ = j) : ((j : ℝ) + 1) / 2 ≤ ‖ρ‖ := by
      have a := (fl h2).1.trans (abs_im_le_norm ρ)
      have b := (le_abs_self _).trans (abs_re_le_norm ρ)
      rw [h ρ h1] at b
      rcases Nat.eq_zero_or_pos j with k | k
      · rw [k]; norm_num; linarith
      · have : (1 : ℝ) ≤ j := by exact_mod_cast k
        linarith
    have cov : (box x).filter (fun ρ => ⌊|ρ.im|⌋₊ = j) ⊆ near j ∪ near (-j) := fun ρ hρ => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨a, b⟩ := fl h2
      rw [Finset.mem_union, memNear, memNear]
      rcases le_total 0 ρ.im with k | k
      · rw [abs_of_nonneg k] at a b
        exact .inl ⟨(memBox.mp h1).1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [abs_of_nonpos k] at a b
        exact .inr ⟨(memBox.mp h1).1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have num : ∑ ρ ∈ (box x).filter (fun ρ => ⌊|ρ.im|⌋₊ = j), (ord ρ : ℝ) ≤
        4 * C * Real.log x := by
      have a := hA j
      have b := hA (-j)
      rw [abs_neg] at b
      rw [abs_of_nonneg j0] at a b
      have u : ∑ ρ ∈ near j ∪ near (-j), (ord ρ : ℝ) ≤
          ∑ ρ ∈ near j, (ord ρ : ℝ) + ∑ ρ ∈ near (-j), (ord ρ : ℝ) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have v := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => (ord ρ : ℝ)) cov
        (fun _ _ _ => Nat.cast_nonneg _)
      have l' : Real.log ((j : ℝ) + 2) ≤ 2 * Real.log x :=
        (Real.log_le_log (by linarith) (by linarith)).trans l
      have w := mul_le_mul_of_nonneg_left l' C0.le
      linarith
    calc _ ≤ ∑ ρ ∈ (box x).filter (fun ρ => ⌊|ρ.im|⌋₊ = j),
          (ord ρ : ℝ) * (2 * ((j : ℝ) + 1)⁻¹) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
          have s := size (memBox.mp h1).1 h2
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have := inv_anti₀ (by positivity) s
          rwa [inv_div, div_eq_mul_inv] at this
      _ ≤ 4 * C * Real.log x * (2 * ((j : ℝ) + 1)⁻¹) := by
          rw [← Finset.sum_mul]; gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum]
  have H : ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ ≤ 3 * Real.log x := by
    have := harmonic_le_one_add_log N
    rw [harmonic] at this
    push_cast at this
    have N1 : (1 : ℝ) ≤ N := by simp [N]
    have : Real.log N ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans l
    linarith
  calc _ ≤ 8 * C * Real.log x * (3 * Real.log x) := by gcongr
    _ = _ := by ring

/-- `ψ₀` differs from `ψ` by at most `ln x`. -/
lemma psiZero (hx : 2 ≤ x) : |ψ x - FormulaSum.psi0 x| ≤ Real.log x := by
  have x0 : 0 ≤ x := by linarith
  have e : ψ x - FormulaSum.psi0 x = if (⌊x⌋₊ : ℝ) = x then Λ ⌊x⌋₊ / 2 else 0 := by
    rw [FormulaSum.psi0, Chebyshev.psi]
    have : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext; simp [Nat.succ_le_iff]
    rw [this]; ring
  have l := PartialSums.logPos hx
  rw [e]
  split_ifs with h
  · have a : (0 : ℝ) ≤ Λ ⌊x⌋₊ := ArithmeticFunction.vonMangoldt_nonneg
    have b : Λ ⌊x⌋₊ ≤ Real.log ⌊x⌋₊ := ArithmeticFunction.vonMangoldt_le_log
    rw [h] at b
    rw [abs_of_nonneg (by positivity)]; linarith
  · simp; linarith

/-- Step 1. -/
theorem zerosToPsi (h : ∀ ρ ∈ strip, ρ.re = 1/2) :
    ∃ C : ℝ, ∀ x, 2 ≤ x → |ψ x - x| ≤ C * √x * Real.log x ^ 2 := by
  obtain ⟨C, C0, hC⟩ := inverseSum h
  obtain ⟨D, D0, hD⟩ := Formula.formula.1
  let K := 5 * D + C + 4
  let M := (ψ 10 + 10) * 4
  have p10 := Chebyshev.psi_nonneg 10
  refine ⟨K + M, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have s1 := sqrtBig hx
  have l := PartialSums.logPos hx
  rcases le_total x 10 with k | k
  · have a : |ψ x - x| ≤ ψ 10 + 10 := by
      have := Chebyshev.psi_mono k
      have := Chebyshev.psi_nonneg x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have b : 1/4 ≤ √x * Real.log x ^ 2 := by nlinarith
    have : M * (1/4) ≤ M * (√x * Real.log x ^ 2) := by gcongr
    have : 0 ≤ K * (√x * Real.log x ^ 2) := by positivity
    simp only [M] at *
    linarith
  have L1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le x0]; linarith [Real.exp_one_lt_d9]
  have E := hD x x hx k
  have m : Real.log x * min 1 (x / (x * FormulaSum.gap x)) ≤ Real.log x :=
    mul_le_of_le_one_right (by linarith) (min_le_left _ _)
  have q : x * Real.log (x * x) ^ 2 / x = 4 * Real.log x ^ 2 := by
    rw [Real.log_mul x0.ne' x0.ne']; field_simp; ring
  rw [q] at E
  have S : ‖∑ ρ ∈ box x, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤ √x * (C * Real.log x ^ 2) := by
    refine (norm_sum_le_of_le (n := fun ρ => √x * ((ord ρ : ℝ) / ‖ρ‖)) _ fun ρ hρ => ?_).trans ?_
    · rw [norm_mul, norm_div, Complex.norm_natCast, norm_cpow_eq_rpow_re_of_pos x0,
        h ρ (memBox.mp hρ).1, ← Real.sqrt_eq_rpow]
      exact le_of_eq (by ring)
    · rw [← Finset.mul_sum]; gcongr; exact hC x k
  have c1 : ‖((Real.log (2 * π) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])),
      Real.log_le_iff_le_exp (by positivity)]
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]
  have c2 : ‖((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
    have a : 1 / x ^ 2 ≤ 1/2 := one_div_le_one_div_of_le two_pos (by nlinarith)
    have b : 0 ≤ 1 / x ^ 2 := by positivity
    have c := Real.log_nonpos (by linarith : 0 ≤ 1 - 1 / x ^ 2) (by linarith)
    have d := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - 1 / x ^ 2)
    have e : (1 - 1 / x ^ 2)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
    rw [norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have P := psiZero hx
  have t : |ψ x - x| ≤ Real.log x + D * (4 * Real.log x ^ 2 + Real.log x) +
      √x * (C * Real.log x ^ 2) + 2 + 1 := by
    have e : ((ψ x - x : ℝ) : ℂ) = ((ψ x - FormulaSum.psi0 x : ℝ) : ℂ) +
        ((FormulaSum.psi0 x : ℂ) - Formula.side x x) -
        ∑ ρ ∈ box x, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) - ((Real.log (2 * π) : ℝ) : ℂ) -
        ((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ) := by
      rw [Formula.side, ofReal_sub, ofReal_sub]; ring
    rw [← Real.norm_eq_abs, ← norm_real, e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) S)) c1))
      c2)
    · rwa [norm_real, Real.norm_eq_abs]
    · exact E.trans (by gcongr)
  have sq : Real.log x ≤ Real.log x ^ 2 := by nlinarith
  let Y := √x * Real.log x ^ 2
  have y1 : Real.log x ^ 2 ≤ Y := le_mul_of_one_le_left (by positivity) s1
  have y2 : D * (4 * Real.log x ^ 2 + Real.log x) ≤ D * (5 * Y) := by gcongr; linarith
  have y3 : 0 ≤ M * Y := by positivity
  have y4 : (K + M) * √x * Real.log x ^ 2 = 5 * (D * Y) + C * Y + 4 * Y + M * Y := by
    simp only [K, Y]; ring
  have y5 : √x * (C * Real.log x ^ 2) = C * Y := by simp only [Y]; ring
  rw [y4]; rw [y5] at t
  linarith

/-- Step 3, second half. -/
theorem psiToPowers (h : ∃ C : ℝ, ∀ x, 2 ≤ x → |ψ x - x| ≤ C * √x * Real.log x ^ 2) :
    ∀ a : ℝ, 1/2 < a → ∃ C : ℝ, ∀ x, 2 ≤ x → |ψ x - x| ≤ C * x ^ a := by
  obtain ⟨C, hC⟩ := h
  intro a ha
  let ε := (a - 1/2) / 2
  have ε0 : 0 < ε := by simp only [ε]; linarith
  refine ⟨|C| * (1 / ε) ^ 2, fun x hx => (hC x hx).trans ?_⟩
  have x0 : 0 < x := by linarith
  have l := PartialSums.logPos hx
  have b : Real.log x ≤ 1 / ε * x ^ ε := by
    have := Real.log_le_rpow_div x0.le ε0
    rwa [div_eq_inv_mul, ← one_div] at this
  have e : x ^ a = √x * (x ^ ε) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul x0.le, ← Real.rpow_add x0]
    congr 1; simp only [ε]; push_cast; ring
  calc C * √x * Real.log x ^ 2 ≤ |C| * √x * (1 / ε * x ^ ε) ^ 2 := by
        gcongr; exact le_abs_self C
    _ = _ := by rw [e]; ring

/-- For `Re s > 1` the series is `s` times an integral, by `n^{-s} = s ∫_n^∞ x^{-s-1} dx`. -/
lemma seriesIntegral {s : ℂ} (hs : 1 < s.re) :
    -(deriv ζ s / ζ s) = s * ∫ u in Ioi (1 : ℝ), (ψ u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  obtain ⟨-, -, -, -, -, sm, eq⟩ := AnalyticPrimes.Zeta.certificate (s := s) hs
  let F := fun (n : ℕ) (u : ℝ) => (Λ n : ℂ) * (Ici (n : ℝ)).indicator
    (fun u : ℝ => (u : ℂ) ^ (-s - 1)) u
  have re1 : (-s - 1).re < -1 := by simp; linarith
  have ini (n : ℕ) (hn : 0 < n) :
      IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt re1 (by exact_mod_cast hn)
  have small {n : ℕ} (hn : ¬ 2 ≤ n) : Λ n = 0 := by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have cut (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℂ) :
      ∫ u in Ioi (1 : ℝ), (Ici (n : ℝ)).indicator f u = ∫ u in Ioi (n : ℝ), f u := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (fun u hu => by
      have : (n : ℝ) ≤ u := hu
      change 1 < u; linarith), integral_Ici_eq_integral_Ioi]
  have Fi (n : ℕ) : IntegrableOn (F n) (Ioi 1) := by
    by_cases hn : 2 ≤ n
    · refine Integrable.const_mul ?_ _
      have := ini 1 one_pos
      rw [Nat.cast_one] at this
      exact Integrable.indicator this measurableSet_Ici
    · have : F n = fun _ => 0 := by ext u; simp [F, small hn]
      rw [this]; exact integrableOn_zero
  have val (n : ℕ) : ∫ u in Ioi (1 : ℝ), F n u = (Λ n : ℂ) / (n : ℂ) ^ s / s := by
    by_cases hn : 2 ≤ n
    · have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [F]
      rw [integral_const_mul, cut n hn, integral_Ioi_cpow_of_lt re1 n0,
        show -s - 1 + 1 = -s by ring, cpow_neg, ofReal_natCast]
      field_simp
    · rw [show F n = fun _ => 0 by ext u; simp [F, small hn]]; simp [small hn]
  have nor (n : ℕ) : ∫ u in Ioi (1 : ℝ), ‖F n u‖ = ‖(Λ n : ℂ) / (n : ℂ) ^ s‖ / s.re := by
    by_cases hn : 2 ≤ n
    · have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : ∀ u : ℝ, ‖F n u‖ = ‖(Λ n : ℂ)‖ * (Ici (n : ℝ)).indicator
          (fun u : ℝ => ‖(u : ℂ) ^ (-s - 1)‖) u := fun u => by
        simp only [F]; rw [norm_mul, norm_indicator_eq_indicator_norm]
      simp_rw [this]
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ici,
        inter_eq_right.mpr (fun u hu => by
          have : (n : ℝ) ≤ u := hu
          change 1 < u; linarith), integral_Ici_eq_integral_Ioi,
        setIntegral_congr_fun (g := fun u : ℝ => u ^ (-s.re - 1)) measurableSet_Ioi (fun u hu => by
          have : (0 : ℝ) < u := n0.trans hu
          simp only [norm_cpow_eq_rpow_re_of_pos this]; simp),
        integral_Ioi_rpow_of_lt (by linarith) n0, show -s.re - 1 + 1 = -s.re by ring,
        Real.rpow_neg n0.le, norm_div, norm_natCast_cpow_of_pos (by omega)]
      field_simp
    · rw [show F n = fun _ => 0 by ext u; simp [F, small hn]]; simp [small hn]
  have H := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (1 : ℝ))) Fi (by
    simp_rw [nor]; exact sm.norm.div_const _)
  simp_rw [val] at H
  have T : ∫ u in Ioi (1 : ℝ), ∑' n, F n u = ∫ u in Ioi (1 : ℝ), (ψ u : ℂ) * (u : ℂ) ^ (-s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have u0 : (0 : ℝ) ≤ u := zero_le_one.trans hu.le
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊u⌋₊) (fun n hn => ?_), Chebyshev.psi]
    · push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have : (n : ℝ) ≤ u := (Nat.le_floor_iff u0).mp (Finset.mem_Ioc.mp hn).2
      simp only [F]
      rw [indicator_of_mem (show u ∈ Ici (n : ℝ) from this)]
    · rcases Nat.eq_zero_or_pos n with rfl | k
      · simp [F]
      · have : ¬ (n : ℝ) ≤ u := fun h => hn (Finset.mem_Ioc.mpr ⟨k, (Nat.le_floor_iff u0).mpr h⟩)
        simp only [F]
        rw [indicator_of_notMem (show u ∉ Ici (n : ℝ) from this), mul_zero]
  rw [T] at H
  have U := (sm.hasSum.div_const s).unique H
  rw [neg_div] at eq
  rw [eq, ← U]; field_simp

/-- The integral of the error. -/
def G (s : ℂ) : ℂ := ∫ u in Ioi (1 : ℝ), ((ψ u - u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)

/-- The integral converges for `Re s > a` and is holomorphic there. -/
lemma errorIntegral {a C : ℝ} (h : ∀ x, 2 ≤ x → |ψ x - x| ≤ C * x ^ a) {s : ℂ} (hs : a < s.re) :
    IntegrableOn (fun u : ℝ => ((ψ u - u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 1) ∧
      DifferentiableAt ℂ G s := by
  let g : ℝ → ℂ := (Ioi 1).indicator fun u => ((ψ u - u : ℝ) : ℂ)
  have pt (s : ℂ) : (fun u : ℝ => (u : ℂ) ^ (-s - 1) • g u) =
      (Ioi 1).indicator fun u : ℝ => ((ψ u - u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
    ext u
    by_cases h : u ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem h, smul_eq_mul]; rw [mul_comm]
    · simp [g, indicator_of_notMem h]
  have e (s : ℂ) : G s = mellin g (-s) := by
    rw [mellin, pt, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), G]
  have loc : LocallyIntegrableOn g (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    have : LocallyIntegrable (fun u : ℝ => ψ u - u) :=
      (Chebyshev.psi_mono.locallyIntegrable).sub continuous_id.locallyIntegrable
    refine LocallyIntegrable.indicator (fun x => ?_) measurableSet_Ioi
    obtain ⟨t, ht, k⟩ := this x
    exact ⟨t, ht, k.ofReal⟩
  have top : g =O[atTop] (fun u : ℝ => u ^ (-(-a))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 2] with u hu
    have : u ∈ Ioi (1 : ℝ) := by change 1 < u; linarith
    simp only [g, indicator_of_mem this]
    rw [norm_real, Real.norm_eq_abs, neg_neg, Real.norm_of_nonneg (by positivity)]
    exact h u hu
  have bot : g =O[𝓝[>] 0] (fun u : ℝ => u ^ (-(-s.re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with u hu
    have hu' : u ∉ Ioi (1 : ℝ) := fun h => lt_asymm (show u < 1 from hu) h
    simp [g, indicator_of_notMem hu']
  constructor
  · have := mellinConvergent_of_isBigO_rpow (s := -s) loc top (by simpa using hs) bot (by simp)
    rw [MellinConvergent, pt] at this
    have := this.mono_set (Ioi_subset_Ioi (zero_le_one (α := ℝ)))
    exact this.congr_fun (fun u hu => indicator_of_mem hu _) measurableSet_Ioi
  · have d := mellin_differentiableAt_of_isBigO_rpow (s := -s) loc top (by simpa using hs) bot
      (by simp)
    rw [show G = fun s => mellin g (-s) from funext e]
    exact DifferentiableAt.comp (f := fun s : ℂ => -s) s d (by fun_prop)

/-- The equation of Step 4 for `Re s > 1`. -/
lemma equation {a C : ℝ} (ha : a < 1) (h : ∀ x, 2 ≤ x → |ψ x - x| ≤ C * x ^ a) {s : ℂ}
    (hs : 1 < s.re) : -(deriv ζ s / ζ s) = s / (s - 1) + s * G s := by
  have s1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have i1 := (errorIntegral h (ha.trans hs)).1
  have i2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) one_pos
  have v : ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs) one_pos, ofReal_one, one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  rw [seriesIntegral hs, setIntegral_congr_fun (g := fun u : ℝ => (u : ℂ) ^ (-s) +
    ((ψ u - u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) measurableSet_Ioi (fun u hu => by
      have u0 : (u : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hu).ne'
      have : (u : ℂ) ^ (-s) = u * (u : ℂ) ^ (-s - 1) := by
        rw [cpow_sub _ _ u0, cpow_one]; field_simp
      simp only [this]; push_cast; ring), integral_add i2 i1, v, G]
  ring

/-- Step 4: there is no zero with `Re s > a`. -/
lemma noZero {a C : ℝ} (ha : a < 1) (h : ∀ x, 2 ≤ x → |ψ x - x| ≤ C * x ^ a) {ρ : ℂ}
    (hρ : ρ ∈ strip) (hr : a < ρ.re) : False := by
  let W := riemannZeta₁
  let U := {s : ℂ | a < s.re}
  have Uo : IsOpen U := isOpen_lt continuous_const continuous_re
  have Wa (s : ℂ) : AnalyticAt ℂ W s := differentiable_riemannZeta₁.analyticAt s
  have We {s : ℂ} (hs : s ≠ 1) : W =ᶠ[𝓝 s] fun z => (z - 1) * ζ z := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    have := sub_ne_zero.mpr hz
    rw [riemannZeta_eq_inv_sub_mul hz]
    simp only [W]; field_simp
  have Wd {s : ℂ} (hs : s ≠ 1) : W s = (s - 1) * ζ s ∧ deriv W s = ζ s + (s - 1) * deriv ζ s := by
    refine ⟨(We hs).eq_of_nhds, ?_⟩
    have := ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
    rw [(We hs).deriv_eq]
    have := this.deriv
    simp only [id, one_mul] at this
    exact this
  let P := fun s => deriv W s + (1 + s * G s) * W s
  have Pa : AnalyticOnNhd ℂ P U := by
    have Ga : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd
      (fun s hs => (errorIntegral h hs).2.differentiableWithinAt) Uo
    intro s hs
    exact (Wa s).deriv.add ((analyticAt_const.add (analyticAt_id.mul (Ga s hs))).mul (Wa s))
  have right' {s : ℂ} (hs : 1 < s.re) : P s = 0 := by
    have s1 : s ≠ 1 := by rintro rfl; simp at hs
    have z := right hs.le s1
    have q := equation ha h hs
    have s2 := sub_ne_zero.mpr s1
    obtain ⟨w1, w2⟩ := Wd s1
    simp only [P]
    rw [w1, w2]
    have : deriv ζ s = -(s / (s - 1) + s * G s) * ζ s := by rw [← q]; field_simp
    rw [this]; field_simp; ring
  have all : EqOn P 0 U := Pa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt a).isPreconnected (z₀ := 2) (by change a < (2 : ℂ).re; simp; linarith)
    (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {b : ℂ | 1 < b.re} by simp)] with s hs using right' hs)
  have r1 : ρ ≠ 1 := by rintro rfl; simpa using hρ.2.2
  have r2 := sub_ne_zero.mpr r1
  -- the left side has a pole at the zero, the right side is continuous
  have L := FormulaShift.residueZero r1
  have R : Tendsto (fun s => (s - ρ) * -(s / (s - 1) + s * G s)) (𝓝[≠] ρ) (𝓝 0) := by
    have c : ContinuousAt (fun s => (s - ρ) * -(s / (s - 1) + s * G s)) ρ := by
      have := (errorIntegral h hr).2.continuousAt
      exact (continuousAt_id.sub continuousAt_const).mul ((continuousAt_id.div
        (continuousAt_id.sub continuousAt_const) r2).add (continuousAt_id.mul this)).neg
    have := c.tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have nz : ∀ᶠ s in 𝓝[≠] ρ, ζ s ≠ 0 := by
    rcases (zAnalytic r1).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (analyticOrderAt_eq_top.mpr k) (FormulaShift.finOrd r1)
    · exact k
  have E : (fun s => (s - ρ) * (deriv ζ s / ζ s)) =ᶠ[𝓝[≠] ρ]
      fun s => (s - ρ) * -(s / (s - 1) + s * G s) := by
    filter_upwards [nz, nhdsWithin_le_nhds (Uo.mem_nhds hr),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds r1)] with s h1 h2 h3
    have q := all h2
    obtain ⟨w1, w2⟩ := Wd h3
    have s2 := sub_ne_zero.mpr h3
    simp only [P, Pi.zero_apply] at q
    rw [w1, w2] at q
    congr 1
    rw [div_eq_iff h1]
    refine mul_left_cancel₀ s2 ?_
    field_simp
    linear_combination q
  have o : (ord ρ : ℂ) = 0 := tendsto_nhds_unique (L.congr' E) R
  have := FormulaShift.ordPos hρ
  have : ord ρ = 0 := by exact_mod_cast o
  omega

theorem powersToZeros
    (h : ∀ a : ℝ, 1/2 < a → ∃ C : ℝ, ∀ x, 2 ≤ x → |ψ x - x| ≤ C * x ^ a) :
    ∀ ρ ∈ strip, ρ.re = 1/2 := by
  have key : ∀ ρ ∈ strip, ρ.re ≤ 1/2 := by
    intro ρ hρ
    by_contra k
    obtain ⟨a, a1, a2⟩ := exists_between (not_le.mp k)
    obtain ⟨C, hC⟩ := h a a1
    exact noZero (a2.trans hρ.2.2) hC hρ a2
  intro ρ hρ
  refine le_antisymm (key ρ hρ) ?_
  have r1 : ρ ≠ 1 := by rintro rfl; simpa using hρ.2.2
  have r0 : ρ ≠ 0 := by rintro rfl; simpa using hρ.2.1
  have z : ζ (1 - ρ) = 0 := by
    have o := orderReflect hρ.2.1 hρ.2.2
    by_contra k
    have a : AnalyticAt ℂ ζ (1 - ρ) := zAnalytic (by simpa using r0)
    rw [a.analyticOrderAt_eq_zero.mpr k] at o
    exact (zAnalytic r1).analyticOrderAt_eq_zero.mp o.symm hρ.1
  have := key (1 - ρ) ⟨z, by simp; exact hρ.2.2, by simp; exact hρ.2.1⟩
  simp at this
  linarith

/-- nt.explicit.riemann-hypothesis.proof -/
theorem equivalent : List.TFAE [
    ∀ ρ : ℂ, ζ ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1/2,
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ C * √x * Real.log x ^ 2,
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ u in (2 : ℝ)..x, 1 / Real.log u| ≤
      C * √x * Real.log x,
    ∀ a : ℝ, 1/2 < a → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ C * x ^ a] := by
  tfae_have 1 → 2 := fun h => zerosToPsi fun ρ hρ => h ρ hρ.1 hρ.2.1 hρ.2.2
  tfae_have 2 → 3 := psiToPrimes
  tfae_have 3 → 2 := primesToPsi
  tfae_have 2 → 4 := psiToPowers
  tfae_have 4 → 1 := fun h ρ h1 h2 h3 => powersToZeros h ρ ⟨h1, h2, h3⟩
  tfae_finish

end Arche.Lessons.ExplicitFormula.RiemannHypothesis
