import Arche.Lessons.Astra.NtExplicit1.PrimeRoots
import Arche.Lessons.ExplicitFormula.RiemannHypothesis

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Weighted
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real ArithmeticFunction.vonMangoldt Chebyshev
open Arche.Lessons.ExplicitFormula
open FormulaSum (psi0)

def A (x : ℝ) (s : ℂ) : ℂ := ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
  (if (n:ℝ) = x then (1:ℂ)/2 else 1) * ((Λ n : ℂ) / (n:ℂ)^s)

def coeff (x : ℝ) (n : ℕ) : ℂ := (if (n:ℝ) = x then (1:ℂ)/2 else 1) * (Λ n : ℂ)

lemma expansion (x : ℝ) (s : ℂ) :
    A x s = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, coeff x n * exp (-(Real.log n : ℂ) * s) := by
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by linarith [(Finset.mem_Icc.mp hn).1])
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have eq : Complex.log n = (Real.log n : ℂ) := by rw [← Complex.ofReal_natCast,ofReal_log h.le]
  rw [cpow_def_of_ne_zero nz,eq,neg_mul,exp_neg,div_eq_mul_inv ((Λ n : ℂ)),coeff,mul_assoc]

lemma analytic (x : ℝ) (s : ℂ) : AnalyticAt ℂ (A x) s := by
  have eq := funext (expansion x)
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro n _
  exact analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp

lemma log_neg {n : ℕ} (h : 2 ≤ n) : (-(Real.log n : ℂ)).re < 0 := by
  rw [neg_re,ofReal_re,neg_neg_iff_pos]
  exact Real.log_pos (by exact_mod_cast (show 1 < n from h))

lemma terms (x : ℝ) (n : ℕ) (hn : n ∈ Finset.Icc 2 ⌊x⌋₊) :
    IntegrableOn (fun y : ℝ => coeff x n * exp (-(Real.log n : ℂ) * y)) (Ioi 0) :=
  (integrableOn_exp_mul_complex_Ioi (log_neg (Finset.mem_Icc.mp hn).1) 0).const_mul _

lemma integrable (x : ℝ) : IntegrableOn (fun y : ℝ => A x y) (Ioi 0) := by
  simp_rw [expansion]
  exact integrable_finsetSum _ (terms x)

variable {x y : ℝ}

/-- Integrating the finite count divides every weight by log n. -/
theorem integral_eq (hx : 2 ≤ x) :
    (∫ y in Ioi (0 : ℝ), A x y) = (PrimeRoots.bigPi x : ℂ) := by
  simp_rw [expansion]
  rw [integral_finsetSum _ (terms x),PrimeRoots.bridge hx,ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (log_neg (Finset.mem_Icc.mp hn).1),
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq,coeff]
  split <;> push_cast <;> ring

lemma psi_ae : ∀ᵐ u : ℝ, psi0 u = ψ u := by
  have h : ∀ᵐ u : ℝ, u ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
    measure_eq_zero_iff_ae_notMem.mp ((countable_range _).measure_zero volume)
  filter_upwards [h] with u hu
  have ne : (⌊u⌋₊:ℝ) ≠ u := fun eq => hu ⟨_,eq⟩
  rw [psi0,ite_eq_right ne,sub_zero,Chebyshev.psi]
  rfl

lemma psi_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (ψ u : ℂ) * (u : ℂ)^(-s-1)) (Ioi 1) := by
  have bound : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ (Real.log 4 + 5) * x ^ (1:ℝ) := by
    intro t ht
    rw [Real.rpow_one,abs_le]
    have l := Real.log_pos (by norm_num : (1:ℝ) < 4)
    constructor <;> nlinarith [Chebyshev.psi_nonneg t,Chebyshev.psi_le_const_mul_self
      (show 0 ≤ t by linarith)]
  have err := (RiemannHypothesis.errorIntegral bound hs).1
  have main : IntegrableOn (fun u : ℝ => (u : ℂ)^(-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) one_pos
  apply (main.add err).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have u0 : (u : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hu).ne'
  have h : (u:ℂ)^(-s) = u * (u:ℂ)^(-s-1) := by
    rw [cpow_sub _ _ u0,cpow_one]; field_simp
  simp only [Pi.add_apply,h]
  push_cast
  ring

lemma psi_full (x : ℝ) : (ψ x : ℂ) = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (Λ n : ℂ) := by
  rw [Chebyshev.psi,ofReal_sum]
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc,Finset.mem_Ioc] at *
    omega
  · intro n hn no
    simp only [Finset.mem_Icc,Finset.mem_Ioc] at hn no
    have eq : n = 1 := by omega
    simp [eq]

lemma psi_half (hx : 2 ≤ x) : (psi0 x : ℂ) = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, coeff x n := by
  have eq (n : ℕ) : coeff x n = (Λ n : ℂ) -
      (if n = ⌊x⌋₊ then if (⌊x⌋₊:ℝ) = x then (Λ ⌊x⌋₊ : ℂ)/2 else 0 else 0) := by
    unfold coeff
    by_cases h : n = ⌊x⌋₊
    · rw [h,ite_eq_left rfl]; split <;> ring
    · have ne : (n:ℝ) ≠ x := by intro he; apply h; rw [← he,Nat.floor_natCast]
      rw [ite_eq_right ne,ite_eq_right h]; ring
  have mem : ⌊x⌋₊ ∈ Finset.Icc 2 ⌊x⌋₊ := Finset.mem_Icc.mpr
    ⟨Nat.le_floor (by norm_num; exact hx),le_rfl⟩
  have id : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := rfl
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left mem,← psi_full,psi0,id,Chebyshev.psi]
  split <;> push_cast <;> rfl

/-- Finite Abel summation. The correction at a jump cancels between
the endpoint and the weighted sum. -/
lemma partial_sum (hx : 2 ≤ x) {s : ℂ} (hs : 1 < s.re) :
    A x s - (psi0 x : ℂ) * (x:ℂ)^(-s) =
      s * ∫ u in Ioc (1:ℝ) x, (ψ u : ℂ) * (u:ℂ)^(-s-1) := by
  have sx : s ≠ 0 := by rintro rfl; norm_num at hs
  have x0 : 0 ≤ x := by linarith
  let f (u : ℝ) := (u:ℂ)^(-s-1)
  let F (n : ℕ) (u : ℝ) := (Λ n : ℂ) * (Ioi (n:ℝ)).indicator f u
  let S := Finset.Icc 2 ⌊x⌋₊
  have fi : IntegrableOn f (Ioc 1 x) := by
    exact (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s-1).re < -1)
      one_pos).mono_set Ioc_subset_Ioi_self
  have ints (n : ℕ) (_ : n ∈ S) : IntegrableOn (F n) (Ioc 1 x) :=
    (fi.indicator measurableSet_Ioi).const_mul _
  have express : (∫ u in Ioc (1:ℝ) x, (ψ u : ℂ) * (u:ℂ)^(-s-1)) =
      ∑ n ∈ S, ∫ u in Ioc (1:ℝ) x, F n u := by
    rw [← integral_finsetSum S ints]
    have h : ∀ᵐ u : ℝ, u ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
      measure_eq_zero_iff_ae_notMem.mp ((countable_range _).measure_zero volume)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h] with u hu no
    have sub : Finset.Icc 2 ⌊u⌋₊ = S.filter (fun n : ℕ => (n:ℝ) < u) := by
      ext n
      simp only [S,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff x0,
        Nat.le_floor_iff (show 0 ≤ u by linarith [hu.1])]
      exact ⟨fun h => ⟨⟨h.1,h.2.trans hu.2⟩,h.2.lt_of_ne (fun eq => no ⟨n,eq⟩)⟩,
        fun h => ⟨h.1.1,h.2.le⟩⟩
    rw [psi_full,sub,Finset.sum_mul,Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold F f
    by_cases hn : (n:ℝ) < u
    · rw [ite_eq_left hn,indicator_of_mem (show u ∈ Ioi (n:ℝ) from hn)]
    · rw [ite_eq_right hn,indicator_of_notMem (show u ∉ Ioi (n:ℝ) from hn),mul_zero]
  rw [express,Finset.mul_sum,A,psi_half hx,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have nx := (Nat.le_floor_iff x0).mp (Finset.mem_Icc.mp hn).2
  have int : (∫ u in Ioc (1:ℝ) x, F n u) =
      (Λ n : ℂ) * (((x:ℂ)^(-s) - (n:ℂ)^(-s)) / (-s)) := by
    unfold F f
    rw [integral_const_mul,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,
      sup_eq_right.mpr (by linarith : (1:ℝ) ≤ n),← intervalIntegral.integral_of_le nx,
      integral_cpow (.inr ⟨by intro h; apply sx; linear_combination -h,
        by rw [uIcc_of_le nx]; intro h; linarith [h.1]⟩),
      show -s-1+1 = -s by ring,ofReal_natCast]
  rw [int,coeff,div_eq_mul_inv ((Λ n : ℂ)),← cpow_neg]
  by_cases hn : (n:ℝ) = x
  · rw [ite_eq_left hn,← hn,ofReal_natCast]
    ring
  · rw [ite_eq_right hn]
    field_simp
    ring

theorem cutoff_complex (hx : 2 ≤ x) {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) - A x s =
      s * (∫ u in Ioi x, (psi0 u : ℂ) * (u : ℂ)^(-s-1)) -
        (psi0 x : ℂ) * (x : ℂ)^(-s) := by
  have ae : (∫ u in Ioi x, (psi0 u : ℂ) * (u : ℂ)^(-s-1)) =
      ∫ u in Ioi x, (ψ u : ℂ) * (u : ℂ)^(-s-1) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae psi_ae] with u hu
    rw [hu]
  have ix : (1:ℝ) ≤ x := by linarith
  have h := partial_sum hx hs
  rw [← intervalIntegral.integral_of_le ix,
    ← intervalIntegral.integral_Ioi_sub_Ioi (psi_integrable hs) ix] at h
  rw [ae,RiemannHypothesis.seriesIntegral hs]
  linear_combination -h

theorem cutoff (hx : 2 ≤ x) (hy : 1 < y) :
    -(deriv riemannZeta y / riemannZeta y) - A x y =
      (y : ℂ) * (∫ u in Ioi x, (psi0 u : ℂ) * (u : ℂ)^(-(y:ℂ)-1)) -
        (psi0 x : ℂ) * (x : ℂ)^(-(y:ℂ)) :=
  cutoff_complex hx hy

end
end Arche.Lessons.Astra.NtExplicit1.Weighted
