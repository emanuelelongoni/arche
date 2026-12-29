import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared

/-! Step 2. Integrate the step function of each ideal and sum absolutely on Re s > 1. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Summation

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared MeasureTheory
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

def weight (I : Ideals K) : ℝ := absNorm (I : Ideal (𝓞 K))

lemma weight_pos (I : Ideals K) : 0 < weight I := by
  unfold weight
  exact_mod_cast Euler.norm_pos I

lemma weight_one (I : Ideals K) : 1 ≤ weight I := by
  unfold weight
  exact_mod_cast Euler.norm_pos I

lemma countable_ideals (K : Type*) [Field K] [NumberField K] : Countable (Ideals K) := by
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion (fun n : ℕ =>
    (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) n).countable)).mono ?_
  exact fun I _ => mem_iUnion.mpr ⟨absNorm (I : Ideal (𝓞 K)), Nat.le_refl _⟩

lemma finite_below (y : ℝ) : {I : Ideals K | weight I ≤ y}.Finite := by
  refine (Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊y⌋₊).subset ?_
  intro I hI
  exact Nat.le_floor hI

def step (χ : X K) (I : Ideals K) :=
  (Ici (weight I)).indicator (fun _ => ev χ (ClassGroup.mk0 I))

def partialSum (χ : X K) (x : ℝ) := ∑' I, step χ I x

lemma partial_eq (χ : X K) {x y : ℝ} (h : x ≤ y) :
    partialSum χ x = ∑ I ∈ (finite_below (K := K) y).toFinset, step χ I x := by
  refine tsum_eq_sum fun I hI => ?_
  apply indicator_of_notMem
  exact fun ht => hI ((Set.Finite.mem_toFinset _).mpr (le_trans ht h))

lemma partial_loc (χ : X K) : LocallyIntegrableOn (partialSum χ) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k _ hk
  obtain ⟨M, hM⟩ := hk.bddAbove
  refine (integrableOn_congr_fun (g := fun x => ∑ I ∈ (finite_below M).toFinset, step χ I x)
    (fun x hx => partial_eq χ (hM hx)) hk.measurableSet).mpr ?_
  apply integrable_finsetSum
  intro I _
  exact (integrableOn_const (hk.measure_lt_top.ne)).indicator measurableSet_Ici

lemma partial_zero (χ : X K) {x : ℝ} (h : x < 1) : partialSum χ x = 0 := by
  have hz (I : Ideals K) : step χ I x = 0 := by
    exact indicator_of_notMem (show x ∉ Ici (weight I) from
      not_le.mpr (h.trans_le (weight_one I))) _
  simp [partialSum, hz]

def kernel (χ : X K) (s : ℂ) (I : Ideals K) :=
  (Ici (weight I)).indicator (fun x : ℝ => (x : ℂ)^(-s-1) * ev χ (ClassGroup.mk0 I))

lemma cut_inter {a : ℝ} (ha : 0 < a) : Ioi 0 ∩ Ici a = Ici a :=
  inter_eq_right.mpr (fun _ h => ha.trans_le h)

lemma low {s : ℂ} (hs : 1 < s.re) : (-s-1).re < -1 := by
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith

lemma int_kernel (χ : X K) {s : ℂ} (hs : 1 < s.re) (I : Ideals K) :
    IntegrableOn (kernel χ s I) (Ioi 0) := by
  rw [kernel, integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet, inter_comm,
    cut_inter (weight_pos I), integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_cpow_of_lt (low hs) (weight_pos I)).mul_const _

lemma kernel_mass (χ : X K) {s : ℂ} (hs : 1 < s.re) (I : Ideals K) :
    (∫ x in Ioi 0, ‖kernel χ s I x‖) = Euler.realTerm K s.re I / s.re := by
  have he : (fun x => ‖kernel χ s I x‖) =
      (Ici (weight I)).indicator (fun x => x ^ (-s.re-1)) := by
    funext x
    by_cases h : weight I ≤ x
    · simp only [kernel, indicator_of_mem (mem_Ici.mpr h), norm_mul, norm_ev, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos ((weight_pos I).trans_le h), Complex.sub_re,
        Complex.neg_re, Complex.one_re]
    · simp [kernel, h]
  rw [he, setIntegral_indicator measurableSet_Ici, cut_inter (weight_pos I),
    integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith) (weight_pos I),
    sub_add_cancel, neg_div_neg_eq]
  rfl

lemma kernel_integral (χ : X K) {s : ℂ} (hs : 1 < s.re) (I : Ideals K) :
    (∫ x in Ioi 0, kernel χ s I x) = twist χ s I / s := by
  rw [kernel, setIntegral_indicator measurableSet_Ici, cut_inter (weight_pos I),
    integral_Ici_eq_integral_Ioi, integral_mul_const, integral_Ioi_cpow_of_lt (low hs) (weight_pos I),
    sub_add_cancel, neg_div_neg_eq, twist_eq, weight, Complex.ofReal_natCast]
  ring

/-- Abel integration. Each integral starts at the norm of the ideal, hence at least at 1. -/
theorem sum_integral (χ : X K) {s : ℂ} (hs : 1 < s.re) :
    L χ s = s * mellin (partialSum χ) (-s) := by
  let := countable_ideals K
  have hm : Summable fun I => ∫ x in Ioi 0, ‖kernel χ s I x‖ := by
    simp_rw [kernel_mass χ hs]
    exact (Euler.summable_real K hs).div_const _
  have he := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    (F := kernel χ s) (int_kernel χ hs) hm
  have he' (x : ℝ) : ∑' I, kernel χ s I x = (x : ℂ)^(-s-1) • partialSum χ x := by
    simp only [partialSum, smul_eq_mul, ← tsum_mul_left]
    apply tsum_congr
    intro I
    by_cases h : weight I ≤ x <;> simp [kernel, step, h]
  simp_rw [kernel_integral χ hs, he'] at he
  rw [tsum_div_const] at he
  rw [mellin, ← he]
  exact (mul_div_cancel₀ _ (Complex.ne_zero_of_re_pos (by linarith : 0 < s.re))).symm

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Summation
