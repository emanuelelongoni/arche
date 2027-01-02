import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Summation
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Count

/-! Step 2, continued. Remove the linear term in the counting function and take its Mellin
transform. For a nontrivial character that linear term is zero. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Continuation

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Summation MeasureTheory Asymptotics
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

def residue (χ : X K) : ℂ := (∑ c, ev χ c) * (Count.rate K : ℂ)

def mainTerm (χ : X K) := (Ici (1 : ℝ)).indicator (fun x => residue χ * (x : ℂ))
def remainder (χ : X K) (x : ℝ) := partialSum χ x - mainTerm χ x

/-- The holomorphic part of the series is defined by the convergent integral. -/
def H (χ : X K) (s : ℂ) := s * mellin (remainder χ) (-s)

lemma res_one : residue (1 : X K) = (classNumber K : ℂ) * Count.rate K := by
  simp [residue, Cl, classNumber]

lemma res_pos : 0 < (residue (1 : X K)).re := by
  rw [res_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (by exact_mod_cast classNumber_pos K) Count.rate_pos

lemma by_classes (χ : X K) (x : ℝ) :
    partialSum χ x = ∑ c, ev χ c * Count.count c x := by
  let S := (finite_below (K := K) x).toFinset
  have hc (c : Cl K) : Count.count c x = (S.filter fun I => ClassGroup.mk0 I = c).card := by
    let T := S.filter fun I => ClassGroup.mk0 I = c
    have e : {I : Ideals K | ClassGroup.mk0 I = c ∧ weight I ≤ x} = (T : Set (Ideals K)) := by
      ext I; simp [T, S, and_comm]
    unfold Count.count
    change Nat.card {I : Ideals K | ClassGroup.mk0 I = c ∧ weight I ≤ x} = T.card
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [partial_eq χ (le_refl x)]
  calc
    _ = ∑ I ∈ S, ev χ (ClassGroup.mk0 I) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      exact indicator_of_mem (mem_Ici.mpr ((Set.Finite.mem_toFinset _).mp hI)) _
    _ = _ := by
      rw [← Finset.sum_fiberwise' S ClassGroup.mk0 (ev χ)]
      exact Finset.sum_congr rfl fun c _ => by rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma remainder_eq (χ : X K) {x : ℝ} (hx : 1 ≤ x) :
    remainder χ x = ∑ c, ev χ c * (((Count.count c x : ℝ) - Count.rate K * x : ℝ) : ℂ) := by
  rw [remainder, mainTerm, indicator_of_mem (mem_Ici.mpr hx), by_classes, residue,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by push_cast; ring

lemma rem_loc (χ : X K) : LocallyIntegrableOn (remainder χ) (Ioi 0) := by
  have h : Continuous fun x : ℝ => residue χ * (x : ℂ) := by fun_prop
  exact (partial_loc χ).sub ((h.locallyIntegrable.indicator measurableSet_Ici).locallyIntegrableOn _)

lemma rem_bot (χ : X K) (b : ℝ) :
    remainder χ =O[𝓝[>] 0] fun x : ℝ => x ^ (-b) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx
  have h : x < 1 := hx
  simp [remainder, partial_zero χ h, mainTerm, h.not_ge]

variable (h₂ : finrank ℚ K = 2) (hD : discr K < 0)

include h₂ hD in
lemma rem_top (χ : X K) : remainder χ =O[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := by
  choose B hB hb using Count.one_class h₂ hD
  refine isBigO_iff.mpr ⟨∑ c, B c, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [remainder_eq χ hx, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul, norm_ev, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hb c x hx

include h₂ hD in
lemma transform (χ : X K) {s : ℂ} (hs : 1 / 2 < s.re) :
    MellinConvergent (remainder χ) (-s) ∧ DifferentiableAt ℂ (mellin (remainder χ)) (-s) := by
  have ht : remainder χ =O[atTop] fun x : ℝ => x ^ (-(-(1/2 : ℝ))) := by
    simpa using rem_top h₂ hD χ
  have hu : (-s).re < -(1/2) := by rw [Complex.neg_re]; exact neg_lt_neg hs
  exact ⟨mellinConvergent_of_isBigO_rpow (rem_loc χ) ht hu (rem_bot χ ((-s).re - 1))
      (by linarith), mellin_differentiableAt_of_isBigO_rpow (rem_loc χ) ht hu
        (rem_bot χ ((-s).re - 1)) (by linarith)⟩

include h₂ hD in
lemma holo (χ : X K) {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (H χ) s :=
  differentiableAt_id.mul ((transform h₂ hD χ hs).2.comp s differentiableAt_id.neg)

lemma main_integral (χ : X K) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (mainTerm χ) (-s) ∧ mellin (mainTerm χ) (-s) = residue χ / (s-1) := by
  have hl : (-s).re < -1 := by simp [hs]
  have he : (fun x : ℝ => (x : ℂ)^(-s-1) • mainTerm χ x) =
      (Ici (1 : ℝ)).indicator (fun x => (x : ℂ)^(-s) * residue χ) := by
    funext x
    by_cases h : 1 ≤ x
    · have h0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le h))
      simp only [mainTerm, indicator_of_mem (mem_Ici.mpr h), smul_eq_mul]
      rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
      field_simp
    · simp [mainTerm, h]
  rw [MellinConvergent, mellin, he]
  constructor
  · rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet, inter_comm,
      cut_inter zero_lt_one, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_cpow_of_lt hl zero_lt_one).mul_const _
  · rw [setIntegral_indicator measurableSet_Ici, cut_inter zero_lt_one,
      integral_Ici_eq_integral_Ioi, integral_mul_const, integral_Ioi_cpow_of_lt hl zero_lt_one,
      Complex.ofReal_one, Complex.one_cpow, show -s+1 = -(s-1) by ring, neg_div_neg_eq]
    ring

include h₂ hD

/-- Separating the pole, including its factor s. -/
lemma decompose (χ : X K) {s : ℂ} (hs : 1 < s.re) :
    L χ s = H χ s + s * (residue χ / (s-1)) := by
  have ha := (transform h₂ hD χ (by linarith : 1/2 < s.re)).1
  obtain ⟨hb, he⟩ := main_integral χ hs
  rw [sum_integral χ hs, H, ← he, ← mul_add, mellin, mellin, mellin, ← integral_add ha hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun x _ => by rw [← smul_add, remainder, sub_add_cancel]

lemma agrees {χ : X K} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) : L χ s = H χ s := by
  rw [decompose h₂ hD χ hs]
  simp [residue, sum_classes hχ]

lemma cont (χ : X K) : ContinuousAt (fun s : ℝ => H χ s) 1 := by
  exact (holo h₂ hD χ (s := ((1 : ℝ) : ℂ)) (by norm_num)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt

lemma limit {χ : X K} (hχ : χ ≠ 1) :
    Tendsto (fun s : ℝ => L χ s) (𝓝[>] 1) (𝓝 (H χ 1)) := by
  have h : Tendsto (fun s : ℝ => H χ s) (𝓝[>] 1) (𝓝 (H χ 1)) := by
    simpa using (cont h₂ hD χ).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  exact h.congr' (eventually_mem_nhdsWithin.mono fun s hs =>
    (agrees h₂ hD hχ (s := (s : ℂ)) hs).symm)

lemma pole :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * L (1 : X K) s) (𝓝[>] 1)
      (𝓝 (residue (1 : X K))) := by
  have h : ContinuousAt (fun s : ℝ =>
      ((s : ℂ)-1) * H (1 : X K) s + s * residue (1 : X K)) 1 :=
    ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul
      (cont h₂ hD 1)).add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have he := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  simp only [Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hn : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_eq_one.not.mpr (ne_of_gt hs))
  rw [decompose h₂ hD 1 (s := (s : ℂ)) hs]
  field_simp

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Continuation
