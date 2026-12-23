import Mathlib
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.BorelCantelli
set_option maxHeartbeats 600000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : ℕ → Set X}

def often (A : ℕ → Set X) := ⋂ n : ℕ, ⋃ k : ℕ, A (k+n)

/-- ana.measure.borel-cantelli.proof (a) -/
theorem finiteSum (hs : ∑' i, μ (A i) ≠ ∞) : μ (often A) = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto' (ENNReal.tendsto_sum_nat_add _ hs)
  intro n
  exact (measure_mono (iInter_subset (fun n => ⋃ k, A (k+n)) n)).trans
    (measure_iUnion_le _)

open Finset in
/-- ana.measure.borel-cantelli.proof (b) -/
theorem infiniteSum [IsProbabilityMeasure μ] (ha : ∀ i, MeasurableSet (A i))
    (hi : iIndepSet A μ) (hs : ¬ Summable fun i => μ.real (A i)) :
    μ (often A) = 1 := by
  let D := fun n : ℕ => ⋂ k : ℕ, (A (k+n))ᶜ
  have hc : (often A)ᶜ = ⋃ n, D n := by simp [often,D,compl_iInter,compl_iUnion]
  have zero (n : ℕ) : μ (D n) = 0 := by
    have div := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := fun i => μ.real (A (i+n))) (fun _ => measureReal_nonneg)).mp
      (mt (summable_nat_add_iff (f := fun i => μ.real (A i)) n).mp hs)
    suffices μ.real (D n) ≤ 0 by
      exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm this measureReal_nonneg)
        |>.resolve_right (measure_ne_top _ _)
    apply ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp div)
    intro m
    let s := (Finset.range m).image (fun i => i+n)
    have sub : D n ⊆ ⋂ i ∈ s, (A i)ᶜ := by
      refine subset_iInter₂ fun i hi' => ?_
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi'
      exact iInter_subset _ k
    have prod := (iIndepSet_iff A μ).mp hi s (f := fun i => (A i)ᶜ)
      (fun i _ => (MeasurableSpace.measurableSet_generateFrom (mem_singleton (A i))).compl)
    refine (measureReal_mono sub).trans ?_
    unfold Measure.real
    rw [prod, ENNReal.toReal_prod, show s = (Finset.range m).image (fun i => i+n) from rfl, prod_image (by
      intro i _ j _ e; exact Nat.add_right_cancel e)]
    change _ ≤ Real.exp (-∑ i ∈ Finset.range m, μ.real (A (i+n)))
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
    intro i _
    change μ.real (A (i+n))ᶜ ≤ _
    rw [measureReal_compl (ha _), probReal_univ]
    linarith [Real.add_one_le_exp (-μ.real (A (i+n)))]
  have he : μ (often A)ᶜ = 0 := by rw [hc]; exact measure_iUnion_null zero
  have hm : MeasurableSet (often A) := .iInter fun _ => .iUnion fun _ => ha _
  simpa [he] using measure_add_measure_compl (μ := μ) hm

noncomputable def events (n : ℕ) := Icc (0:ℝ) (1 / (↑(n+1 : ℕ) : ℝ))

/-- ana.measure.false-borel-cantelli.witness -/
theorem nestedIntervals :
    let P := (volume : Measure ℝ).restrict (Icc 0 1)
    IsProbabilityMeasure P ∧ (∀ n, P.real (events n) = 1 / (↑(n+1 : ℕ) : ℝ)) ∧
    (¬ Summable fun i => P.real (events i)) ∧ often events = {0} ∧ P (often events) = 0 := by
  intro P
  have size (n : ℕ) : P.real (events n) = 1 / (↑(n+1 : ℕ) : ℝ) := by
    have sub : events n ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc le_rfl (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (by exact_mod_cast Nat.succ_pos n) |>.trans (by simp))
    rw [Measure.real, Measure.restrict_apply (by unfold events; measurability),
      inter_eq_left.mpr sub, events, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have lim : often events = {0} := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
      apply le_antisymm _ hk.1
      by_contra! h
      obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
      have bound := (le_div_iff₀ (by positivity : (0:ℝ)< ↑(j+n+1 : ℕ))).mp hj.2
      have := (div_lt_iff₀ h).mp hn
      push_cast at bound
      nlinarith [mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) j)]
    · rintro rfl
      exact mem_iInter.mpr fun n => mem_iUnion.mpr ⟨0,le_rfl,by positivity⟩
  refine ⟨⟨by simp [P]⟩,size,?_,lim,by rw [lim]; simp [P]⟩
  simp_rw [size]
  exact mt (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp Real.not_summable_one_div_natCast

