import Mathlib

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Shift


def price (f : ℝ → ℝ) (p : ℝ) := ∫ t in Ioi (0:ℝ), exp (-p*t) * f t

private theorem delay (f : ℝ → ℝ) (d p : ℝ) :
    (∫ t in Ioi d, exp (-p*t) * f (t-d)) = exp (-p*d) * price f p := by
  have he : (fun x => x + d) ⁻¹' Ioi d = Ioi 0 := by ext; simp
  rw [← (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (MeasurableEquiv.addRight d).measurableEmbedding, he, price, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [add_sub_cancel_right, mul_add, exp_add]
  ring

def onOff (t : ℝ) : ℝ := if ⌊t⌋ % 2 = 0 then 1 else 0

private theorem onOff_integrable (p : ℝ) (hp : 0 < p) :
    IntegrableOn (fun t => exp (-p*t) * onOff t) (Ioi 0) := by
  have hm : Measurable onOff := by
    have h : Measurable (fun z : ℤ => if z % 2 = 0 then (1:ℝ) else 0) :=
      measurable_of_countable _
    exact h.comp (measurable_id.floor)
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).mul_bdd
    (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      unfold onOff; split <;> norm_num)

private theorem onOff_price (p : ℝ) (hp : 0 < p) :
    price onOff p = 1/(p*(1+exp (-p))) := by
  have hshift : 1/p - price onOff p = exp (-p) * price onOff p := by
    calc
      _ = ∫ t in Ioi (0:ℝ), exp (-p*t) - exp (-p*t) * onOff t := by
        rw [integral_sub (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0)
          (onOff_integrable p hp),integral_exp_mul_Ioi (neg_neg_of_pos hp)]
        simp [price]
      _ = ∫ t in Ioi (0:ℝ), (Ici 1).indicator
          (fun x => exp (-p*x)*onOff (x-1)) t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        by_cases h : 1 ≤ t
        · rw [indicator_of_mem (mem_Ici.mpr h)]
          unfold onOff
          rw [Int.floor_sub_one]
          split <;> split <;> first | ring1 | omega
        · have he : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨le_of_lt ht,lt_of_not_ge h⟩)
          rw [indicator_of_notMem (show t ∉ Ici (1:ℝ) from h)]
          simp [onOff,he]
      _ = ∫ t in Ioi (1:ℝ), exp (-p*t)*onOff (t-1) := by
        rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr
          (show Ici (1:ℝ) ⊆ Ioi 0 from fun x hx => lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num) (show 1 ≤ x from hx))]
        exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
      _ = _ := by simpa using delay onOff 1 p
  apply (eq_div_iff (by positivity : p * (1+exp (-p)) ≠ 0)).mpr
  field_simp at hshift
  linarith


private theorem integrable (f : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hf : ContinuousOn f (Ioi 0)) (hb : ∃ C, ∀ t > 0, |f t| ≤ C) :
    IntegrableOn (fun t => exp (-p*t)*f t) (Ioi 0) := by
  obtain ⟨C,hC⟩ := hb
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).mul_bdd
    (c := C) (hf.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hC t ht

theorem m8 :
    (∀ (f : ℝ → ℝ) (d p : ℝ), ContinuousOn f (Ioi 0) → (∃ C, ∀ t > 0, |f t| ≤ C) →
      0 < d → 0 < p →
      IntegrableOn (fun t => exp (-p*t) * f t) (Ioi 0) ∧
      IntegrableOn (fun t => exp (-p*t) * f (t-d)) (Ioi d) ∧
      (∫ t in Ioi d, exp (-p*t) * f (t-d)) = exp (-p*d) * price f p) ∧
    (∀ n : ℕ, (∀ t ∈ Ico (2*(n:ℝ)) (2*n+1), onOff t = 1) ∧
      (∀ t ∈ Ico (2*(n:ℝ)+1) (2*n+2), onOff t = 0)) ∧
    (∀ p : ℝ, 0 < p → IntegrableOn (fun t => exp (-p*t) * onOff t) (Ioi 0) ∧
      price onOff p = 1/(p*(1+exp (-p)))) ∧
    Tendsto (fun p => price onOff p / (1/(2*p))) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_,?_,fun p hp => ⟨onOff_integrable p hp,onOff_price p hp⟩,?_⟩
  · intro f d p hf hb _ hp
    have hi := integrable f p hp hf hb
    refine ⟨hi,?_,delay f d p⟩
    rw [← (measurePreserving_add_right volume d).integrableOn_comp_preimage
      (MeasurableEquiv.addRight d).measurableEmbedding,
      show (fun x => x+d) ⁻¹' Ioi d = Ioi 0 by ext; simp]
    have hEq : (fun t : ℝ => exp (-p * t) * f (t-d)) ∘ (fun x => x+d) =
        (fun t => exp (-p*d) * (exp (-p*t) * f t)) := by
      ext t
      simp only [Function.comp_apply, add_sub_cancel_right, mul_add, exp_add]
      ring
    rw [hEq]
    exact hi.const_mul _
  · intro n
    constructor
    · intro t ht
      have he : ⌊t⌋ = 2*(n:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ht)
      simp [onOff,he]
    · intro t ht
      have he : ⌊t⌋ = 2*(n:ℤ)+1 := Int.floor_eq_iff.mpr (by
        push_cast; exact ⟨ht.1, by linarith [ht.2]⟩)
      unfold onOff
      rw [he]
      simp [Int.add_emod]
  · have ht : Tendsto (fun p : ℝ => 2/(1+exp (-p))) (𝓝 0) (𝓝 1) := by
      have h : Continuous (fun p : ℝ => 2/(1+exp (-p))) := by fun_prop (disch := intro x; positivity)
      have ht := h.continuousAt (x := 0) |>.tendsto
      norm_num at ht
      exact ht
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp' : 0 < p := hp
    rw [onOff_price p hp']
    field_simp

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Shift
end
