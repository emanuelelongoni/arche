import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Continuity
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Flat
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Widths

open Real Set MeasureTheory Filter
open scoped Topology
open Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Shared

open Scale Continuity

lemma compare {A B : ℝ} (a : A ∈ Icc (0.4:ℝ) 0.8) (b : B ∈ Icc (0.4:ℝ) 0.8)
    (h : ∀ t ∈ Ioo (-1:ℝ) 1, K B t ≤ K A t) : period A ≤ period B := by
  rw [Scale.repr,Scale.repr]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (both (ok a)).1 (both (ok b)).1 ?_) two_pos.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact gm (ok b) ht (h t ht)

lemma twice : ∃ A B, Good A ∧ Good B ∧ A < B ∧ period A = period B := by
  have l : period 0.5 ≤ period 0.4 := by
    apply compare (by constructor <;> norm_num) (by constructor <;> norm_num)
    intro t ht
    have t1 : t^2 < 1 := by nlinarith [ht.1,ht.2]
    unfold K
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr t1.le)]
  have r : period 0.75 ≤ period 0.8 := by
    apply compare (by constructor <;> norm_num) (by constructor <;> norm_num)
    intro t _
    unfold K
    nlinarith [sq_nonneg (t^2)]
  rcases le_total (period 0.4) (period 0.8) with h|h
  · obtain ⟨B,hB,e⟩ := intermediate_value_Icc (by norm_num : (0.5:ℝ) ≤ 0.8)
      (cont.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨l,h⟩
    exact ⟨0.4,B,ok (by constructor <;> norm_num),ok ⟨by linarith [hB.1],hB.2⟩,
      by linarith [hB.1],e.symm⟩
  · obtain ⟨A,hA,e⟩ := intermediate_value_Icc' (by norm_num : (0.4:ℝ) ≤ 0.75)
      (cont.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨r,h⟩
    exact ⟨A,0.8,ok ⟨hA.1,by linarith [hA.2]⟩,ok (by constructor <;> norm_num),
      by linarith [hA.2],e⟩

theorem certificate :
    Flat.Claim ∧ (∀ A, Good A → Released A (period A)) ∧
    ∃ A B T, Good A ∧ Good B ∧ A < B ∧ Released A T ∧ Released B T := by
  obtain ⟨A,B,a,b,lt,eq⟩ := twice
  exact ⟨Flat.certificate,fun _ h => (both h).2,A,B,period B,a,b,lt,eq ▸ (both a).2,(both b).2⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Widths
