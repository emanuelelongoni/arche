import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Delay
open Set MeasureTheory

theorem delay (x : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hc : ContinuousOn x (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ x t) (nonzero : ∃ t ∈ Icc 0 T, x t ≠ 0) :
    ∃ c ∈ Icc (0 : ℝ) T, (0 < x 0 → c = 0) ∧
      (x 0 = 0 → IsGreatest {d ∈ Icc 0 T | ∀ t ∈ Icc 0 d, x t = 0} c) ∧
      (∀ t ∈ Icc 0 c, (∫ s in (0:ℝ)..t, 2 * Real.sqrt (x s)) = 0) ∧
      (∀ t ∈ Ioc c T, 0 < ∫ s in (0:ℝ)..t, 2 * Real.sqrt (x s)) := by
  let f (s : ℝ) := 2 * Real.sqrt (x s)
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, f s
  have cf : ContinuousOn f (Icc 0 T) := continuousOn_const.mul hc.sqrt
  have cF : ContinuousOn F (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT]; exact cf.integrableOn_Icc)
  have pos (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (u : ℝ) (hu : u ∈ Icc 0 t)
      (hp : x u ≠ 0) : 0 < F t := by
    have hpu := (hn u ⟨hu.1,hu.2.trans htT⟩).lt_of_ne hp.symm
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0:ℝ)) ht continuousOn_const (cf.mono (Icc_subset_Icc_right htT))
      (fun s _ => by unfold f; positivity)
      ⟨u,hu,by unfold f; positivity⟩
    simpa [F] using h
  have zero (t : ℝ) (ht : 0 ≤ t) (hz : ∀ u ∈ Icc 0 t, x u = 0) : F t = 0 := by
    have eq : EqOn f (fun _ => 0) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      intro u hu
      simp [f,hz u hu]
    unfold F
    rw [intervalIntegral.integral_congr eq]
    simp
  let S := Icc 0 T ∩ F ⁻¹' {0}
  have comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨c,hcS,hmax⟩ := comp.exists_isMaxOn (f := id)
    ⟨0, left_mem_Icc.mpr hT, show F 0 = 0 by simp [F]⟩ continuousOn_id
  have cm : c ∈ Icc 0 T := hcS.1
  have cz : F c = 0 := hcS.2
  have before (h0 : x 0 = 0) : ∀ t ∈ Icc 0 c, x t = 0 := by
    intro t ht
    rcases cm.1.eq_or_lt with e|e
    · rwa [le_antisymm (ht.2.trans e.ge) ht.1]
    exact by_contra fun h => (pos c e cm.2 t ht h).ne' cz
  have start (h : 0 < x 0) : c = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) cm.1
    exact (pos c hp cm.2 0 (left_mem_Icc.mpr cm.1) h.ne').ne' cz
  refine ⟨c,cm,start,?_,?_,?_⟩
  · intro h
    exact ⟨⟨cm,before h⟩, fun d hd => hmax (show d ∈ S from ⟨hd.1,zero d hd.1.1 hd.2⟩)⟩
  · intro t ht
    rcases (hn 0 (left_mem_Icc.mpr hT)).eq_or_lt with h|h
    · exact zero t ht.1 fun u hu => before h.symm u ⟨hu.1,hu.2.trans ht.2⟩
    · rw [start h] at ht
      simp only [Icc_self,mem_singleton_iff] at ht
      rw [ht]; simp
  · intro t ht
    have pt := cm.1.trans_lt ht.1
    by_cases e : t = T
    · obtain ⟨u,hu,hp⟩ := nonzero
      exact pos t pt ht.2 u (e.symm ▸ hu) hp
    by_cases h : ∀ u ∈ Icc 0 t, x u = 0
    · exact False.elim (ht.1.not_ge (hmax (show t ∈ S from ⟨⟨pt.le,ht.2⟩,zero t pt.le h⟩)))
    push Not at h
    obtain ⟨u,hu,hp⟩ := h
    exact pos t pt ht.2 u hu hp

end Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Delay
