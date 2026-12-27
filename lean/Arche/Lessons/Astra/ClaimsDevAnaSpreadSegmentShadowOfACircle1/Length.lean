import Mathlib

open Real Set MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Length

lemma half {t : ℝ} (ht : t ∈ Icc 0 π) :
    cos t ∈ Icc (-1/2) (1/2) ↔ t ∈ Icc (π/3) (2*π/3) := by
  have a : π / 3 ∈ Icc (0:ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have b : 2 * π / 3 ∈ Icc (0:ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three]
    ring
  rw [mem_Icc, mem_Icc, ← e, ← cos_pi_div_three, strictAntiOn_cos.le_iff_ge b ht,
    strictAntiOn_cos.le_iff_ge ht a, and_comm]

lemma arcs :
    {t ∈ Icc (0 : ℝ) (2*π) | cos t ∈ Icc (-1/2) (1/2)} =
      Icc (π/3) (2*π/3) ∪ Icc (4*π/3) (5*π/3) := by
  have hp := pi_pos
  ext t
  simp only [Set.mem_ofPred_eq,mem_union]
  by_cases ht : t ∈ Icc 0 (2*π)
  · rw [and_iff_right ht]
    rcases le_total t π with h|h
    · rw [half ⟨ht.1,h⟩,or_iff_left (show t ∉ Icc (4*π/3) (5*π/3) by
        intro e; linarith [e.1])]
    · rw [← cos_two_pi_sub t, half ⟨by linarith [ht.2], by linarith⟩,
        or_iff_right (show t ∉ Icc (π/3) (2*π/3) by intro e; linarith [e.2])]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  · constructor
    · exact fun h => (ht h.1).elim
    · rintro (⟨a,b⟩|⟨a,b⟩) <;> exact (ht ⟨by linarith, by linarith⟩).elim

theorem certificate :
    volume {t ∈ Icc (0 : ℝ) (2*π) | cos t ∈ Icc (-1/2) (1/2)} =
      ENNReal.ofReal (2*π/3) := by
  have d : Disjoint (Icc (π/3) (2*π/3)) (Icc (4*π/3) (5*π/3)) :=
    Set.disjoint_left.mpr fun _ h k => by linarith [h.2,k.1,pi_pos]
  rw [arcs, measure_union d measurableSet_Icc, volume_Icc, volume_Icc,
    ← ENNReal.ofReal_add (by linarith [pi_pos]) (by linarith [pi_pos])]
  congr 1
  ring

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Length
