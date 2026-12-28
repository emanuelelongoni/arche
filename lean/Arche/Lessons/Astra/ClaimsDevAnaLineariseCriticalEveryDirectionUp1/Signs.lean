import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Signs

noncomputable def q (A B C s t : ℝ) := A*s^2 + 2*B*s*t + C*t^2
lemma complete (A B C s t : ℝ) :
    A*q A B C s t = (A*s+B*t)^2 + (A*C-B^2)*t^2 := by unfold q; ring

lemma positive (A B C : ℝ) :
    (∀ s t, s ≠ 0 ∨ t ≠ 0 → 0 < q A B C s t) ↔ 0 < A ∧ 0 < A*C-B^2 := by
  constructor
  · intro h
    have a : 0 < A := by simpa [q] using h 1 0 (Or.inl one_ne_zero)
    have b := h (-B) A (Or.inr a.ne')
    rw [show q A B C (-B) A = A*(A*C-B^2) by unfold q; ring] at b
    exact ⟨a,pos_of_mul_pos_right b a.le⟩
  · rintro ⟨ha,hd⟩ s t ne
    by_cases ht : t = 0
    · have hs := ne.resolve_right (not_not.mpr ht)
      simpa [q,ht] using mul_pos ha (sq_pos_of_ne_zero hs)
    · apply pos_of_mul_pos_right _ ha.le
      rw [complete]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero ht))

theorem signs (A B C : ℝ) :
    ((∀ s t, s ≠ 0 ∨ t ≠ 0 → 0 < q A B C s t) ↔ 0 < A ∧ 0 < A*C-B^2) ∧
    ((∀ s t, s ≠ 0 ∨ t ≠ 0 → q A B C s t < 0) ↔ A < 0 ∧ 0 < A*C-B^2) ∧
    (((∃ s t, 0 < q A B C s t) ∧ (∃ s t, q A B C s t < 0)) ↔ A*C-B^2 < 0) := by
  refine ⟨positive A B C, ?_, ?_⟩
  · have e (s t) : q (-A) (-B) (-C) s t = -q A B C s t := by unfold q; ring
    simpa only [e,neg_mul_neg,neg_sq,neg_pos] using positive (-A) (-B) (-C)
  constructor
  · rintro ⟨⟨s,t,h⟩,⟨x,y,k⟩⟩
    by_contra! d
    have nn (u v) : 0 ≤ A*q A B C u v := by rw [complete]; positivity
    have hz : A = 0 := by
      rcases lt_trichotomy A 0 with a|a|a
      · exact ((nn s t).not_gt (mul_neg_of_neg_of_pos a h)).elim
      · exact a
      · exact ((nn x y).not_gt (mul_neg_of_pos_of_neg a k)).elim
    subst A
    have hb : B = 0 := by nlinarith [sq_nonneg B]
    subst B
    simp [q] at h k
    rcases le_total C 0 with c|c
    · exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg c (sq_nonneg t))) h
    · exact (not_lt.mpr (mul_nonneg c (sq_nonneg y))) k
  · intro d
    have e : q A B C 1 0 = A := by simp [q]
    have w : q A B C (-B) A = A*(A*C-B^2) := by unfold q; ring
    rcases lt_trichotomy A 0 with a|a|a
    · exact ⟨⟨-B,A,w.symm ▸ mul_pos_of_neg_of_neg a d⟩,⟨1,0,e.symm ▸ a⟩⟩
    · subst A
      have b : B ≠ 0 := by intro h; simp [h] at d
      have v (z : ℝ) : q 0 B C ((z-C)/(2*B)) 1 = z := by unfold q; field_simp; ring
      exact ⟨⟨_,1, (v 1).symm ▸ one_pos⟩,⟨_,1, (v (-1)).symm ▸ neg_one_lt_zero⟩⟩
    · exact ⟨⟨1,0,e.symm ▸ a⟩,⟨-B,A,w.symm ▸ mul_neg_of_pos_of_neg a d⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Signs
