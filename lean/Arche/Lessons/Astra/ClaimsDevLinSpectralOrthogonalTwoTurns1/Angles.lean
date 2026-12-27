import Arche.Drills.Items.TwoTurns

namespace Arche.Lessons.Astra.ClaimsDevLinSpectralOrthogonalTwoTurns1.Angles
open Matrix Real Arche.Lessons.Linear.EulerRotation Arche.Drills.Items.TwoTurns

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def Angle (A : Mat) (t : ℝ) := t ∈ Set.Icc 0 π ∧ ∃ u, TurnAbout A u t

lemma exists_angle (C : Mat) (hc : C ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ t, Angle C t := by
  obtain ⟨u, hu, fix⟩ := fixedUnit C hc
  obtain ⟨_, _, _, t, tr, _⟩ := rotation C hc u hu fix
  obtain ⟨orth, hd⟩ := mem_specialOrthogonalGroup_iff.mp hc
  have nz : u ≠ 0 := by intro h; simp [h] at hu
  have tr' : C.trace = 1 + 2 * cos (arccos (cos t)) := by
    rw [cos_arccos (neg_one_le_cos t) (cos_le_one t), tr]
  obtain ⟨c,h⟩ := turn_of_fixed ((mem_orthogonalGroup_iff' _ _).mp orth) hd nz fix tr'
  exact ⟨_, ⟨arccos_nonneg _, arccos_le_pi _⟩, _, h⟩

theorem certificate (A B : Mat) (ha : A ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hb : B ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (A*B).trace = (B*A).trace ∧
    (∃ t, Angle (A*B) t) ∧ (∃ s, Angle (B*A) s) ∧
    ∀ t s, Angle (A*B) t → Angle (B*A) s → t = s := by
  have tr := trace_mul_comm A B
  refine ⟨tr, exists_angle _ (Submonoid.mul_mem _ ha hb),
    exists_angle _ (Submonoid.mul_mem _ hb ha), ?_⟩
  rintro t s ⟨⟨ht, ht'⟩, u, hu⟩ ⟨⟨hs, hs'⟩, v, hv⟩
  have e : cos t = cos s := by linarith [hu.facts.2.2, hv.facts.2.2]
  exact (arccos_cos ht ht').symm.trans ((congrArg arccos e).trans (arccos_cos hs hs'))

end Arche.Lessons.Astra.ClaimsDevLinSpectralOrthogonalTwoTurns1.Angles
