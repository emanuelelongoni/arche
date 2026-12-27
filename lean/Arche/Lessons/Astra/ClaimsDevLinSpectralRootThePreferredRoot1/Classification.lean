import Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Basis
import Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Distinct
import Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Repeated
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Classification

open Matrix
open Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Basis

theorem certificate (T : M) (h : T.PosSemidef) :
    let l := h.1.eigenvalues 0
    let m := h.1.eigenvalues 1
    (l ≠ m → l ≠ 0 → m ≠ 0 → (roots T).ncard = 4) ∧
    (l ≠ m → l = 0 ∨ m = 0 → (roots T).ncard = 2) ∧
    (l = m → l ≠ 0 → (roots T).Infinite) ∧
    (T = 0 → roots T = {0}) := by
  intro l m
  have hl : 0 ≤ l := h.eigenvalues_nonneg 0
  have hm : 0 ≤ m := h.eigenvalues_nonneg 1
  obtain ⟨hc,hi⟩ := reduce T h
  refine ⟨fun ne a b => hc.trans ((Distinct.counts l m hl hm ne).1 a b),
    fun ne z => hc.trans ((Distinct.counts l m hl hm ne).2 z), ?_, ?_⟩
  · intro eq nz
    apply hi.mpr
    change (roots (diagonal ![l,m])).Infinite
    rw [← eq]
    exact Repeated.infinite l (lt_of_le_of_ne hl (Ne.symm nz))
  · intro hz
    rw [hz]
    ext R
    change (R.IsSymm ∧ R ^ 2 = 0) ↔ R = 0
    exact ⟨fun p => (Repeated.zero R p.1).mp p.2, by rintro rfl; simp [Matrix.IsSymm]⟩

end Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Classification
