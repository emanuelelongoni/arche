import Arche.Lessons.First.W5Near.OnePoint

namespace Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Lamps

open Arche.Lessons.First.W5Near.OnePoint Filter Topology

def Extends (f : X → ℝ) : Prop := ∃ F : Y → ℝ, Continuous F ∧ ∀ m, F (i m) = f m

theorem iff_limit (f : X → ℝ) : Extends f ↔ ∃ c, HasLimit f c :=
  onePoint.2.2.2.2 f

theorem finite_changes (f g : X → ℝ) (h : Set.Finite {m | f m ≠ g m}) :
    (Extends f ↔ Extends g) ∧ ∀ c, HasLimit f c ↔ HasLimit g c := by
  obtain ⟨B,hB⟩ := (h.image fun m : X => m.1).bddAbove
  have same (m : X) (hm : B < m.1) : f m = g m := by
    by_contra ne
    exact hm.not_ge (hB ⟨m,ne,rfl⟩)
  have both (c : ℝ) : HasLimit f c ↔ HasLimit g c := by
    constructor
    · intro lim ε pos
      obtain ⟨M, hM⟩ := lim ε pos
      refine ⟨max M (B+1), fun m hm => ?_⟩
      rw [← same m (le_of_max_le_right hm)]
      exact hM m (le_of_max_le_left hm)
    · intro lim ε pos
      obtain ⟨M, hM⟩ := lim ε pos
      refine ⟨max M (B+1), fun m hm => ?_⟩
      rw [same m (le_of_max_le_right hm)]
      exact hM m (le_of_max_le_left hm)
  exact ⟨(iff_limit f).trans ((exists_congr both).trans (iff_limit g).symm), both⟩

noncomputable def tenth (m : X) : ℝ := if 10 ∣ m.1 then 1 else 0

theorem no_tenth : ¬ ∃ c, HasLimit tenth c := by
  rintro ⟨c, lim⟩
  obtain ⟨M,hM⟩ := lim (1/2) (by norm_num)
  have a := hM ⟨10*M+10, by omega⟩ (by simp only; omega)
  have b := hM ⟨10*M+11, by omega⟩ (by simp only; omega)
  simp only [tenth, ite_eq_left (show 10 ∣ 10*M+10 by omega),
    ite_eq_right (show ¬ 10 ∣ 10*M+11 by omega), abs_lt] at a b
  linarith

theorem restricted {g : ℕ → ℝ} {c : ℝ} (h : HasLimit (fun m => g m.1) c) :
    Tendsto g atTop (𝓝 c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨M,hM⟩ := h ε pos
  refine ⟨M+1, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact hM ⟨n,by omega⟩ (by simp only; omega)

end Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Lamps
