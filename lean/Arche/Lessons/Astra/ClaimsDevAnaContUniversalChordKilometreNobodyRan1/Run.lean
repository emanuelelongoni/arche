import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaContUniversalChordKilometreNobodyRan1.Run
open Set

theorem certificate (T : ℝ → ℝ) (ht : ContinuousOn T (Icc 0 (5/2)))
    (m : ℝ) (mean : m = (T (5/2) - T 0)/(5/2))
    (avoid : ∀ x ∈ Icc (0:ℝ) (3/2), T (x+1) - T x ≠ m) :
    ((∀ x ∈ Icc (0:ℝ) (3/2), T (x+1) - T x < m) ∧ m/2 < T (5/2) - T 2) ∨
    ((∀ x ∈ Icc (0:ℝ) (3/2), m < T (x+1) - T x) ∧ T (5/2) - T 2 < m/2) := by
  let D := Icc (0:ℝ) (3/2)
  let F := fun x => T (x+1) - T x
  have hc : ContinuousOn F D := by
    have a : ContinuousOn (fun x => T (x+1)) D := by
      apply ht.comp (continuous_id.add continuous_const |>.continuousOn)
      rintro x ⟨l,r⟩
      change (0:ℝ) ≤ x+1 ∧ x+1 ≤ 5/2
      constructor <;> linarith
    exact a.sub (ht.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have no (x y : ℝ) (a : x ∈ D) (b : y ∈ D) (l : F x ≤ m) (r : m ≤ F y) : False := by
    obtain ⟨z,hz,e⟩ := isPreconnected_Icc.intermediate_value₂ a b hc
      (continuousOn_const (c := m)) l r
    exact avoid z hz e
  have z : (0:ℝ) ∈ D := by norm_num [D]
  have o : (1:ℝ) ∈ D := by norm_num [D]
  rcases lt_or_gt_of_ne (avoid 0 z) with h|h
  · have a : ∀ x ∈ D, F x < m := fun x hx => lt_of_not_ge (no 0 x z hx h.le)
    refine Or.inl ⟨a,?_⟩
    have b := a 1 o
    norm_num [F] at b h
    linarith
  · have a : ∀ x ∈ D, m < F x := fun x hx => lt_of_not_ge fun e => no x 0 hx z e h.le
    refine Or.inr ⟨a,?_⟩
    have b := a 1 o
    norm_num [F] at b h
    linarith
end Arche.Lessons.Astra.ClaimsDevAnaContUniversalChordKilometreNobodyRan1.Run
