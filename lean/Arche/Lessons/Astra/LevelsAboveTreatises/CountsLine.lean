import Arche.Lessons.Astra.LevelsAboveTreatises.CountsPoints

namespace Arche.Lessons.Astra.LevelsAboveTreatises.CountsLine

open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Finset
noncomputable section

abbrev Nodes (m l : ℕ) := Option (Arm ![m,m,l])
abbrev Values (m l : ℕ) := Nodes m l → ℤ

variable {m l : ℕ}

/-- Differences on the long arm, beginning at the common knot and ending at zero. -/
def steps (x : Values m l) (i : Fin (l+1)) : ℤ := line x 2 i - line x 2 (i+1)

lemma last (x : Values m l) : line x 2 (l+1) = 0 := by simp [line]

lemma total (x : Values m l) : ∑ i, steps x i = x none := by
  unfold steps
  rw [Fin.sum_univ_eq_sum_range (fun i => line x 2 i - line x 2 (i+1))]
  have e (k : ℕ) : ∑ i ∈ range k, (line x 2 i - line x 2 (i+1)) =
      x none - line x 2 k := by
    induction k with
    | zero => simp [line]
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [e,last,sub_zero]

lemma squares (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, (f i - f (i+1))^2 = f 0^2 - f k^2 +
      2 * ∑ i ∈ range k, (f (i+1)^2 - f i * f (i+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,sum_range_succ]; ring

lemma squareSteps (x : Values m l) :
    ∑ i, steps x i ^ 2 = x none ^ 2 +
      2 * ∑ i ∈ range l, (line x 2 (i+1)^2 - line x 2 i * line x 2 (i+1)) := by
  unfold steps
  rw [Fin.sum_univ_eq_sum_range (fun i => (line x 2 i - line x 2 (i+1))^2),
    squares, sum_range_succ,last]
  simp [show line x 2 0 = x none by rfl]

def restore (d : Fin (l+1) → ℤ) (k : ℕ) :=
  ∑ i, if k ≤ i.val then d i else 0

def fromSteps (m : ℕ) (u v : ℤ) (d : Fin (l+1) → ℤ) : Values m l
  | none => restore d 0
  | some ⟨k,i⟩ => if k = 0 then u else if k = 1 then v else restore d (i.val+1)

lemma restored (m : ℕ) (u v : ℤ) (d : Fin (l+1) → ℤ) (i : ℕ) :
    line (fromSteps m u v d) 2 i = restore d i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i < l
    · simp [line, h, fromSteps]
    · have hz (j : Fin (l+1)) : ¬ i+1 ≤ j.val := by omega
      simp [line, h, restore,hz]

lemma recover (m : ℕ) (u v : ℤ) (d : Fin (l+1) → ℤ) : steps (fromSteps m u v d) = d := by
  funext i
  rw [steps, restored, restored, restore, restore, ← sum_sub_distrib,
    sum_eq_single i]
  · simp
  · intro j _ hj
    have e : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
    simp [e]
  · simp

lemma unique {x y : Values m l} (hm : m ≤ 1) (hd : steps x = steps y)
    (hu : line x 0 1 = line y 0 1) (hv : line x 1 1 = line y 1 1) : x = y := by
  have hc : x none = y none := by rw [← total, ← total, hd]
  have hl (k : ℕ) (hk : k ≤ l) : line x 2 k = line y 2 k := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      have h := congrFun hd ⟨k,by omega⟩
      change line x 2 k - line x 2 (k+1) = line y 2 k - line y 2 (k+1) at h
      rw [ih (by omega)] at h
      exact sub_left_inj.mp h
  funext i
  rcases i with _|⟨k,t⟩
  · exact hc
  rw [← line_succ, ← line_succ]
  fin_cases k
  · change Fin m at t
    rw [show t.val = 0 by omega]
    exact hu
  · change Fin m at t
    rw [show t.val = 0 by omega]
    exact hv
  · exact hl _ t.isLt

end
end Arche.Lessons.Astra.LevelsAboveTreatises.CountsLine
