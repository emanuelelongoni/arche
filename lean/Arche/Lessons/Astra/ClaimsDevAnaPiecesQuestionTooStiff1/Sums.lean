import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Grid

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Sums

open Finset

def zero (m : ℕ) (v : Grid.Field) : Prop :=
  ∀ i ≤ m, v i 0 = 0 ∧ v i m = 0 ∧ v 0 i = 0 ∧ v m i = 0

noncomputable def stiffness (v w : Grid.Field) (i j : ℕ) : ℝ :=
  ((v (i+1) j - v i j)*(w (i+1) j - w i j) +
   (v i (j+1) - v i j)*(w i (j+1) - w i j) +
   (v (i+1) (j+1) - v i (j+1))*(w (i+1) (j+1) - w i (j+1)) +
   (v (i+1) (j+1) - v (i+1) j)*(w (i+1) (j+1) - w (i+1) j)) / 2

noncomputable def load (m : ℕ) (w : Grid.Field) (i j : ℕ) : ℝ :=
  (2*w i j+w (i+1) j+w i (j+1)+2*w (i+1) (j+1))/(6*(m:ℝ)^2)

private lemma shift {m : ℕ} (hm : 0 < m) (f w : ℕ → ℝ) (h0 : w 0 = 0) (h1 : w m = 0)
    {a : ℕ} (ha : a ≤ 1) :
    (∑ i ∈ range m, f i * w (i+a)) =
      ∑ i ∈ range (m-1), f (i+(1-a)) * w (i+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  interval_cases a
  · rw [sum_range_succ']
    simp [h0]
  · rw [sum_range_succ]
    simp [h1]

private lemma corner {m : ℕ} (hm : 0 < m) {w : Grid.Field} (hw : zero m w)
    (f : Grid.Field) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (∑ i ∈ range m, ∑ j ∈ range m, f i j * w (i+a) (j+b)) =
    ∑ i ∈ range (m-1), ∑ j ∈ range (m-1), f (i+(1-a)) (j+(1-b)) * w (i+1) (j+1) := by
  have h (i) (hi : i ∈ range m) :=
    shift hm (f i) (w (i+a)) (hw (i+a) (by grind)).1 (hw (i+a) (by grind)).2.1 hb
  rw [sum_congr rfl h, sum_comm, sum_comm (s := range (m-1)) (t := range (m-1))]
  apply sum_congr rfl
  intro j hj
  have hj' := hw (j+1) (by grind)
  exact shift hm (fun i => f i (j+(1-b))) (fun i => w i (j+1)) hj'.2.2.1 hj'.2.2.2 ha

private lemma assemble {m : ℕ} (hm : 0 < m) {w : Grid.Field} (hw : zero m w)
    (cell a b c d : Grid.Field)
    (hc : ∀ i j, cell i j = a i j*w (i+0) (j+0) + b i j*w (i+1) (j+0) +
      c i j*w (i+0) (j+1) + d i j*w (i+1) (j+1))
    (hn : ∀ i < m-1, ∀ j < m-1, a (i+1) (j+1) + b i (j+1) + c (i+1) j + d i j =
      1 / (m:ℝ)^2) :
    (∑ i ∈ range m, ∑ j ∈ range m, cell i j) = Grid.vol m w := by
  simp only [hc, sum_add_distrib]
  rw [corner hm hw a 0 0 (by decide) (by decide), corner hm hw b 1 0 (by decide) (by decide),
    corner hm hw c 0 1 (by decide) (by decide), corner hm hw d 1 1 (by decide) (by decide)]
  simp only [Grid.vol, ← sum_add_distrib, ← add_mul, Nat.sub_self, Nat.sub_zero,
    Nat.add_zero, sum_div]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hn i (mem_range.mp hi) j (mem_range.mp hj)]
  ring

theorem volume {m : ℕ} (hm : 0 < m) {w : Grid.Field} (hw : zero m w) :
    (∑ i ∈ range m, ∑ j ∈ range m, load m w i j) = Grid.vol m w := by
  refine assemble hm hw _ (fun _ _ => 2/(6*(m:ℝ)^2)) (fun _ _ => 1/(6*(m:ℝ)^2))
    (fun _ _ => 1/(6*(m:ℝ)^2)) (fun _ _ => 2/(6*(m:ℝ)^2)) ?_ ?_
  · intros
    unfold load
    simp only [Nat.add_zero]
    ring
  · intros
    ring

theorem weak {m : ℕ} (hm : 0 < m) {v w : Grid.Field} (hv : Grid.Solves m v) (hw : zero m w) :
    (∑ i ∈ range m, ∑ j ∈ range m, stiffness v w i j) = Grid.vol m w := by
  refine assemble hm hw _
    (fun i j => (2*v i j - v (i+1) j - v i (j+1))/2)
    (fun i j => (2*v (i+1) j - v i j - v (i+1) (j+1))/2)
    (fun i j => (2*v i (j+1) - v i j - v (i+1) (j+1))/2)
    (fun i j => (2*v (i+1) (j+1) - v (i+1) j - v i (j+1))/2) ?_ ?_
  · intros
    unfold stiffness
    simp only [Nat.add_zero]
    ring
  · intro i hi j hj
    rw [← hv.2 i hi j hj]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Sums
