import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Examples

open Set

noncomputable section

/-- Position, written with min and max so that the joins are continuous. -/
def s (t : ℝ) : ℝ := min (t / 4.5) 1 + max ((t - 5.5) / 4.5) 0

def T (x : ℝ) : ℝ := if x ≤ 1 then 4.5 * x else 4.5 * x + 1

private lemma before {t : ℝ} (h : t ≤ 4.5) : s t = t / 4.5 := by
  unfold s
  rw [min_eq_left (by field_simp; linarith), max_eq_right (by field_simp; linarith), add_zero]

private lemma rest {t : ℝ} (h : t ∈ Icc (4.5:ℝ) 5.5) : s t = 1 := by
  unfold s
  rw [min_eq_right (by field_simp; linarith [h.1]), max_eq_right (by field_simp; linarith [h.2]), add_zero]

private lemma after {t : ℝ} (h : 5.5 ≤ t) : s t = 1 + (t - 5.5) / 4.5 := by
  unfold s
  rw [min_eq_right (by field_simp; linarith), max_eq_left (by field_simp; linarith)]

theorem m1 :
    (∀ t ∈ Icc (0:ℝ) 4.5, s t = t / 4.5) ∧
    (∀ t ∈ Icc (4.5:ℝ) 5.5, s t = 1) ∧
    (∀ t ∈ Icc (5.5:ℝ) 10, s t = 1 + (t - 5.5) / 4.5) ∧
    ContinuousOn s (Icc 0 10) ∧
    (∀ x ∈ Icc (0:ℝ) 2, IsLeast {t ∈ Icc (0:ℝ) 10 | s t = x} (T x)) ∧
    (∀ x ∈ Icc (0:ℝ) 1, T x = 4.5*x) ∧
    (∀ x ∈ Ioc (1:ℝ) 2, T x = 4.5*x + 1) ∧
    T 1 - T 0 = 4.5 ∧ (∀ x ∈ Ioc (0:ℝ) 1, T (x+1) - T x = 5.5) ∧
    s 5 - s 0 = 1 ∧ (∀ x ∈ Icc (0:ℝ) 2, s (T x) = x) ∧
    (∀ t ∈ Icc (4.5:ℝ) 5.5, T (s t) = 4.5) := by
  have inv (x : ℝ) : s (T x) = x := by
    unfold T
    split
    · rw [before (by linarith)]; ring
    · rw [after (by linarith)]; ring
  refine ⟨fun _ h => before h.2, fun _ => rest, fun _ h => after h.1,
    (show Continuous s by unfold s; fun_prop).continuousOn, ?_,
    fun _ h => ite_eq_left h.2, fun _ h => ite_eq_right (not_le.mpr h.1),
    by norm_num [T], ?_, by norm_num [s], fun x _ => inv x, ?_⟩
  · rintro x ⟨hx,hx'⟩
    refine ⟨⟨?_,inv x⟩, ?_⟩
    · unfold T
      split <;> constructor <;> linarith
    · rintro t ⟨_,he⟩
      rcases le_or_gt t 4.5 with h|h
      · rw [before h] at he
        field_simp at he
        rw [T, ite_eq_left (by linarith)]
        linarith
      rcases le_or_gt t 5.5 with h'|h'
      · rw [rest ⟨h.le,h'⟩] at he
        rw [T, ite_eq_left (by linarith)]
        linarith
      · rw [after h'.le] at he
        field_simp at he
        rw [T, ite_eq_right (by linarith)]
        linarith
  · rintro x ⟨hx,hx'⟩
    rw [T, T, ite_eq_right (by linarith), ite_eq_left hx']
    ring
  · intro t ht
    rw [rest ht]
    norm_num [T]

def pieces : Set ℝ := Ico 0 1 ∪ Icc 2 3

def f (x : ℝ) := min x 1 + max (x - 2) 0

def back (y : ℝ) := if y < 1 then y else y + 1

theorem m3 :
    (∀ x ∈ Ico (0:ℝ) 1, f x = x) ∧ (∀ x ∈ Icc (2:ℝ) 3, f x = x - 1) ∧
    ContinuousOn f pieces ∧ StrictMonoOn f pieces ∧ f '' pieces = Icc 0 2 ∧
    InvOn back f pieces (Icc 0 2) ∧ ¬ ContinuousWithinAt back (Icc 0 2) 1 := by
  have lo (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : f x = x := by
    rw [f, min_eq_left hx.2.le, max_eq_right (by linarith [hx.2]), add_zero]
  have hi (x : ℝ) (hx : x ∈ Icc (2:ℝ) 3) : f x = x - 1 := by
    rw [f, min_eq_right (by linarith [hx.1]), max_eq_left (by linarith [hx.1])]
    ring
  have ri (y : ℝ) (hy : y ∈ Icc (0:ℝ) 2) : back y ∈ pieces ∧ f (back y) = y := by
    unfold back
    split
    · have h : y ∈ Ico (0:ℝ) 1 := ⟨hy.1, by assumption⟩
      exact ⟨Or.inl h, lo y h⟩
    · have h : y + 1 ∈ Icc (2:ℝ) 3 := ⟨by linarith, by linarith [hy.2]⟩
      exact ⟨Or.inr h, by rw [hi _ h]; ring⟩
  refine ⟨lo, hi, (show Continuous f by unfold f; fun_prop).continuousOn, ?_,
    Subset.antisymm ?_ (fun y hy => ⟨_,(ri y hy).1,(ri y hy).2⟩),
    ⟨?_, fun y hy => (ri y hy).2⟩, ?_⟩
  · rintro x (hx|hx) y (hy|hy) hxy
    · rwa [lo x hx,lo y hy]
    · rw [lo x hx,hi y hy]; linarith [hx.2,hy.1]
    · linarith [hx.1,hy.2]
    · rw [hi x hx,hi y hy]; linarith
  · rintro _ ⟨x,hx,rfl⟩
    rcases hx with hx|hx
    · rw [lo x hx]; exact ⟨hx.1, by linarith [hx.2]⟩
    · rw [hi x hx]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro x (hx|hx)
    · rw [lo x hx,back,ite_eq_left hx.2]
    · rw [hi x hx,back,ite_eq_right (by linarith [hx.1])]; ring
  · intro hc
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
    obtain ⟨y,hy,h1⟩ := exists_between (show max 0 (1 - δ) < 1 by
      exact max_lt zero_lt_one (by linarith))
    rw [max_lt_iff] at hy
    have h := hd (show y ∈ Icc (0:ℝ) 2 from ⟨hy.1.le, by linarith⟩)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2])
    rw [back, ite_eq_left h1, back, ite_eq_right (lt_irrefl _), Real.dist_eq, abs_lt] at h
    linarith [h.1]

end

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Examples
