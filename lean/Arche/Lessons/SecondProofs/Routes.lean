import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Routes in the plane as lists of sides, and the number of pairs of sides that meet modulo 2. -/

namespace Arche.Lessons.SecondProofs.Routes

abbrev Plane := ℝ × ℝ

/-- Twice the signed area of the triangle `a b c`. It is zero exactly if the points lie on a line. -/
def det (a b c : Plane) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- No three different points of `D` lie on a line. -/
def General (D : Set Plane) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → a ≠ c → det a b c ≠ 0

lemma collinear_of_det {a b c : Plane} (hab : a ≠ b) (h : det a b c = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, c = t • (b - a) + a := by
    unfold det at h
    by_cases h1 : b.1 - a.1 = 0
    · have h2 : b.2 - a.2 ≠ 0 := fun h2 => hab (Prod.ext (by linarith) (by linarith))
      refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · have : (b.2 - a.2) * (c.1 - a.1) = 0 := by rw [h1] at h; linarith
        have := (mul_eq_zero.mp this).resolve_left h2
        simp [h1]; linarith
      · simp; field_simp; ring
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linarith
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  rintro p (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, by simpa using ht⟩

/-- The truth value of a proposition modulo 2. -/
noncomputable def bit (p : Prop) : ZMod 2 := open Classical in if p then 1 else 0

@[simp] lemma bit_true {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
@[simp] lemma bit_false {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit, h]
lemma bit_congr {p q : Prop} (h : p ↔ q) : bit p = bit q := by rw [propext h]
lemma twice (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- The two segments have a common point. -/
def Meet (s t : Plane × Plane) : Prop := (segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2).Nonempty

/-- The number `[σ, τ]` modulo 2, which is zero if one of the segments is a single point. -/
noncomputable def cr (s t : Plane × Plane) : ZMod 2 := bit (s.1 ≠ s.2 ∧ t.1 ≠ t.2 ∧ Meet s t)

lemma cr_swap (s t : Plane × Plane) : cr s t = cr t s :=
  bit_congr (by unfold Meet; rw [Set.inter_comm]; tauto)
lemma cr_flip (s : Plane × Plane) (x y : Plane) : cr s (x, y) = cr s (y, x) :=
  bit_congr (by simp only [Meet, segment_symm ℝ x y, ne_comm (a := x)])
@[simp] lemma cr_point (s : Plane × Plane) (x : Plane) : cr s (x, x) = 0 := by simp [cr, bit]

/-- The number of pairs of sides that meet, modulo 2. -/
noncomputable def count (L M : List (Plane × Plane)) : ZMod 2 :=
  (L.map fun s => (M.map fun t => cr s t).sum).sum

@[simp] lemma count_nil_left (M) : count [] M = 0 := rfl
@[simp] lemma count_nil_right (L) : count L [] = 0 := by simp [count]
@[simp] lemma count_append_left (L L' M) : count (L ++ L') M = count L M + count L' M := by
  simp [count]
@[simp] lemma count_append_right (L M M') : count L (M ++ M') = count L M + count L M' := by
  simp [count]
lemma count_cons_left (s L M) : count (s :: L) M = count [s] M + count L M :=
  count_append_left [s] L M
lemma count_cons_right (s L M) : count L (s :: M) = count L [s] + count L M :=
  count_append_right L [s] M
@[simp] lemma count_single (s t) : count [s] [t] = cr s t := by simp [count]
lemma count_swap (L M) : count L M = count M L := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [count_cons_left, count_cons_right, ih]
    congr 1
    simp [count, cr_swap s]

/-- The sum of the values of `g` at the ends of all sides. -/
def ends (g : Plane → ZMod 2) (L : List (Plane × Plane)) : ZMod 2 :=
  (L.map fun s => g s.1 + g s.2).sum

@[simp] lemma ends_append (g L M) : ends g (L ++ M) = ends g L + ends g M := by simp [ends]

/-- Every corner is an end of an even number of sides. A closed route has this property. -/
def Closed (L : List (Plane × Plane)) : Prop := ∀ g, ends g L = 0

end Arche.Lessons.SecondProofs.Routes
