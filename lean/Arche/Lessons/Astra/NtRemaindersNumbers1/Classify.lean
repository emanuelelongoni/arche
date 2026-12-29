import Arche.Lessons.Astra.NtRemaindersNumbers1.Diagonals
import Arche.Lessons.Astra.NtRemaindersNumbers1.Flat

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Classify
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset
open Arche.Lessons.Astra.NtRemaindersNumbers1 Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
open Arche.Lessons.Astra.NtRemaindersNumbers1.Region
open Arche.Lessons.Astra.NtRemaindersNumbers1.Average
open Arche.Lessons.Astra.NtRemaindersNumbers1.Diagonals


variable {P : Form} {g : Numbering}


/-- With positive step, the integer values on each row have no room
between runs in the same congruence class. -/
theorem forward (h : Fits P g) (gt : g (0,1) < g (1,0)) :
    ∀ x y, P.val x y = (x+y)*(x+y+1)/2+x := by
  obtain ⟨a,b,c⟩ := Flat.flat h
  let δ := g (1,0) - g (0,1)
  let k := 2*h.data.V-1
  have d : P.d-P.e = (δ:ℝ) := by
    unfold δ
    rw [Nat.cast_sub gt.le,h _ _,h _ _]
    simp [Form.val,Form.Q,Form.L,a,c]
  have e : (k : ℝ) = 2*P.e := by
    unfold k
    push_cast
    rw [h.data.v, c]
    ring
  have r : Law g δ k := by
    refine ⟨Nat.sub_pos_of_lt gt,?_,?_⟩
    · intro x y
      apply Nat.cast_injective (R := ℝ)
      unfold β
      push_cast
      rw [h _ _,h _ _,← d]
      push_cast
      unfold Form.val Form.Q Form.L
      rw [a,b,c]
      ring
    · intro s t
      apply Int.cast_injective (α := ℝ)
      unfold β
      push_cast
      rw [h _ _,h _ _,e]
      push_cast
      unfold Form.val Form.Q Form.L
      rw [c]
      ring
  obtain ⟨d1,e1⟩ := Diagonals.step r ⟨h.data.V,rfl⟩
  rw [d1,e1] at r
  have f : P.f = 0 := by rw [← h.zero,origin r,Nat.cast_zero]
  rw [d1,Nat.cast_one] at d
  rw [e1,Int.cast_one] at e
  intro x y
  unfold Form.val Form.Q Form.L
  rw [a,b,c,f,show P.e=1/2 by linarith,show P.d=3/2 by linarith]
  ring

theorem classify (h : Fits P g) :
    (∀ x y, P.val x y = (x+y)*(x+y+1)/2 + x) ∨
    (∀ x y, P.val x y = (x+y)*(x+y+1)/2 + y) := by
  rcases lt_trichotomy (g (0,1)) (g (1,0)) with a|e|b
  · exact .inl (forward h a)
  · have := g.injective e
    simp at this
  · right
    intro x y
    have eq := forward h.swap b y x
    rwa [Form.swap_val,add_comm y x] at eq
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Classify

