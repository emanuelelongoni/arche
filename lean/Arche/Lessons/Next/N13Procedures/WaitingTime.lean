import Arche.Lessons.Next.N13Procedures.Exceptions

namespace Arche.Lessons.Next.N13Procedures.WaitingTime
open Arche.Lessons.Undecidable.Universal Arche.Lessons.Undecidable.Halting
open Reducible Exceptions

/-- `φ e x` stops within `t` steps: the clock `T(e,x,t)` is positive. -/
def StopsWithin (e x t : ℕ) : Prop := 0 < clock ((e, x), t)

/-- The programs that stop in time. -/
def inTime (w : ℕ → ℕ) : Set ℕ := {e | StopsWithin e e (w e)}

/-- Step 1: one can compute `T(e,e,w(e))` for every `e`. -/
theorem inTime_dec {w : ℕ → ℕ} (hw : Computable w) : DecSet (inTime w) := by
  have hc : Computable fun e => clock ((e, e), w e) :=
    timed.1.to_comp.comp ((Computable.id.pair Computable.id).pair hw)
  exact decSet_iff.mpr ⟨fun e => decide (0 < clock ((e, e), w e)),
    Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hc,
    fun e => by simp [inTime, StopsWithin]⟩

/-- Step 1: a positive value `y+1` of the clock gives the value `y` of `φ e e`. -/
theorem inTime_subset (w : ℕ → ℕ) : inTime w ⊆ {e | K e} := by
  intro e he
  obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp he)
  exact (timed.2.2.2.1 e e (w e) y hy).fst

/-- logic.procedures.waiting-time.proof. For every total computable `w` there are infinitely many
`e` in `K` such that `φ e e` does not stop within `w e` steps. -/
theorem waiting_time (w : ℕ → ℕ) (hw : Computable w) :
    {e | K e ∧ ¬ StopsWithin e e (w e)}.Infinite := by
  intro hfin
  refine diagonal (finitely_many (S' := {e | K e}) (inTime_dec hw) (hfin.subset ?_))
  rintro e (⟨h, h'⟩ | h)
  · exact (h' (inTime_subset w h)).elim
  · exact h

end Arche.Lessons.Next.N13Procedures.WaitingTime
