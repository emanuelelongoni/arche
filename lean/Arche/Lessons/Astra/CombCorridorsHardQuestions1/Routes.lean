import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}

variable {D : List V → V → List V → Prop} {L M : List V} {n m : ℕ}

theorem concat (a : Steps D unitCost P L Q n) (b : Steps D unitCost Q M R m)
    (link : ∀ i ∈ L.getLast?, i ∉ M.head?) :
    Steps D unitCost P (L ++ M) R (n+m) := by
  induction a with
  | nil => simpa using b
  | @cons P Q T x xs s d w avoid ih =>
    rw [add_assoc,List.cons_append]
    refine .cons d (ih b ?_) ?_
    · intro i hi
      have ne : xs ≠ [] := last_ne hi
      exact link i (by rwa [List.getLast?_cons_of_ne_nil ne])
    · cases xs with
      | nil => exact link x rfl
      | cons => exact avoid

theorem single (d : D P x Q) : Steps D unitCost P [x] Q 1 :=
  .cons d (.nil _) (by simp)

theorem back (p : Tour G P) (r : Local G P L Q n) : Local G Q L.reverse P n := by
  induction r with
  | nil => exact .nil _
  | @cons P Q R x xs s d w avoid ih =>
    rw [List.reverse_cons,add_comm]
    apply concat (ih (jump_tour p d)) (single (jump_rev p d))
    intro i hi hx
    rw [List.getLast?_reverse] at hi
    have e : x = i := Option.some.inj hx
    exact avoid (e.symm ▸ hi)

theorem arrive (s : Root G u P) (r : Local G P L Q n) : Root G u Q := by
  induction r with
  | nil => exact s
  | cons d _ _ ih => exact ih ⟨jump_tour s.1 d,(jump_head d).trans s.2⟩

def Reach (G : SimpleGraph V) (P Q : List V) := ∃ L n, Local G P L Q n

/-- Prepending a door to a reduced walk either extends it or cancels
the first door. -/
theorem prepend (p : Tour G P) (d : Jump G P x Q) (w : Reach G Q R) :
    Reach G P R := by
  obtain ⟨L,n,a⟩ := w
  by_cases z : x ∈ L.head?
  · cases a with
    | nil => simp at z
    | @cons _ T _ y ys t e b _ =>
      have f : y = x := Option.some.inj z
      subst y
      obtain rfl := jump_uniq (jump_tour p d).simple (jump_rev p d) e
      exact ⟨_,_,b⟩
  · exact ⟨_,_,.cons d a z⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes

