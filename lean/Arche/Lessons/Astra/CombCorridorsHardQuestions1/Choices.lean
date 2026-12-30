import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}

theorem prev (d : Jump G P x Q) (h : P.Nodup) {w} {T : List V}
    (e : P = T ++ [y,w]) : x ≠ y := by
  intro eq
  subst y
  obtain ⟨A,B,rfl,_,n,_⟩ := d
  have b := (split_unique h e).2
  rw [b] at n
  contradiction

theorem target (d : Jump G P x Q) {w} (e : P.getLast? = some w) : G.Adj x w := by
  obtain ⟨A,B,rfl,_,n,y,b,a⟩ := d
  rw [last_join _ (by simp),List.getLast?_cons_of_ne_nil (long n),b] at e
  exact Option.some.inj e ▸ a

theorem ends_differ (h : P.Nodup) (d : Jump G P x Q) : P.getLast? ≠ Q.getLast? := by
  obtain ⟨A,B,rfl,rfl,n,_⟩ := d
  have nd := (List.nodup_cons.mp h.of_append_right).2
  have ne := long n
  rw [last_join _ (by simp),last_join _ (by simp),List.getLast?_cons_of_ne_nil ne,
    List.getLast?_cons_of_ne_nil (by simpa using ne : B.reverse ≠ []),List.getLast?_reverse]
  cases B with
  | nil => contradiction
  | cons u L =>
    have nl : L ≠ [] := by rintro rfl; simp at n
    rw [List.getLast?_cons_of_ne_nil nl, List.head?_cons]
    intro e
    exact (List.nodup_cons.mp nd).1 (List.mem_of_mem_getLast? e)

theorem jump_ne (h : P.Nodup) (d : Jump G P x Q) : P ≠ Q :=
  fun e => ends_differ h d (congrArg List.getLast? e)

def choices (G : SimpleGraph V) (P : List V) := {x | ∃ Q, Jump G P x Q}

theorem count [Nontrivial V] (hp : Tour G P) (e : P.getLast? = some y) :
    (choices G P).ncard = (G.neighborSet y).ncard-1 := by
  obtain ⟨S,eq⟩ := List.getLast?_eq_some_iff.mp e
  have ne : S ≠ [] := by
    rintro rfl
    obtain ⟨x,n⟩ := exists_ne y
    exact n (by simpa [eq] using hp.all x)
  obtain ⟨T,eq'⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize S.getLast ne = z at eq'
  rw [eq',List.append_assoc] at eq
  change P = T ++ [z,y] at eq
  have adj : z ∈ G.neighborSet y :=
    (show G.Adj z y from ((eq ▸ hp.path : (T++[z,y]).IsChain G.Adj).right_of_append).rel).symm
  have set : choices G P = G.neighborSet y \ {z} := by
    ext x
    constructor
    · rintro ⟨Q,h⟩
      exact ⟨(target h e).symm,prev h hp.simple eq⟩
    · rintro ⟨(h : G.Adj y x),hx⟩
      obtain ⟨A,B,t⟩ := List.mem_iff_append.mp (hp.all x)
      rw [t,last_join _ (by simp)] at e
      have neB : B ≠ [] := by
        rintro rfl
        exact h.ne (Option.some.inj e).symm
      rw [List.getLast?_cons_of_ne_nil neB] at e
      refine ⟨_,A,B,t,rfl,?_,y,e,h.symm⟩
      by_contra! small
      obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp
        (show B.length = 1 from by have := List.length_pos_iff.mpr neB; omega)
      have we : w = y := Option.some.inj e
      subst w
      have len := congrArg List.length (t.symm.trans eq)
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      have l := (List.append_inj (t.symm.trans eq) (by omega)).2
      exact hx (List.cons.inj l).1
  rw [set,Set.ncard_sdiff_singleton_of_mem adj]
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices

