import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}

theorem ends_ne (nd : P.Nodup) (l : 2 ≤ P.length)
    (s : P.head? = some x) (t : P.getLast? = some y) : x ≠ y := by
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp s
  rw [List.getLast?_cons_of_ne_nil (by rintro rfl; simp at l)] at t
  exact fun h => (List.nodup_cons.mp nd).1 (h.symm ▸ List.mem_of_mem_getLast? t)

theorem size [Nontrivial V] (a : Tour G P) : 2 ≤ P.length := by
  cases P with
  | nil => obtain ⟨x⟩ := (inferInstance : Nonempty V); simpa using a.all x
  | cons x L =>
    obtain ⟨y,n⟩ := exists_ne x
    have mem := (List.mem_cons.mp (a.all y)).resolve_left n
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem pivot_deg [Finite V] (h : Tour G P) (d : Jump G P x Q) (hx : P.head? ≠ some x) :
    3 ≤ (G.neighborSet x).ncard := by
  obtain ⟨A,B,rfl,_,n,w,hw,e⟩ := d
  have na : A ≠ [] := by rintro rfl;exact hx rfl
  have na' := List.getLast?_eq_some_getLast na
  have nb := List.head?_eq_some_head (long n)
  have f : G.Adj (A.getLast na) x := across h.path na' rfl
  have g : G.Adj x (B.head (long n)) := h.path.right_of_append.rel_head? nb
  have nd := (List.nodup_cons.mp h.simple.of_append_right).2
  have dis := (List.nodup_append.mp h.simple).2.2 _ (List.getLast_mem na)
  have n1 := dis _ (List.mem_cons_of_mem _ (List.head_mem (long n)))
  have n2 := dis _ (List.mem_cons_of_mem _ (List.mem_of_mem_getLast? hw))
  have n3 := ends_ne nd n nb hw
  have fin : (G.neighborSet x).Finite :=
    Set.toFinite _
  have sub : {A.getLast na,B.head (long n),w} ⊆ G.neighborSet x := by
    intro z hz
    rcases hz with rfl|rfl|rfl
    · exact f.symm
    · exact g
    · exact e
  have le := Set.ncard_le_ncard sub fin
  rwa [show ({A.getLast na,B.head (long n),w} : Set V).ncard = 3 from
    Set.ncard_eq_three.mpr ⟨_,_,_,n1,n2,n3,rfl⟩] at le

theorem jump_ends (h : Tour G P) (d : Jump G P x Q)
    {A B : List V} (e : P = A ++ x::B) : Q = A ++ x::B.reverse ∧
    2 ≤ B.length ∧ Q.getLast? = B.head? := by
  obtain ⟨C,D,he,hq,l,_⟩ := d
  rw [e] at h he
  obtain ⟨rfl,rfl⟩ := split_unique h.simple he
  refine ⟨hq,l,?_⟩
  rw [hq,last_join _ (by simp),List.getLast?_cons_of_ne_nil (by simpa using long l),
    List.getLast?_reverse]
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips

