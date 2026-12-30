import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}


def pair (x y a b : V) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)

/-- Testing that a path avoids an edge just checks all consecutive
pairs, without choosing an orientation. -/
def used (L : List V) (x y : V) := ¬ L.IsChain (fun i j => ¬pair x y i j)

theorem used_iff (L : List V) (x y : V) :
    used L x y ↔ [x,y] <:+: L ∨ [y,x] <:+: L := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply (List.isChain_isInfix L).imp
    intro i j m e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hn (.inl m)
    · exact hn (.inr m)
  · rintro (m|m) h
    · exact (h.infix m).rel (.inl ⟨rfl,rfl⟩)
    · exact (h.infix m).rel (.inr ⟨rfl,rfl⟩)

theorem used_rev (L : List V) : used L.reverse = used L := by
  funext x y
  unfold used
  rw [List.isChain_reverse]
  have h : (fun a b => ¬pair x y b a) = (fun a b => ¬pair x y a b) := by
    funext a b; apply propext; unfold pair; tauto
  rw [h]

theorem used_join (s : A.getLast? = some x) (t : B.head? = some y) (a b : V) :
    used (A++B) a b ↔ used A a b ∨ used B a b ∨ pair a b x y := by
  unfold used
  rw [List.isChain_append]
  simp [s,t,imp_iff_not_or]

def around (L : List V) (a b : V) :=
  used L a b ∨ ∃ x y, L.head? = some x ∧ L.getLast? = some y ∧ pair a b x y

theorem swap (L : List V) (x y : V) : around L x y ↔ around L y x := by
  have h (a b) : pair x y a b ↔ pair y x a b := by unfold pair;tauto
  simp only [around,used_iff,h]
  tauto

def Closed (G : SimpleGraph V) (L : List V) :=
  Tour G L ∧ 3 ≤ L.length ∧ ∃ x y, L.head? = some x ∧ L.getLast? = some y ∧ G.Adj y x

/-- Literally the undirected edge sets of Hamilton cycles. -/
abbrev Cycles (G : SimpleGraph V) :=
  {E : V → V → Prop // ∃ L, Closed G L ∧ E = around L}

theorem rotate (h : Closed G (A++B)) :
    Closed G (B++A) ∧ around (A++B) = around (B++A) := by
  by_cases a : A = []
  · subst A;simpa
  by_cases b : B = []
  · subst B;simp at h ⊢; exact h
  obtain ⟨t,n,u,v,s,e,edge⟩ := h
  rw [head_join _ a] at s
  rw [last_join _ b] at e
  obtain ⟨w,d⟩ := some_last a
  obtain ⟨z,f⟩ := some_head b
  have j := across t.path d f
  have path := join t.path.right_of_append t.path.left_of_append e s edge
  have pm := List.perm_append_comm (l₁ := A) (l₂ := B)
  refine ⟨⟨⟨pm.nodup_iff.mp t.simple,fun x => pm.mem_iff.mp (t.all _),path⟩,
    pm.length_eq ▸ n,z,w,(head_join _ b).trans f,(last_join _ a).trans d,j⟩,?_⟩
  funext i l
  simp only [around,used_join d f,used_join e s,head_join B a,head_join A b,
    last_join A b,last_join B a,s,e,d,f,Option.some.injEq]
  simp [pair]
  tauto

variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

/-- Cut at an outside edge. Start at an outside vertex and, if its
predecessor is inside, use its successor instead. -/
theorem normalize (E : Cycles (plug H K)) :
    ∃ (L : List (O ⊕ I)) (x y : O), Tour (plug H K) L ∧ 3 ≤ L.length ∧
      L.head? = some (.inl x) ∧ L.getLast? = some (.inl y) ∧ H.net.Adj y x ∧
      E.val = around L := by
  let u := H.link 0
  obtain ⟨M,hM,em⟩ := E.property
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp (hM.1.all (.inl u))
  obtain ⟨h,eq⟩ := rotate hM
  let T := B++A
  change Closed _ (.inl u :: T) at h
  change _ = around (.inl u :: T) at eq
  obtain ⟨a,n,z,w,hz,hw,d⟩ := h
  obtain rfl : Sum.inl u = z := Option.some.inj hz
  cases w with
  | inl y => exact ⟨_,u,y,a,n,rfl,hw,d,em.trans eq⟩
  | inr i =>
    have longT : 2 ≤ T.length := by simpa using n
    obtain ⟨j,hj⟩ := some_head (long longT)
    have adj := a.path.rel_head? hj
    rw [List.getLast?_cons_of_ne_nil (long longT)] at hw
    cases j with
    | inr l =>
      have ne := ends_ne (List.nodup_cons.mp a.simple).2 longT hj hw
      exact (ne (congrArg Sum.inr (same_port adj d.symm))).elim
    | inl x =>
      have c : Closed (plug H K) ([Sum.inl u]++T) :=
        ⟨a,n,_,_,rfl,by rw [last_join _ (long longT)];exact hw,d⟩
      obtain ⟨h',e'⟩ := rotate c
      exact ⟨_,x,u,h'.1,h'.2.1,(head_join _ (long longT)).trans hj,
        List.getLast?_concat, adj,em.trans (eq.trans e')⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle

