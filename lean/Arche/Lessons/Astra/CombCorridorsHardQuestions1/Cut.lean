import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}


theorem distinct {a b c d : O} (h : a ∈ Set.range H.link)
    (i : b ∈ Set.range H.link) (j : c ∈ Set.range H.link) (k : d ∈ Set.range H.link)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    False := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := i
  obtain ⟨r,rfl⟩ := j
  obtain ⟨s,rfl⟩ := k
  have t : Trio p q r :=
    ⟨fun h => ab (congrArg H.link h),fun h => ac (congrArg H.link h),
      fun h => bc (congrArg H.link h)⟩
  rcases other t s with rfl|rfl|rfl
  · exact ad rfl
  · exact bd rfl
  · exact cd rfl

theorem outer_edge {x : O} {a : I} (h : (plug H K).Adj (.inl x) (.inr a)) :
    x ∈ Set.range H.link := by
  obtain ⟨p,h,_⟩ := h
  exact ⟨p,h.symm⟩

theorem same_port {x : O} {a b : I} (h : (plug H K).Adj (.inl x) (.inr a))
    (g : (plug H K).Adj (.inl x) (.inr b)) : a = b := by
  obtain ⟨p,e,rfl⟩ := h
  obtain ⟨q,f,rfl⟩ := g
  exact congrArg K.pin (H.link.injective (e.symm.trans f))

theorem ends_apart {A B C : List (O ⊕ I)} {x y : O} {a b : I}
    (nd : (A ++ B ++ C).Nodup)
    (c : (A ++ B ++ C).IsChain (plug H K).Adj)
    (u : A.getLast? = some (.inr a)) (v : C.head? = some (.inr b))
    (s : B.head? = some (.inl x)) (t : B.getLast? = some (.inl y)) :
    x ∈ Set.range H.link ∧ y ∈ Set.range H.link ∧ x ≠ y := by
  have d1 := (across c.left_of_append u s).symm
  have d2 := across c ((last_join _ (last_ne t)).trans t) v
  refine ⟨outer_edge d1,outer_edge d2,?_⟩
  intro eq
  subst y
  have same := same_port d1 d2
  exact (List.nodup_append.mp nd).2.2 _
    (List.mem_append_left _ (List.mem_of_mem_getLast? u)) _ (List.mem_of_mem_head? v)
    (congrArg Sum.inr same)

/-- An outside excursion between two visits would require four
different attachments. The middle two cannot even share an outside
endpoint, since there is just one port edge at such a vertex. -/
theorem one_visit {L : List (O ⊕ I)} {x y : O} (h : Tour (plug H K) L)
    (start : L.head? = some (.inl x)) (stop : L.getLast? = some (.inl y)) :
    ∃ (A : List O) (B : List I) (C : List O),
      L = A.map Sum.inl ++ B.map Sum.inr ++ C.map Sum.inl ∧ A ≠ [] ∧ B ≠ [] ∧ C ≠ [] := by
  obtain ⟨A,C,S,i,j,rfl,na,nc,si,sj⟩ := border outer (by simp)
    (h.all (.inr (K.pin 0))) start stop
  have f : ∀ z, Sum.inl z ∉ S := by
    intro z hz
    obtain ⟨a,la⟩ := some_last na
    obtain ⟨c,hc⟩ := some_head nc
    have e1 := outer_edge (across h.path.left_of_append (lm _ la) si)
    have e2 := outer_edge (across h.path ((last_join _ (last_ne sj)).trans sj) (hm _ hc)).symm
    obtain ⟨M,N,T,b,d,eq,m,n,ht,lt⟩ := border inner (by simp) hz si sj
    obtain ⟨w,lw⟩ := some_last m
    obtain ⟨v,hv⟩ := some_head n
    have s := h.simple.of_append_left.of_append_right
    have path := h.path.left_of_append.right_of_append
    rw [eq] at path s
    obtain ⟨be,de,bd⟩ := ends_apart s path (lm _ lw) (hm _ hv) ht lt
    have ba : Sum.inl b ∈ S := by
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_head? ht))
    have da : Sum.inl d ∈ S := by
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_getLast? lt))
    have aa := List.mem_of_mem_getLast? (lm (@Sum.inl O I) la)
    have cc := List.mem_of_mem_head? (hm (@Sum.inl O I) hc)
    have u := (List.nodup_append.mp h.simple.of_append_left).2.2 _ aa
    have v := (List.nodup_append.mp h.simple).2.2
    exact distinct e1 e2 be de
      (fun e => v _ (List.mem_append_left _ aa) _ cc (congrArg Sum.inl e))
      (fun e => u _ ba (congrArg Sum.inl e)) (fun e => u _ da (congrArg Sum.inl e))
      (fun e => v _ (List.mem_append_right _ ba) _ cc (congrArg Sum.inl e.symm))
      (fun e => v _ (List.mem_append_right _ da) _ cc (congrArg Sum.inl e.symm)) bd
  obtain ⟨B,rfl⟩ := only_right f
  exact ⟨A,B,C,rfl,na,by rintro rfl; contradiction,nc⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut

