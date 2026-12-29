import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors


variable {V A B : Type} {L : List V} {f : A → V} {g : B → V}

theorem peel (all : ∀ z, z ∈ Set.range f ∨ z ∈ Set.range g)
    (dis : ∀ x y, f x ≠ g y) {b : B} (m : g b ∈ L) :
    ∃ (M : List A) (R : List V) (y : B), L = M.map f ++ R ∧ R.head? = some (g y) := by
  induction L with
  | nil => simp at m
  | cons z L ih =>
    rcases all z with ⟨x,rfl⟩|⟨y,rfl⟩
    · obtain ⟨M,R,y,h,t⟩ := ih ((List.mem_cons.mp m).resolve_left (dis x b).symm)
      exact ⟨x::M,R,y,by simp [h],t⟩
    · exact ⟨[],_,y,rfl,rfl⟩

theorem middle (all : ∀ z, z ∈ Set.range f ∨ z ∈ Set.range g)
    (dis : ∀ x y, f x ≠ g y) {b : B} (m : g b ∈ L) :
    ∃ (M N : List A) (R : List V) (y z : B), L = M.map f ++ R ++ N.map f ∧
      R.head? = some (g y) ∧ R.getLast? = some (g z) := by
  obtain ⟨M,S,y,h,t⟩ := peel all dis m
  have u := List.mem_reverse.mpr (List.mem_of_mem_head? t)
  obtain ⟨N,T,z,a,c⟩ := peel all dis u
  have eq : S = T.reverse ++ N.reverse.map f := by
    simpa using congrArg List.reverse a
  refine ⟨M,N.reverse,T.reverse,y,z,?_,?_,?_⟩
  · rw [h,eq,List.append_assoc]
  · rw [eq,head_join _ (by simpa using first_ne c)] at t
    exact t
  · rw [List.getLast?_reverse,c]

theorem border (all : ∀ z, z ∈ Set.range f ∨ z ∈ Set.range g)
    (dis : ∀ x y, f x ≠ g y) {b : B} (m : g b ∈ L) {a d : A}
    (h : L.head? = some (f a)) (e : L.getLast? = some (f d)) :
    ∃ (M N : List A) (R : List V) (y z : B), L = M.map f ++ R ++ N.map f ∧
      M ≠ [] ∧ N ≠ [] ∧ R.head? = some (g y) ∧ R.getLast? = some (g z) := by
  obtain ⟨M,N,R,y,z,rfl,s,t⟩ := middle all dis m
  refine ⟨M,N,R,y,z,rfl,?_,?_,s,t⟩
  · intro hm
    rw [hm,List.map_nil,List.nil_append,head_join _ (first_ne s),s] at h
    exact dis a y (Option.some.inj h).symm
  · intro hn
    rw [hn,List.map_nil,List.append_nil,last_join _ (last_ne t),t] at e
    exact dis d z (Option.some.inj e).symm

theorem some_last {L : List V} (h : L ≠ []) : ∃ x, L.getLast? = some x :=
  ⟨_,List.getLast?_eq_some_getLast h⟩

theorem some_head {L : List V} (h : L ≠ []) : ∃ x, L.head? = some x :=
  ⟨_,List.head?_eq_some_head h⟩

theorem hm (f : A → V) {L : List A} {a : A} (h : L.head? = some a) :
    (L.map f).head? = some (f a) := by rw [List.head?_map,h]; rfl

theorem lm (f : A → V) {L : List A} {a : A} (h : L.getLast? = some a) :
    (L.map f).getLast? = some (f a) := by rw [List.getLast?_map,h]; rfl

theorem outer {O I : Type} (z : O ⊕ I) :
    z ∈ Set.range Sum.inl ∨ z ∈ Set.range Sum.inr := by
  cases z with
  | inl a => exact .inl ⟨a,rfl⟩
  | inr i => exact .inr ⟨i,rfl⟩

theorem inner {O I : Type} (z : O ⊕ I) :
    z ∈ Set.range Sum.inr ∨ z ∈ Set.range Sum.inl := (outer z).symm
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice

