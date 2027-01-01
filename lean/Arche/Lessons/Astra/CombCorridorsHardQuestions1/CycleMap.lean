import Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleEdges

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleMap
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
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleEdges


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {J : Type} {D : Block J}

theorem point_exact : Exact point := by
  refine ⟨.inl inferInstance,fun p q _ => ⟨[()],point_cross p q,?_⟩⟩
  exact fun B h => unit_only B (first_ne h.1.2) h.1.1.simple

def Changes (H : Host O) (K : Block I) (D : Block J)
    (E : Cycles (plug H K)) (F : Cycles (plug H D)) :=
  ∃ A C p q B W, Frame H A C p q ∧ Crossing K p q B ∧ Crossing D p q W ∧
    E.val = around (patch A B C) ∧ F.val = around (patch A W C)

variable {E : Cycles (plug H K)} {F F' : Cycles (plug H D)}

theorem opposite (a : Changes H K D E F) : Changes H D K F E := by
  obtain ⟨A,C,p,q,B,W,f,b,w,r,s⟩ := a
  exact ⟨A,C,p,q,W,B,f,w,b,s,r⟩

theorem unique (e : Exact D) (a : Changes H K D E F) (b : Changes H K D E F') : F = F' := by
  obtain ⟨A,C,p,q,B,W,f,d,w,r,s⟩ := a
  obtain ⟨M,N,i,j,Y,U,g,l,u,t,v⟩ := b
  exact Subtype.ext (s.trans ((replace_eq f d g l (r.symm.trans t) e w u).trans v.symm))

theorem total (e : Exact D) (E : Cycles (plug H K)) : ∃ F, Changes H K D E F := by
  obtain ⟨L,x,y,h,_,a,c,z,r⟩ := normalize E
  obtain ⟨A,B,C,rfl,na,_,nc⟩ := one_visit h a c
  obtain ⟨p,q,f,b⟩ := parse h na nc
  obtain ⟨u,hu⟩ := some_head na
  obtain ⟨v,hv⟩ := some_last nc
  obtain ⟨s,t⟩ := extreme (B := B) hu hv
  obtain rfl : u = x := Sum.inl.inj (Option.some.inj (s.symm.trans a))
  obtain rfl : v = y := Sum.inl.inj (Option.some.inj (t.symm.trans c))
  let W := e.cross p q f.diff
  have w : Crossing D p q W := e.valid p q f.diff
  obtain ⟨d,l⟩ := extreme (B := W) hu hv
  have len : 3 ≤ (patch A W C).length := by
    have := List.length_pos_iff.mpr na
    have := List.length_pos_iff.mpr nc
    have := List.length_pos_iff.mpr (last_ne w.2)
    simp only [patch,List.length_append,List.length_map]
    omega
  exact ⟨⟨_,_,⟨fill f w,len,_,_,d,l,z⟩,rfl⟩,A,C,p,q,B,W,f,b,w,r,rfl⟩

theorem cycles (H : Host O) (e : Exact K) :
    ∃ f : Cycles (old H) ≃ Cycles (plug H K), ∀ E, Changes H point K E (f E) := by
  choose z hz using fun E : Cycles (old H) => total e E
  have inj : Injective z := by
    intro E F eq
    have t := hz E
    rw [eq] at t
    exact unique point_exact (opposite t) (opposite (hz F))
  have onto : Surjective z := by
    intro F
    obtain ⟨E,t⟩ := total point_exact F
    exact ⟨E,unique e (hz E) (opposite t)⟩
  exact ⟨Equiv.ofBijective z ⟨inj,onto⟩,hz⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleMap

