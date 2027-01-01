import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}


def proj : O ⊕ I → O ⊕ Unit := Sum.map id (fun _ => ())

def Exterior (L : List (O ⊕ I)) := ∃ y : O, L.getLast? = some (.inl y)

/-- The edge uv is identified by its image on contraction. At u there
is at most one neighbour in the piece, including when v is k. -/
def Room (H : Host O) (K : Block I) (u : O) (v : O ⊕ Unit) (L : List (O ⊕ I)) :=
  Root (plug H K) (.inl u) L ∧ L.tail.head?.map proj = some v

abbrev Outside (H : Host O) (K : Block I) (u : O) (v : O ⊕ Unit) :=
  {L : List (O ⊕ I) // Room H K u v L ∧ Exterior L}

def Replaces (H : Host O) (K : Block I) (P : List (O ⊕ Unit)) (Z : List (O ⊕ I)) :=
  ∃ A B C p q, Frame H A C p q ∧ Crossing K p q B ∧ P = small A C ∧ Z = patch A B C

variable {u : O} {v : O ⊕ Unit} {P Q : List (O ⊕ Unit)} {Z Y : List (O ⊕ I)}

theorem start_in_piece (h : Room H K u (k O) Z) :
    ∃ p, u = H.link p ∧ Z.tail.head? = some (.inr (K.pin p)) := by
  obtain ⟨⟨t,a⟩,b⟩ := h
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp a
  cases L with
  | nil => contradiction
  | cons x L =>
    cases x with
    | inl o => simp [proj,k] at b
    | inr i =>
      obtain ⟨p,hp,rfl⟩ := t.path.rel
      exact ⟨p,hp,rfl⟩

theorem advance {y : O ⊕ I} (h : Room H K u v Z) (d : Door (plug H K) (.inl u) Z y Y) :
    Room H K u v Y := by
  refine ⟨⟨jump_tour h.1.1 d.1,(jump_head d.1).trans h.1.2⟩,?_⟩
  have b := h.2
  obtain ⟨A,B,e,f,-⟩ := d.1
  rw [e] at b
  rw [f]
  cases A with
  | nil =>
    have t := h.1.2
    rw [e,List.nil_append,List.head?_cons] at t
    exact (d.2 (Option.some.inj t)).elim
  | cons z A => cases A <;> exact b

theorem outside_patch {A C : List O} {B : List I} (na : A ≠ []) (nc : C ≠ []) :
    Exterior (patch A B C) := by
  obtain ⟨x,hx⟩ := some_head na
  obtain ⟨y,hy⟩ := some_last nc
  exact ⟨_,(extreme hx hy).2⟩

theorem transfer {A C : List O} {B : List I} (f : Frame H A C p q)
    (b : Crossing K p q B) :
    Room H point u v (small A C) ↔ Room H K u v (patch A B C) := by
  obtain ⟨x,hx⟩ := some_head (last_ne f.enter)
  obtain ⟨y,hy⟩ := some_last (first_ne f.exitAt)
  have he : (small A C).tail.head?.map proj = (patch A B C).tail.head?.map proj := by
    obtain ⟨A,rfl⟩ := List.head?_eq_some_iff.mp hx
    obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp b.1.2
    cases A <;> rfl
  unfold Room Root
  rw [show (small A C).head? = _ from (extreme hx hy).1,
      show (patch A B C).head? = _ from (extreme hx hy).1, he]
  simp only [fill f (point_cross p q),fill f b, true_and, Option.some.injEq,Sum.inl.injEq]

theorem match_out (e : Exact K) (h : Room H point u v P) (o : Exterior P) :
    ∃ Z, Replaces H K P Z := by
  obtain ⟨y,hy⟩ := o
  obtain ⟨A,B,C,rfl,na,nb,nc⟩ := one_visit h.1.1 h.1.2 hy
  obtain ⟨p,q,f,b⟩ := parse h.1.1 na nc
  obtain rfl := unit_only B nb b.1.1.simple
  exact ⟨_,A,_,C,p,q,f,e.valid p q f.diff,rfl,rfl⟩

theorem match_one (e : Exact K) (h : Replaces H K P Z) (g : Replaces H K P Y) :
    Z = Y := by
  obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := h
  obtain ⟨M,L,N,i,j,d,l,eq,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := outside_eq (by simp) (by simp) eq
  obtain ⟨rfl,rfl⟩ := frame_eq f d
  rw [e.unique f.diff b,e.unique f.diff l]
theorem match_back (h : Replaces H K P Z) (g : Replaces H K Q Z) : P = Q := by
  obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := h
  obtain ⟨M,L,N,i,j,d,l,rfl,eq⟩ := g
  obtain ⟨rfl,rfl⟩ := outside_eq (first_ne b.1.2) (first_ne l.1.2) eq
  rfl

theorem matched (h : Replaces H K P Z) (r : Room H point u v P) :
    Room H K u v Z ∧ Exterior Z := by
  obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := h
  exact ⟨(transfer f b).mp r,outside_patch (last_ne f.enter) (first_ne f.exitAt)⟩

theorem correspondence (H : Host O) (e : Exact K) (u : O) (v : O ⊕ Unit) :
    ∃ f : Outside H point u v ≃ Outside H K u v,
      ∀ P, Replaces H K P.val (f P).val := by
  choose z hz using fun P : Outside H point u v => match_out e P.property.1 P.property.2
  let f (P : Outside H point u v) : Outside H K u v :=
    ⟨z P,matched (hz P) P.property.1⟩
  have inj : Injective f := by
    intro P Q eq
    have h : Replaces H K P.val (z Q) := (show z P = z Q from congrArg Subtype.val eq) ▸ hz P
    exact Subtype.ext (match_back h (hz Q))
  have onto : Surjective f := by
    rintro ⟨Z,h,y,hy⟩
    obtain ⟨A,B,C,rfl,na,_,nc⟩ := one_visit h.1.1 h.1.2 hy
    obtain ⟨p,q,d,b⟩ := parse h.1.1 na nc
    let P : Outside H point u v := ⟨small A C,(transfer d b).mpr h,outside_patch na nc⟩
    exact ⟨P,Subtype.ext (match_one e (hz P) ⟨A,B,C,p,q,d,b,rfl,rfl⟩)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,hz⟩

end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms

