import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}


def patch (A : List O) (B : List I) (C : List O) :=
  A.map Sum.inl ++ B.map Sum.inr ++ C.map Sum.inl

abbrev small (A C : List O) := patch A [()] C

structure Frame (H : Host O) (A C : List O) (p q : Port) : Prop where
  enter : A.getLast? = some (H.link p)
  exitAt : C.head? = some (H.link q)
  diff : p ≠ q
  prev : A.IsChain H.net.Adj
  after : C.IsChain H.net.Adj
  simple : (A++C).Nodup
  all : ∀ o, o ∈ A++C

variable {A C : List O} {B : List I}

theorem point_cross (p q : Port) : Crossing point p q [()] :=
  ⟨⟨⟨by simp, by simp,List.isChain_singleton _⟩,rfl⟩,rfl⟩

theorem unit_only (B : List Unit) (ne : B ≠ []) (nd : B.Nodup) : B = [()] := by
  cases B with
  | nil => contradiction
  | cons u L =>
    cases L with
    | nil => rfl
    | cons v L => exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl rfl))).elim

theorem mem_left {x : O} : Sum.inl x ∈ patch A B C ↔ x ∈ A++C := by
  simp [patch]

theorem mem_right {x : I} : Sum.inr x ∈ patch A B C ↔ x ∈ B := by
  simp [patch]

theorem simple_iff : (patch A B C).Nodup ↔ (A++C).Nodup ∧ B.Nodup := by
  have n₁ : ∀ L : List O, (L.map (@Sum.inl O I)).Nodup ↔ L.Nodup :=
    fun L => ⟨List.Nodup.of_map _,List.Nodup.map Sum.inl_injective⟩
  have n₂ : (B.map (@Sum.inr O I)).Nodup ↔ B.Nodup :=
    ⟨List.Nodup.of_map _,List.Nodup.map Sum.inr_injective⟩
  simp only [patch,List.nodup_append,n₁,n₂]
  simp
  grind

theorem fill (f : Frame H A C p q) (b : Crossing K p q B) :
    Tour (plug H K) (patch A B C) := by
  refine ⟨simple_iff.mpr ⟨f.simple,b.1.1.simple⟩,?_,?_⟩
  · rintro (x|i)
    · exact mem_left.mpr (f.all x)
    · exact mem_right.mpr (b.1.1.all i)
  · have a : (A.map Sum.inl).IsChain (plug H K).Adj :=
      (List.isChain_map _).mpr f.prev
    have d : (C.map Sum.inl).IsChain (plug H K).Adj :=
      (List.isChain_map _).mpr f.after
    have e : (B.map Sum.inr).IsChain (plug H K).Adj :=
      (List.isChain_map _).mpr b.1.1.path
    have u := join a e (lm _ f.enter) (hm _ b.1.2) ⟨p,rfl,rfl⟩
    exact join u d ((last_join _ (last_ne (lm _ b.2))).trans (lm _ b.2))
      (hm _ f.exitAt) ⟨q,rfl,rfl⟩

theorem parse (h : Tour (plug H K) (patch A B C)) (a : A ≠ []) (c : C ≠ []) :
    ∃ p q, Frame H A C p q ∧ Crossing K p q B := by
  have all (i) := mem_right.mp (h.all (.inr i))
  have b : B ≠ [] := by intro nil; simpa [nil] using all (K.pin 0)
  obtain ⟨x,hx⟩ := some_last a
  obtain ⟨u,hu⟩ := some_head b
  obtain ⟨v,hv⟩ := some_last b
  obtain ⟨y,hy⟩ := some_head c
  have chain := h.path
  unfold patch at chain
  obtain ⟨p,rfl,rfl⟩ := across chain.left_of_append (lm _ hx) (hm _ hu)
  obtain ⟨q,rfl,rfl⟩ := across chain ((last_join _ (last_ne (lm _ hv))).trans
    (lm _ hv)) (hm _ hy)
  obtain ⟨nd,nb⟩ := simple_iff.mp h.simple
  have n : p ≠ q := fun e => (List.nodup_append.mp nd).2.2 _
    (List.mem_of_mem_getLast? hx) _ (List.mem_of_mem_head? hy) (congrArg H.link e)
  exact ⟨p,q,⟨hx,hy,n,
    (List.isChain_map (R := (plug H K).Adj) Sum.inl).mp chain.left_of_append.left_of_append,
    (List.isChain_map (R := (plug H K).Adj) Sum.inl).mp chain.right_of_append,
    nd,fun x => mem_left.mp (h.all (.inl x))⟩,⟨⟨⟨nb,all,
    (List.isChain_map (R := (plug H K).Adj) Sum.inr).mp chain.left_of_append.right_of_append⟩,
    hu⟩,hv⟩⟩
/-- Recover the two outside segments without knowing the crossing. -/
theorem firstPart (a : List O) (c : List O) (nb : B ≠ []) :
    (patch a B c).takeWhile Sum.isLeft = a.map Sum.inl := by
  induction a with
  | nil => cases B <;> first | contradiction | rfl
  | cons x a ih => exact congrArg (List.cons (Sum.inl x)) ih

theorem rev_patch (A : List O) (B : List I) (C : List O) :
    (patch A B C).reverse = patch C.reverse B.reverse A.reverse := by
  simp [patch,List.append_assoc]

theorem outside_eq {M N : List O} {L : List I}
    (b : B ≠ []) (l : L ≠ []) (h : patch A B C = patch M L N) : A=M ∧ C=N := by
  have front := congrArg (List.takeWhile Sum.isLeft) h
  have rear := congrArg (fun z => z.reverse.takeWhile Sum.isLeft) h
  rw [firstPart _ _ b,firstPart _ _ l] at front
  change (patch A B C).reverse.takeWhile Sum.isLeft = (patch M L N).reverse.takeWhile Sum.isLeft at rear
  rw [rev_patch,rev_patch,firstPart _ _ (by simpa using b),firstPart _ _ (by simpa using l)] at rear
  exact ⟨List.map_injective_iff.mpr Sum.inl_injective front, List.reverse_injective
    (List.map_injective_iff.mpr Sum.inl_injective rear)⟩

theorem extreme {x y : O} (h : A.head? = some x) (t : C.getLast? = some y) :
    (patch A B C).head? = some (.inl x) ∧ (patch A B C).getLast? = some (.inl y) := by
  unfold patch
  rw [List.append_assoc]
  refine ⟨(head_join _ (first_ne (hm _ h))).trans (hm _ h),?_⟩
  rw [← List.append_assoc]
  exact (last_join _ (last_ne (lm _ t))).trans (lm _ t)

theorem frame_eq {i j : Port} (f : Frame H A C p q) (g : Frame H A C i j) :
    i=p ∧ j=q :=
  ⟨H.link.injective (Option.some.inj (g.enter.symm.trans f.enter)),
    H.link.injective (Option.some.inj (g.exitAt.symm.trans f.exitAt))⟩

theorem fixed (e : Exact K) (f : Frame H A C p q)
    (h : Tour (plug H K) (patch A B C)) : B = e.cross p q f.diff := by
  obtain ⟨i,j,g,b⟩ := parse h (last_ne f.enter) (first_ne f.exitAt)
  obtain ⟨rfl,rfl⟩ := frame_eq f g
  exact e.unique f.diff b

end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch

