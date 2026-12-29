import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleEdges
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {A C : List O} {B : List I}

def outsideEdges (A C : List O) (x y : O) :=
  used A x y ∨ used C x y ∨ ∃ a b, A.head? = some a ∧ C.getLast? = some b ∧ pair x y a b

theorem read (f : Frame H A C p q) (h : Crossing K p q B)
    (x y : O ⊕ I) :
    around (patch A B C) x y ↔
      (used (A.map Sum.inl) x y ∨ used (B.map Sum.inr) x y ∨
        pair x y (.inl (H.link p)) (.inr (K.pin p))) ∨ used (C.map Sum.inl) x y ∨
        pair x y (.inr (K.pin q)) (.inl (H.link q)) ∨
        ∃ a b, A.head? = some a ∧ C.getLast? = some b ∧ pair x y (.inl a) (.inl b) := by
  obtain ⟨a,ha⟩ := some_head (last_ne f.enter)
  obtain ⟨b,hb⟩ := some_last (first_ne f.exitAt)
  obtain ⟨head,tip⟩ := extreme (B := B) ha hb
  unfold around
  rw [head,tip]
  unfold patch
  have mid : (A.map Sum.inl ++ B.map Sum.inr : List (O ⊕ I)).getLast? = some (.inr (K.pin q)) :=
    (last_join _ (last_ne (lm _ h.2))).trans (lm _ h.2)
  rw [used_join mid (hm _ f.exitAt),used_join (lm _ f.enter) (hm _ h.1.2)]
  simp [ha,hb,or_assoc]

theorem vacuous {V : Type} (L : List V) : L.IsChain (fun _ _ => True) :=
  (List.isChain_isInfix L).imp (fun _ _ _ => trivial)

theorem read_left (f : Frame H A C p q) (h : Crossing K p q B) (x y : O) :
    around (patch A B C) (.inl x) (.inl y) ↔ outsideEdges A C x y := by
  rw [read f h]
  simp [outsideEdges,used,List.isChain_map,pair,vacuous]

theorem read_right (f : Frame H A C p q) (h : Crossing K p q B) (x y : I) :
    around (patch A B C) (.inr x) (.inr y) ↔ used B x y := by
  rw [read f h]
  simp [used,List.isChain_map,pair,vacuous]

theorem read_port (f : Frame H A C p q) (h : Crossing K p q B) (x : O) (y : I) :
    around (patch A B C) (.inl x) (.inr y) ↔
    (x=H.link p ∧ y=K.pin p) ∨ (x=H.link q ∧ y=K.pin q) := by
  rw [read f h]
  simp [used,List.isChain_map,pair,vacuous]

variable {J : Type} {D : Block J} {M N : List O} {Y : List I} {i j : Port}

theorem order (f : Frame H A C p q) (h : Crossing K p q B)
    (g : Frame H M N i j) (l : Crossing K i j Y)
    (eq : around (patch A B C) = around (patch M Y N)) :
    (p=i ∧ q=j) ∨ (p=j ∧ q=i) := by
  have fall (r) (z : r=p ∨ r=q) : r=i ∨ r=j := by
    have test : around (patch A B C) (.inl (H.link r)) (.inr (K.pin r)) := by
      rw [read_port f h]
      rcases z with rfl|rfl <;> simp
    rw [eq,read_port g l] at test
    exact test.imp (fun t => H.link.injective t.1) (fun t => H.link.injective t.1)
  have := f.diff
  have u := fall p (.inl rfl)
  have v := fall q (.inr rfl)
  grind

theorem replace_eq (f : Frame H A C p q) (h : Crossing K p q B)
    (g : Frame H M N i j) (l : Crossing K i j Y)
    (eq : around (patch A B C) = around (patch M Y N)) (e : Exact D)
    {U W : List J} (a : Crossing D p q U) (b : Crossing D i j W) :
    around (patch A U C) = around (patch M W N) := by
  have pins := order f h g l eq
  have inside : used U = used W := by
    rcases pins with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [e.unique f.diff a,e.unique f.diff b]
    · rw [e.unique f.diff a,e.unique f.diff.symm b,← cross_rev,used_rev]
  have lr (x y) : around (patch A U C) (.inl x) (.inr y) ↔
      around (patch M W N) (.inl x) (.inr y) := by
    rw [read_port f a,read_port g b]
    rcases pins with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact or_comm
  funext x y
  apply propext
  cases x <;> cases y
  · rw [read_left f a,read_left g b,← read_left f h,eq,read_left g l]
  · exact lr _ _
  · rw [Cycle.swap,Cycle.swap (patch M W N)]
    exact lr _ _
  · rw [read_right f a,read_right g b,inside]
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleEdges

