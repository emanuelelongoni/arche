import Mathlib

namespace Arche.Lessons.Complexity.Oracles

open Finset
noncomputable section
open scoped Classical

abbrev Word := Σ n : ℕ, Fin (2^n)
abbrev Oracle := Set Word
def language (B : Oracle) (n : ℕ) := ∃ x : Fin (2^n), (⟨n,x⟩ : Word) ∈ B

inductive Tree where
| halt (answer : Bool)
| query (w : Word) (yes no : Tree)

def depth : Tree → ℕ
| .halt _ => 0
| .query _ y z => max (depth y) (depth z) + 1

def trace (B : Oracle) : Tree → Bool × Finset Word
| .halt b => (b, ∅)
| .query w y z =>
  let t := if w ∈ B then trace B y else trace B z
  (t.1, insert w t.2)

lemma few (B : Oracle) (t : Tree) : (trace B t).2.card ≤ depth t := by
  induction t with
  | halt => simp [trace,depth]
  | query w y z hy hz =>
    simp only [trace,depth]
    split
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right (hy.trans (le_max_left ..)) _)
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right (hz.trans (le_max_right ..)) _)

lemma replay (B C : Oracle) (t : Tree)
    (h : ∀ w ∈ (trace B t).2, w ∈ C ↔ w ∈ B) :
    (trace C t).1 = (trace B t).1 := by
  induction t with
  | halt => rfl
  | query w y z hy hz =>
    simp only [trace] at h ⊢
    rw [h w (mem_insert_self ..)]
    by_cases e : w ∈ B <;> simp only [e, ↓reduceIte] at h ⊢
    · exact hy fun u hu => h u (mem_insert_of_mem hu)
    · exact hz fun u hu => h u (mem_insert_of_mem hu)

structure Stage where
  B : Oracle
  limit : ℕ
  bounded : ∀ w ∈ B, w.1 ≤ limit

def Ext (s t : Stage) := s.limit ≤ t.limit ∧
  ∀ w : Word, w.1 ≤ s.limit → (w ∈ t.B ↔ w ∈ s.B)

def cheap (M : ℕ → Tree) := ∀ l, ∃ n > l, depth (M n) < 2^n

lemma extend (s : Stage) (M : ℕ → Tree) (h : cheap M) :
    ∃ t, Ext s t ∧ ∃ n, ∀ C : Oracle,
      (∀ w : Word, w.1 ≤ t.limit → (w ∈ C ↔ w ∈ t.B)) →
      ((trace C (M n)).1 = true ↔ ¬ language C n) := by
  obtain ⟨n,hn,d⟩ := h s.limit
  let Q := (trace s.B (M n)).2
  have miss : ∃ x : Fin (2^n), (⟨n,x⟩ : Word) ∉ Q := by
    by_contra! all
    let f : Fin (2^n) → ↥Q := fun x => ⟨⟨n,x⟩,all x⟩
    have inj : Function.Injective f := by
      intro x y e
      simpa [f] using congrArg Subtype.val e
    have b := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin, Fintype.card_coe] at b
    exact (not_lt.mpr b) ((few s.B _).trans_lt d)
  obtain ⟨x,hx⟩ := miss
  let w : Word := ⟨n,x⟩
  let L := max n (Q.sup Sigma.fst)
  have nl : n ≤ L := le_max_left ..
  let D : Oracle := {u | u ∈ s.B ∨ (trace s.B (M n)).1 ≠ true ∧ u = w}
  have bd : ∀ u ∈ D, u.1 ≤ L := by
    rintro u (hu | ⟨_,rfl⟩)
    · exact (s.bounded u hu).trans (hn.le.trans nl)
    · exact nl
  refine ⟨⟨D,L,bd⟩,⟨hn.le.trans nl,?_⟩,n,?_⟩
  · intro u hu
    exact ⟨fun p => Or.resolve_right p (fun e => hn.not_ge (by rw [e.2] at hu; exact hu)), Or.inl⟩
  · intro C keep
    have same := replay s.B C (M n) (by
      intro u hu
      rw [keep u ((le_sup (f := Sigma.fst) hu).trans (le_max_right ..))]
      exact ⟨fun p => Or.resolve_right p (fun e => hx (by rw [e.2] at hu; exact hu)), Or.inl⟩)
    rw [same]
    constructor
    · rintro yes ⟨y,hy⟩
      rcases (keep ⟨n,y⟩ nl).mp hy with old | add
      · exact hn.not_ge (s.bounded _ old)
      · exact add.1 yes
    · intro no
      exact Classical.byContradiction fun fail =>
        no ⟨x,(keep w nl).mpr (.inr ⟨fail,rfl⟩)⟩

/-- logic.complexity.oracles.proof (b). Diagonalize against countably many
adaptive decision trees with arbitrarily long inputs of depth below 2^n. -/
theorem diagonal (M : ℕ → ℕ → Tree) (h : ∀ i, cheap (M i)) :
    ∃ B : Oracle, ∀ i, ∃ n, (trace B (M i n)).1 = true ↔ ¬ language B n := by
  choose advance spec using fun i s => extend s (M i) (h i)
  let S : ℕ → Stage := Nat.rec ⟨∅,0,by simp⟩ advance
  have step (i : ℕ) : Ext (S i) (S (i+1)) := (spec i (S i)).1
  have chain (i j : ℕ) (ij : i ≤ j) : Ext (S i) (S j) := by
    induction j, ij using Nat.le_induction with
    | base => exact ⟨le_rfl,fun _ _ => Iff.rfl⟩
    | succ j _ ih =>
      exact ⟨ih.1.trans (step j).1,fun u hu =>
        ((step j).2 u (hu.trans ih.1)).trans (ih.2 u hu)⟩
  let B : Oracle := {u | ∃ j, u ∈ (S j).B}
  have keep (i : ℕ) (u : Word) (hu : u.1 ≤ (S i).limit) : u ∈ B ↔ u ∈ (S i).B := by
    refine ⟨?_,fun m => ⟨i,m⟩⟩
    rintro ⟨j,m⟩
    rcases le_total i j with l | l
    · exact ((chain i j l).2 u hu).mp m
    · exact ((chain j i l).2 u ((S j).bounded u m)).mpr m
  refine ⟨B,fun i => ?_⟩
  obtain ⟨n,b⟩ := (spec i (S i)).2
  exact ⟨n,b B (keep (i+1))⟩
end

end Arche.Lessons.Complexity.Oracles
