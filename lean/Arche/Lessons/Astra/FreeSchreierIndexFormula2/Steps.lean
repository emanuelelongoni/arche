import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.Option

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Steps

open Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u v w v' w'
variable {X : Type u} {G : XGraph.{u,v,w} X} {D : XGraph.{u,v',w'} X}
  {a : G.V} {b : D.V} {f : BasedHom G a D b}

/-- Removing the discarded edge makes the edge map bijective. -/
lemma size [Finite G.E] (F : Fold f) : Nat.card G.E = Nat.card D.E + 1 := by
  classical
  let r : {x : G.E // x ≠ F.e'} → D.E := fun x => f.onE x.val
  have hr : Function.Bijective r := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ eq
      rcases (F.edges x y).mp eq with he | ⟨_,he⟩ | ⟨he,_⟩
      · exact Subtype.ext he
      · exact (hy he).elim
      · exact (hx he).elim
    · intro z
      obtain ⟨x,rfl⟩ := F.ontoE z
      by_cases h : x = F.e'
      · exact ⟨⟨F.e,F.different⟩, (F.edges _ _).mpr (Or.inr (Or.inl ⟨rfl,h⟩))⟩
      · exact ⟨⟨x,h⟩,rfl⟩
  letI := Fintype.ofFinite G.E
  rw [← Nat.card_congr (Equiv.optionSubtypeNe F.e'), ← Nat.card_congr (Equiv.ofBijective r hr),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

open Classical in
private noncomputable def replaceAt {A : Type*} (p q x : A) : A := if x = q then p else x

private lemma replace_eq {A : Type*} (p q x y : A) :
    replaceAt p q x = replaceAt p q y ↔ Merge p q x y := by
  classical
  unfold replaceAt Merge
  split_ifs <;> grind

private lemma build (a : G.V) (e e' : G.E) (dir : Bool) (ne : e ≠ e')
    (lab : G.lab e = G.lab e') (src : G.from' (e,dir) = G.from' (e',dir)) :
    ∃ (D : XGraph.{u,v,w} X) (b : D.V) (f : BasedHom G a D b), Nonempty (Fold f) := by
  classical
  let r := replaceAt e e'
  let s := replaceAt (G.to' (e,dir)) (G.to' (e',dir))
  let v : G.V → Set.range s := Set.rangeFactorization s
  let t : G.E → Set.range r := Set.rangeFactorization r
  have veq (x y : G.V) : v x = v y ↔ Merge (G.to' (e,dir)) (G.to' (e',dir)) x y := by
    rw [Subtype.ext_iff]
    exact replace_eq _ _ _ _
  have merged : v (G.to' (e,dir)) = v (G.to' (e',dir)) :=
    (veq _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have ends : v (G.start e) = v (G.start e') ∧ v (G.stop e) = v (G.stop e') := by
    cases dir
    · exact ⟨merged, congrArg v src⟩
    · exact ⟨congrArg v src, merged⟩
  let H : XGraph.{u,v,w} X := {
    V := Set.range s
    E := Set.range r
    start := fun x => v (G.start x.val)
    stop := fun x => v (G.stop x.val)
    lab := fun x => G.lab x.val }
  have compat (x : G.E) : v (G.start (r x)) = v (G.start x) ∧
      v (G.stop (r x)) = v (G.stop x) ∧ G.lab (r x) = G.lab x := by
    by_cases h : x = e'
    · subst x
      rw [show r e' = e by simp [r, replaceAt]]
      exact ⟨ends.1, ends.2, lab⟩
    · rw [show r x = x by simp [r, replaceAt, h]]
      exact ⟨rfl,rfl,rfl⟩
  let g : BasedHom G a H (v a) :=
    ⟨v,t, fun x => (compat x).1, fun x => (compat x).2.1, fun x => (compat x).2.2, rfl⟩
  refine ⟨H, v a, g, ⟨⟨e, e', dir, ne, lab, src, ?_, ?_, veq, ?_⟩⟩⟩
  · rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  · intro x y
    change t x = t y ↔ _
    rw [Subtype.ext_iff]
    exact replace_eq _ _ _ _

/-- Either kind of repeated incidence gives a fold. -/
lemma possible (h : ¬ G.Folded) (a : G.V) :
    ∃ (D : XGraph.{u,v,w} X) (b : D.V) (f : BasedHom G a D b), Nonempty (Fold f) := by
  by_contra hn
  apply h
  intro e e' lab
  constructor
  · intro hs
    by_contra ne
    exact hn (build a e e' true ne lab hs)
  · intro hs
    by_contra ne
    exact hn (build a e e' false ne lab hs)

end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Steps
