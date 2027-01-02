import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Wedge
import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Lift

open Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared
open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u v w v' w'
variable {X : Type u} {G : XGraph.{u,v,w} X} {D : XGraph.{u,v',w'} X}
  {a : G.V} {b : D.V}

variable {f : BasedHom G a D b}

private lemma detour (e e' : G.E) (dir : Bool) (lab : G.lab e = G.lab e')
    (src : G.from' (e,dir) = G.from' (e',dir)) :
    ∃ t, G.IsWalk (G.to' (e,dir)) t (G.to' (e',dir)) ∧ mk (G.label t) = 1 := by
  refine ⟨[(e,!dir),(e',dir)], ?_, ?_⟩
  · cases dir <;> exact ⟨rfl, src.symm, rfl⟩
  · change mk [(G.lab e,!dir),(G.lab e',dir)] = 1
    rw [lab]
    cases dir
    · exact mul_inv_cancel (of (G.lab e'))
    · exact inv_mul_cancel (of (G.lab e'))

private lemma bridge (F : Fold f) {x y : G.V} (h : f.onV x = f.onV y) :
    ∃ t, G.IsWalk x t y ∧ mk (G.label t) = 1 := by
  rcases (F.vertices _ _).mp h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨[], rfl, rfl⟩
  · exact detour _ _ _ F.same F.source
  · exact detour _ _ _ F.same.symm F.source.symm

private lemma lift (F : Fold f) (s : List (D.E × Bool)) (x y : G.V)
    (hs : D.IsWalk (f.onV x) s (f.onV y)) :
    ∃ t, G.IsWalk x t y ∧ mk (G.label t) = mk (D.label s) := by
  induction s generalizing x with
  | nil => exact bridge F hs
  | cons p s ih =>
    obtain ⟨d,r⟩ := p
    obtain ⟨e,rfl⟩ := F.ontoE d
    have h₁ : f.onV x = f.onV (G.from' (e,r)) := by
      rw [← hs.1]
      cases r
      · exact f.stop_eq e
      · exact f.start_eq e
    have h₂ : D.to' (f.onE e,r) = f.onV (G.to' (e,r)) := by
      cases r
      · exact f.start_eq e
      · exact f.stop_eq e
    obtain ⟨u,hu,eu⟩ := bridge F h₁
    obtain ⟨t,ht,et⟩ := ih (G.to' (e,r)) (h₂ ▸ hs.2)
    refine ⟨u ++ ([(e,r)] ++ t), XGraph.isWalk_append.mpr ⟨_,hu,rfl,ht⟩, ?_⟩
    rw [XGraph.label_append, ← mul_mk, eu, one_mul, XGraph.label_append, ← mul_mk, et,
      mul_mk]
    simp [XGraph.label, f.lab_eq]

theorem fold_eq (F : Fold f) : D.loops b = G.loops a := by
  refine le_antisymm ?_ f.loops_le
  rintro _ ⟨s,hs,rfl⟩
  exact lift F s a a (by rw [f.base]; exact hs)

/-- Both assertions of grp.free.folding-preserves-based-subgroup. -/
theorem certificate (G : XGraph.{u,v,w} X) (a : G.V) :
    (∀ (D : XGraph.{u,v',w'} X) (b : D.V) (f : BasedHom G a D b),
      Fold f → D.loops b = G.loops a) ∧
    (∀ {m : ℕ} (p : Fin m → List (G.E × Bool)), Wedge G a p →
      G.loops a = Subgroup.closure (Set.range fun i => mk (G.label (p i)))) :=
  ⟨fun _ _ _ F => fold_eq F, fun _ B => B.loops_eq⟩

end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Lift
