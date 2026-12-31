import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Radial
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Edges

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Grid
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

open Rectangle Posts

open Edges

lemma at_top {j : Fin n} {x : graph n} (v : x ∈ stripSet j) : x.val.2 = 1 :=
  (in_cell (j := j) (q := x) v.2.1 v.2.2).resolve_left (by
    have d : 5/12 < x.val.2 := v.1
    linarith)

lemma to_anchor (j : Fin n) (x : graph n) (h : x ∈ treeSet n) (v : x ∈ stripSet j) :
    ∃ r : Bool, ∃ p : Path (anchor j r) x, stays p (treeSet n ∩ stripSet j) := by
  let r := side j (embed n x)
  let p := horizontal x (anchor j r) (at_top v) (.inr (at_top v))
  have b : stays p (stripSet j) :=
    top_strip (x := x) (y := anchor j r) (at_top v) rfl v.2 (inner j r)
  have he : clear n x.val.1 := by
    rcases h with d|d
    · change x.val.2 < 1/2 at d
      linarith [at_top v]
    exact d
  refine ⟨r,p.symm,reverse_in ?_⟩
  intro t
  refine ⟨.inr ?_,b t⟩
  apply clear_cell (b t).2.1.le (b t).2.2.le
  change 1/6 < |(p t).val.1-c j|
  rw [show (p t).val = _ from hval x (anchor j r) (at_top v) (.inr (at_top v)) t]
  exact lt_of_lt_of_le (lt_min (by norm_num) (he j)) (Ladder.setback j (embed n x) t)

lemma reach (x : graph n) (h : x ∈ treeSet n) :
    ∃ p : Path (Rectangle.zero n) x, stays p (treeSet n) := by
  rcases grid x with ⟨j,l,e⟩|⟨j,u,v⟩
  · exact ⟨_,toPost_in j l x e⟩
  rcases in_cell (j := j) (q := x) u v with a|a
  · exact ⟨_,bottom_in x a⟩
  have b : x ∈ stripSet j := ⟨by change 5/12 < x.val.2; rw [a]; norm_num,u,v⟩
  obtain ⟨r,p,hp⟩ := to_anchor j x h b
  exact ⟨(arm j r).trans p,join_in (arm_in j r) (fun t => (hp t).1)⟩

lemma restrict_eq {x y : graph n} (p q : Path x y)
    (e : arr (p.map (embed n).continuous) = arr (q.map (embed n).continuous)) :
    arr p = arr q := by
  have h : ContinuousMap.id (graph n) = (Radial.back n).comp (embed n) :=
    ContinuousMap.ext fun z => (Radial.left z).symm
  have m : (ContinuousMap.id (graph n)).Homotopic ((Radial.back n).comp (embed n)) :=
    h ▸ ContinuousMap.Homotopic.refl _
  exact Paths.move m p q (eq_iff.mpr ((eq_iff.mp e).map (Radial.back n)))

/-- The non-tree edges are precisely the horizontal top edges. Split
each into a middle bar and two ends which still belong to the thickened
tree. Homotopies in a thickening descend via the retraction. -/
def frame (n : ℕ) : Frame (graph n) (Fin n) where
  o := Rectangle.zero n
  T := treeSet n
  B := stripSet
  oT := .inl (by change (0:ℝ) < 1/2; norm_num)
  cover x := by
    rcases Strips.cover (embed n x) with h|⟨j,h⟩
    · exact .inl ((embed n).continuous.continuousAt h)
    · exact .inr ⟨j,(embed n).continuous.continuousAt h⟩
  disjoint i j x a b := Strips.disjoint i j (embed n x) a b
  L j := anchor j false
  R j := anchor j true
  a j := arm j false
  b j := arm j true
  cross := bar
  aT j := arm_in j false
  bT j := arm_in j true
  crossB := bar_in
  side j x := Strips.side j (embed n x)
  left j := by
    change decide (c j < rail j false) = false
    norm_num [rail,c]
  right j := by
    change decide (c j < rail j true) = true
    norm_num [rail,c]
  sep j _ _ p hp := Strips.sep j (p.map (embed n).continuous) hp
  reachT := reach
  reachB j x v := ⟨_,top_strip (x := anchor j false) (y := x) rfl (at_top v) (inner j false) v.2⟩
  overlap j x h v := by
    obtain ⟨r,p⟩ := to_anchor j x h v
    cases r
    · exact .inl p
    · exact .inr p
  tree p q hp hq := restrict_eq p q ((Posts.tree n).2 _ _ hp hq)
  strips j _ _ p q hp hq := restrict_eq p q ((Posts.strip j).2 _ _ hp hq)

def around (j : Fin n) : Path (Rectangle.zero n) (Rectangle.zero n) :=
  ((arm j false).trans (bar j)).trans (arm j true).symm

def basis (n : ℕ) : FreeGroup (Fin n) ≃* FundamentalGroup (graph n) (Rectangle.zero n) :=
  Labels.basis (frame n)

theorem basis_of (j : Fin n) :
    basis n (FreeGroup.of j) = FundamentalGroup.fromArrow (arr (around j)) :=
  Labels.basis_of (frame n) j

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Grid
