import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Grid

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Compare
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

open Rectangle Posts

open Edges CategoryTheory

/-- Straight change of base point, from b to the foot of the first post. -/
def entry (n : ℕ) : Path (start n) (embed n (Rectangle.zero n)) :=
  line (below (start n).property (embed n (Rectangle.zero n)).property
    (by norm_num [start,base]) (by change (0:ℝ) ≤ 1/3;norm_num))

lemma entry_in (n : ℕ) : stays (entry n) (T n) := line_in _

lemma to_anchor (j : Fin n) (r : Bool) : Good (T n ∩ B j)
    (cap j r).val (embed n (anchor j r)).val := by
  intro t
  change ∃ h : Path.segment (rail j r,5/6) (rail j r,1) t ∈ core n,
    (⟨_,h⟩ : core n) ∈ T n ∩ B j
  rw [coords_segment]
  dsimp only
  rw [mix_same]
  exact ⟨rail_mem j r (le_mix t (by norm_num) (by norm_num))
      (mix_le t (by norm_num) (by norm_num)),.inr (rail_clear j r),
    lt_mix t (by norm_num) (by norm_num),inner j r⟩

def link (j : Fin n) (r : Bool) : Path (cap j r) (embed n (anchor j r)) := line (to_anchor j r)

theorem links_T (j : Fin n) (r : Bool) : stays (link j r) (T n) :=
  fun t => ((line_in (x := cap j r) (y := embed n (anchor j r)) (to_anchor j r)) t).1
theorem links_B (j : Fin n) (r : Bool) : stays (link j r) (B j) :=
  fun t => ((line_in (x := cap j r) (y := embed n (anchor j r)) (to_anchor j r)) t).2

lemma arm_agrees (j : Fin n) (r : Bool) :
    arr (entry n) ≫ arr ((arm j r).map (embed n).continuous) = arr (leg j r) ≫ arr (link j r) :=
  (Posts.tree n).2 ((entry n).trans ((arm j r).map (embed n).continuous))
    ((leg j r).trans (link j r)) (join_in (entry_in n) (arm_in j r))
    (join_in (leg_T j r) (links_T j r))

lemma bar_agrees (j : Fin n) :
    arr (Posts.cross j) ≫ arr (link j true) =
      arr (link j false) ≫ arr ((bar j).map (embed n).continuous) :=
  (Posts.strip j).2 ((Posts.cross j).trans (link j true))
    ((link j false).trans ((bar j).map (embed n).continuous))
    (join_in (cross_B j) (links_B j true)) (join_in (links_B j false) (bar_in j))

lemma exchange {G : Type} [Groupoid G] {x y a b u v : G} (d : x ⟶ y)
    (p : x ⟶ a) (q : x ⟶ b) (c : a ⟶ b) (P : y ⟶ u) (Q : y ⟶ v) (C : u ⟶ v)
    (l : a ⟶ u) (r : b ⟶ v) (h : d ≫ P = p ≫ l) (k : d ≫ Q = q ≫ r) (w : c ≫ r = l ≫ C) :
    d ≫ ((P ≫ C) ≫ Groupoid.inv Q) ≫ Groupoid.inv d = (p ≫ c) ≫ Groupoid.inv q := by
  simp only [Groupoid.inv_eq_inv]
  apply (cancel_mono (d ≫ Q)).mp
  simp only [Category.assoc,IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [k,IsIso.inv_hom_id_assoc,← Category.assoc,h,Category.assoc,w]

def fromGraph (n : ℕ) :
    FundamentalGroup (graph n) (Rectangle.zero n) ≃* FundamentalGroup (core n) (start n) :=
  (MulEquiv.ofBijective (FundamentalGroup.map (embed n) (Rectangle.zero n))
    (Radial.ladder_inclusion _)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (entry n)).symm

theorem same_class (j : Fin n) :
    fromGraph n (FundamentalGroup.fromArrow (arr (Grid.around j))) =
      FundamentalGroup.fromArrow (arr (Ladder.polygon j)) := by
  have e := exchange (arr (entry n)) _ _ _ _ _ _ _ _ (arm_agrees j false)
    (arm_agrees j true) (bar_agrees j)
  change FundamentalGroup.fromArrow
      (arr (entry n) ≫ arr ((Grid.around j).map (embed n).continuous) ≫ Groupoid.inv (arr (entry n))) = _
  rw [Grid.around,Path.map_trans,Path.map_trans,← Path.map_symm]
  exact congrArg FundamentalGroup.fromArrow e

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Compare
