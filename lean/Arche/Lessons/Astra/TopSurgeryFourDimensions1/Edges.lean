import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rectangle
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Ladder

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Edges
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

open Rectangle Posts

def treeSet (n : ℕ) := embed n ⁻¹' T n
def stripSet (j : Fin n) := embed n ⁻¹' B j

def edge (x y : graph n) (h : ∀ t, Path.segment x.val y.val t ∈ graph n) : Path x y :=
  (Path.segment _ _).codRestrict (x := x) (y := y) h

lemma edge_val (x y : graph n) (h) (t : unitInterval) :
    (edge x y h t).val = (mix t x.val.1 y.val.1,mix t x.val.2 y.val.2) :=
  coords_segment _ _ _

def horizontal (x y : graph n) (a : x.val.2 = y.val.2)
    (b : x.val.2 = 0 ∨ x.val.2 = 1) : Path x y :=
  edge x y (fun t => by
    obtain ⟨l,r,_⟩ := x.property.1
    obtain ⟨u,v,_⟩ := y.property.1
    rw [coords_segment,← a,mix_same]
    exact horiz (le_mix t l u) (mix_le t r v) b)

lemma hval (x y : graph n) (a b) (t : unitInterval) :
    (horizontal x y a b t).val = (mix t x.val.1 y.val.1,mix t x.val.2 y.val.2) :=
  coords_segment _ _ _

def bottom (x : graph n) (a : x.val.2 = 0) : Path (Rectangle.zero n) x :=
  horizontal _ _ a.symm (.inl rfl)

theorem bottom_in (x : graph n) (a : x.val.2 = 0) : stays (bottom x a) (treeSet n) := by
  intro t
  left
  change (bottom x a t).val.2 < 1/2
  rw [show (bottom x a t).val = _ from hval (Rectangle.zero n) x a.symm (.inl rfl) t]
  dsimp only [Rectangle.zero]
  rw [a,mix_same]
  norm_num

def root (n j : ℕ) (h : j ≤ n) : graph n :=
  ⟨(j,0),vert h le_rfl zero_le_one⟩

def vertical (j : ℕ) (h : j ≤ n) (x : graph n) (e : x.val.1 = j) :
    Path (root n j h) x :=
  edge _ _ (fun t => by
    obtain ⟨_,_,a,b⟩ := x.property.1
    rw [coords_segment]
    dsimp only [root]
    rw [e,mix_same]
    exact vert h (le_mix t le_rfl a) (mix_le t zero_le_one b))

lemma column_clear (n j : ℕ) : clear n j := by
  intro i
  have a := (vert (Nat.le_max_left j n) (v := 1/2) (by norm_num) (by norm_num)).2
    (⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_max_right j n)⟩)
  rw [rho_some] at a
  dsimp only at a
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)] at a
  exact lt_of_lt_of_le (by norm_num) a

lemma vertical_in (j : ℕ) (h : j ≤ n) (x : graph n) (e : x.val.1 = j) :
    stays (vertical j h x e) (treeSet n) := by
  intro t
  right
  change clear n (vertical j h x e t).val.1
  rw [vertical,edge_val]
  dsimp only [root]
  rw [e,mix_same]
  exact column_clear n j

def toPost (j : ℕ) (h : j ≤ n) (x : graph n) (e : x.val.1 = j) :
    Path (Rectangle.zero n) x :=
  (bottom (root n j h) rfl).trans (vertical j h x e)

lemma toPost_in (j : ℕ) (h : j ≤ n) (x : graph n) (e : x.val.1 = j) :
    stays (toPost j h x e) (treeSet n) :=
  join_in (bottom_in _ _) (vertical_in _ _ _ _)

def endIndex (j : Fin n) (r : Bool) : ℕ := if r then j.val+1 else j.val

lemma end_le (j : Fin n) (r : Bool) : endIndex j r ≤ n := by
  cases r
  · exact j.isLt.le
  · exact j.isLt

def summit (j : Fin n) (r : Bool) : graph n :=
  ⟨(endIndex j r,1),vert (end_le _ _) zero_le_one le_rfl⟩

def anchor (j : Fin n) (r : Bool) : graph n :=
  ⟨(rail j r,1),horiz ((unit_bounds j).1.trans (inner j r).1.le)
    ((inner j r).2.le.trans (unit_bounds j).2) (.inr rfl)⟩

def outerEdge (j : Fin n) (r : Bool) : Path (summit j r) (anchor j r) :=
  horizontal _ _ rfl (.inr rfl)

theorem outer_in (j : Fin n) (r : Bool) : stays (outerEdge j r) (treeSet n) := by
  intro t
  right
  change clear n (outerEdge j r t).val.1
  rw [show (outerEdge j r t).val = _ from hval (summit j r) (anchor j r) rfl (.inr rfl) t]
  dsimp only [summit,anchor]
  obtain ⟨l,k⟩ := inner j r
  cases r
  · have e : (endIndex j false : ℝ) = j.val := rfl
    rw [e]
    apply clear_cell (le_mix t le_rfl l.le) (mix_le t (by linarith) k.le)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    have m := mix_le t l.le le_rfl
    simp only [rail,c,Bool.false_eq_true,ite_false] at m ⊢
    linarith
  · have e : (endIndex j true : ℝ) = (j.val:ℝ)+1 := by simp [endIndex]
    rw [e]
    apply clear_cell (le_mix t (by linarith) l.le) (mix_le t le_rfl k.le)
    apply lt_of_lt_of_le _ (le_abs_self _)
    have m := le_mix t k.le le_rfl
    simp only [rail,c,ite_true] at m ⊢
    linarith

def arm (j : Fin n) (r : Bool) : Path (Rectangle.zero n) (anchor j r) :=
  (toPost _ (end_le j r) (summit j r) rfl).trans (outerEdge j r)

theorem arm_in (j : Fin n) (r : Bool) : stays (arm j r) (treeSet n) :=
  join_in (toPost_in _ _ _ _) (outer_in _ _)

theorem top_strip {i : Fin n} {x y : graph n} (a : x.val.2 = 1) (b : y.val.2 = 1)
    (l : (i.val:ℝ) < x.val.1 ∧ x.val.1 < (i.val:ℝ)+1)
    (r : (i.val:ℝ) < y.val.1 ∧ y.val.1 < (i.val:ℝ)+1) :
    stays (horizontal x y (a.trans b.symm) (.inr a)) (stripSet i) := by
  intro t
  change 5/12 < (horizontal x y (a.trans b.symm) (.inr a) t).val.2 ∧
    (i.val:ℝ) < (horizontal x y (a.trans b.symm) (.inr a) t).val.1 ∧ (horizontal x y (a.trans b.symm) (.inr a) t).val.1 < (i.val:ℝ)+1
  rw [hval]
  dsimp only
  rw [a,b,mix_same]
  exact ⟨by norm_num,lt_mix t l.1 r.1,mix_lt t l.2 r.2⟩

def bar (j : Fin n) : Path (anchor j false) (anchor j true) :=
  horizontal _ _ rfl (.inr rfl)

theorem bar_in (j : Fin n) : stays (bar j) (stripSet j) :=
  top_strip (x := anchor j false) (y := anchor j true) rfl rfl (inner j false) (inner j true)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Edges
