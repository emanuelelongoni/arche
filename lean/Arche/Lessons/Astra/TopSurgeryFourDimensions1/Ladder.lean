import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Posts
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Labels

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Ladder
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

open Posts

/-- In a component of the overlap, first move horizontally to that
component's rail. This works even on the vertical boundary of a hole. -/
lemma setback (j : Fin n) (x : core n) (t : unitInterval) :
    min (1/3) |x.val.1-c j| ≤ |mix t x.val.1 (rail j (side j x))-c j| := by
  by_cases e : c j < x.val.1
  · have s : side j x = true := by simp [side,e]
    rw [s,abs_of_pos (sub_pos.mpr e)]
    apply le_trans _ (le_abs_self _)
    apply le_sub_iff_add_le.mpr
    apply le_mix
    · linarith [min_le_right (1/3:ℝ) (x.val.1-c j)]
    · have h : rail j true = c j + 1/3 := by simp [rail,c]; ring
      rw [h]
      linarith [min_le_left (1/3:ℝ) (x.val.1-c j)]
  · have s : side j x = false := by simp [side,e]
    rw [s,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt e))]
    apply le_trans _ (neg_le_abs _)
    rw [neg_sub,neg_sub]
    apply le_sub_comm.mp
    apply mix_le
    · linarith [min_le_right (1/3:ℝ) (c j-x.val.1)]
    · have h : rail j false = c j - 1/3 := by simp [rail,c]; ring
      rw [h]
      linarith [min_le_left (1/3:ℝ) (c j-x.val.1)]

lemma shift_rail (j : Fin n) (x : core n) (u : x ∈ T n) (v : x ∈ B j) :
    Good (T n ∩ B j) x.val (rail j (side j x),x.val.2) := by
  intro t
  rw [coords_segment]
  dsimp only
  rw [mix_same]
  let r := side j x
  let z := mix t x.val.1 (rail j r)
  have a : (j.val:ℝ) < z := lt_mix t v.2.1 (inner j r).1
  have b : z < (j.val:ℝ)+1 := mix_lt t v.2.2 (inner j r).2
  obtain ⟨_,_,m,k⟩ := bounds x
  obtain ⟨l,w⟩ := unit_bounds j
  have h : ∀ i : Fin n, 1/6 ≤ |z-c i| := by
    intro i
    by_cases ne : j = i
    · subst i
      exact le_trans (le_min (by norm_num) (no_middle (j := j) (x := x) ⟨u,v⟩)) (setback j x t)
    exact le_trans (by norm_num) (other ne a.le b.le)
  refine ⟨safe (u := z) (by linarith) (by linarith) m k (.inr (.inr h)),?_,v.1,a,b⟩
  rcases u with h|h
  · exact .inl h
  · exact .inr (clear_cell a.le b.le (lt_of_lt_of_le (lt_min (by norm_num) (h j)) (setback j x t)))

lemma up_rail (j : Fin n) (x : core n) (v : x ∈ B j) (r : Bool) :
    Good (T n ∩ B j) (rail j r,x.val.2) (cap j r).val := by
  intro t
  rw [coords_segment]
  dsimp only [cap]
  rw [mix_same]
  obtain ⟨_,_,m,k⟩ := bounds x
  exact ⟨rail_mem j r (le_mix t m (by norm_num)) (mix_le t k (by norm_num)),
    .inr (rail_clear j r),lt_mix t v.1 (by norm_num),inner j r⟩

lemma overlap (j : Fin n) (x : core n) (u : x ∈ T n) (v : x ∈ B j) :
    (∃ p : Path (cap j false) x, stays p (T n ∩ B j)) ∨
    (∃ p : Path (cap j true) x, stays p (T n ∩ B j)) := by
  obtain ⟨p,hp⟩ := bend (x := x) (y := cap j (side j x)) _ (shift_rail j x u v)
    (up_rail j x v (side j x))
  have g : ∃ q : Path (cap j (side j x)) x, stays q (T n ∩ B j) := ⟨p.symm,reverse_in hp⟩
  cases h : side j x with
  | false => exact .inl (h ▸ g)
  | true => exact .inr (h ▸ g)

def frame (n : ℕ) : Frame (core n) (Fin n) where
  o := start n
  T := T n
  B := B
  oT := .inl (by norm_num [start,base])
  cover := Strips.cover
  disjoint := Strips.disjoint
  L j := cap j false
  R j := cap j true
  a j := leg j false
  b j := leg j true
  cross := Posts.cross
  aT j := leg_T j false
  bT j := leg_T j true
  crossB := cross_B
  side := Strips.side
  left j := by
    simp only [side,cap,rail,c,Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
    linarith
  right j := by
    simp only [side,cap,rail,c,ite_true,decide_eq_true_iff]
    linarith
  sep := Strips.sep
  reachT := (tree n).1
  reachB j := (strip j).1
  overlap := overlap
  tree := (tree n).2
  strips j := (strip j).2

/-- b to the left foot, up, across, down to the right foot and back to b. -/
def polygon (j : Fin n) : Path (start n) (start n) :=
  ((leg j false).trans (Posts.cross j)).trans (leg j true).symm

def basis (n : ℕ) : FreeGroup (Fin n) ≃* FundamentalGroup (core n) (start n) :=
  Labels.basis (frame n)

theorem basis_of (j : Fin n) :
    basis n (FreeGroup.of j) = FundamentalGroup.fromArrow (arr (polygon j)) :=
  Labels.basis_of (frame n) j

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Ladder
