import Arche.Lessons.ConservationLaws.EntropyJump
import Arche.Lessons.ConservationLaws.Pieces
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Steps
open Set Arche.Lessons.ConservationLaws
noncomputable section

def start (a b x : ℝ) := if x < 0 then a else b
def standing (a b : ℝ) (p : ℝ × ℝ) := start a b p.1

theorem stationary {a b : ℝ} (e : burgers b = burgers a) :
    IsEntropySolution burgers (start a b) (standing a b) ↔ b ≤ a := by
  have L : Piece (standing a b) (fun _ => a) (leftOf (fun _ => 0) Upper) :=
    Piece.const (isOpen_Upper.inter (isOpen_lt continuous_fst continuous_const))
      inter_subset_left (fun p h => by simp [standing,start,show p.1 < 0 from h.2])
  have R : Piece (standing a b) (fun _ => b) (rightOf (fun _ => 0) Upper) :=
    Piece.const (W := rightOf (fun _ => 0) Upper) (u := standing a b) (c := b) (isOpen_rightOf (I := univ) continuousOn_const isOpen_Upper fun _ _ => trivial)
      rightOf_subset (fun p h => by simp [standing,start,not_lt.mpr (show 0 < p.1 from h.2).le])
  have cv : StrictConvexOn ℝ univ burgers := by
    refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
    simp only [smul_eq_mul, burgers]
    have h := mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hv' : v = 1 - u := by linarith
    subst v
    nlinarith
  have c : ∀ t ∈ Ioi (0:ℝ), ((0:ℝ),t) ∈ Upper := fun _ ht => ht
  have eq := (EntropyJump.entropy_jump (um := fun _ => a) (up := fun _ => b)
    (s := fun _ => 0) burgers_smooth isOpen_Ioi contDiffOn_const isOpen_Upper
    (fun _ h => h) c L.contDiffOn R.contDiffOn
    (fun t h => L.limit (c t h) rfl) (fun t h => R.limit (c t h) rfl)
    (fun p h => h.elim (L.equation p) (R.equation p)) (by simp [e])).2 cv
  refine ⟨fun h => eq.mp h.entropy 1 (by simp), fun h =>
    ⟨Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const,
     ⟨max |a| |b|,fun p _ => ?_⟩, eq.mpr (fun _ _ => h), ∅, by simp, fun r _ => ?_⟩⟩
  · unfold standing start
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  · simp [standing]
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Steps
