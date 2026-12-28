import Mathlib

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Pieces

abbrev Point := ℝ × ℝ

/-- The directed work on t ↦ p + t v. The velocity is v and the integration
limits encode the direction of travel. -/
def edge (F : Point → Point) (p v : Point) (a b : ℝ) :=
  ∫ t in a..b, (F (p + t • v)).1 * v.1 + (F (p + t • v)).2 * v.2

/-- Choose the bottom left corner p and positive orthonormal frame u,v of
the two squares. Horizontal coordinates run from a to b, vertical from 0 to 1.
The formula also works in a general affine frame. -/
def left (F : Point → Point) (p u v : Point) (a b : ℝ) :=
  edge F p u a b + edge F (p + b • u) v 0 1 +
  edge F (p + v) u b a + edge F (p + a • u) v 1 0

def right (F : Point → Point) (p u v : Point) (a b : ℝ) :=
  edge F (p + a • u) v 0 1 + edge F (p + v) u a b +
  edge F (p + b • u) v 1 0 + edge F p u b a

lemma reverse (F : Point → Point) (p v : Point) (a b : ℝ) :
    edge F p v a b = -edge F p v b a := by
  unfold edge
  exact intervalIntegral.integral_symm _ _

lemma join {F : Point → Point} (h : Continuous F) (p v : Point) (a b c : ℝ) :
    edge F p v a b + edge F p v b c = edge F p v a c := by
  have hc : Continuous (fun t : ℝ => (F (p + t • v)).1 * v.1 + (F (p + t • v)).2 * v.2) := by
    fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)

lemma cancel {F : Point → Point} (h : Continuous F) (p u v : Point) (a b c : ℝ) :
    left F p u v a b + left F p u v b c = left F p u v a c := by
  unfold left
  linarith only [join h p u a b c, join h (p + v) u c b a, reverse F (p + b • u) v 0 1]

lemma backwards (F : Point → Point) (p u v : Point) (a b : ℝ) :
    right F p u v a b = -left F p u v a b := by
  unfold right left
  rw [reverse F (p + a • u) v 0 1, reverse F (p + v) u a b,
    reverse F (p + b • u) v 1 0, reverse F p u b a]
  ring

theorem two_pieces {F : Point → Point} (h : Continuous F) (p u v : Point)
    (first : left F p u v 0 1 = 5) (second : left F p u v 1 2 = -2) :
    left F p u v 0 2 = 3 ∧ right F p u v 0 2 = -3 := by
  rw [backwards, ← cancel h p u v 0 1 2, first, second]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Pieces
