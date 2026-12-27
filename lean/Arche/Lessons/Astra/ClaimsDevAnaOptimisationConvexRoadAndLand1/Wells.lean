import Mathlib
open Set Real
open scoped RealInnerProductSpace

namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Wells
noncomputable section
abbrev P := EuclideanSpace ℝ (Fin 2)

def L (p q r x : P) := dist x p + dist x q + dist x r
def unit (p x : P) := ‖x-p‖⁻¹ • (x-p)

private lemma one {x p : P} (h : x ≠ p) : ‖unit p x‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

private lemma support {x p : P} (h : x ≠ p) (y : P) :
    dist x p + ⟪unit p x, y-x⟫ ≤ dist y p := by
  have hh : ⟪unit p x, x-p⟫ = dist x p := by
    rw [unit, real_inner_smul_left, real_inner_self_eq_norm_sq, dist_eq_norm]
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    field_simp
  rw [← hh, ← inner_add_right, show x-p+(y-x) = y-p by abel, dist_eq_norm]
  exact (le_abs_self _).trans (by simpa [one h] using abs_real_inner_le_norm (unit p x) (y-p))

private lemma third {u v w : P} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : u+v+w = 0) : ⟪u,v⟫ = -1/2 := by
  have hi := norm_add_sq_real u v
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, hu,hv,hw] at hi
  linarith

theorem three :
    (∀ p q r : P, ConvexOn ℝ univ (L p q r)) ∧
    (∀ p q r x : P, x ≠ p → x ≠ q → x ≠ r →
      unit p x + unit q x + unit r x = 0 → ∀ y, L p q r x ≤ L p q r y) ∧
    (∀ u v w : P, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → u+v+w = 0 →
      ⟪u,v⟫ = -1/2 ∧ ⟪u,w⟫ = -1/2 ∧ ⟪v,w⟫ = -1/2) := by
  refine ⟨fun p q r => ((convexOn_dist p convex_univ).add (convexOn_dist q convex_univ)).add
    (convexOn_dist r convex_univ), ?_, ?_⟩
  · intro p q r x hp hq hr hs y
    have h := congrArg (fun z : P => ⟪z, y-x⟫) hs
    simp only [inner_add_left, inner_zero_left] at h
    unfold L
    linarith [support hp y, support hq y, support hr y]
  · intro u v w hu hv hw h
    exact ⟨third hu hv hw h, third hu hw hv (by rw [add_right_comm,h]),
      third hv hw hu (by rw [add_comm, ← add_assoc,h])⟩

theorem village (p q r : P) (hq : q ≠ p) (hr : r ≠ p)
    (h : ⟪unit p q,unit p r⟫ ≤ -1/2) (x : P) :
    dist p q + dist p r ≤ L p q r x := by
  have hn : ‖unit p q + unit p r‖ ≤ 1 := by
    have e := norm_add_sq_real (unit p q) (unit p r)
    rw [one hq, one hr] at e
    nlinarith
  have he : ⟪unit p q + unit p r, x-p⟫ ≤ dist x p := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn))
  have swap (a : P) : unit a p = -unit p a := by
    rw [unit, unit, norm_sub_rev p a, ← neg_sub a p, smul_neg]
  have a := support hq.symm x
  have b := support hr.symm x
  rw [swap, inner_neg_left] at a b
  rw [inner_add_left] at he
  unfold L
  linarith
#check dist_add_dist_eq_iff
#print StrictConvexOn
