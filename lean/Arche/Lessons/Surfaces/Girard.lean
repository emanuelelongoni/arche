import Mathlib

namespace Arche.Lessons.Surfaces.Girard
open Real
noncomputable section

abbrev Vec := ℝ × ℝ × ℝ
def sphere (R x t : ℝ) : Vec := (R*sin t*cos x, R*sin t*sin x, R*cos t)
def tangent (f : ℝ → Vec) (z : ℝ) : Vec :=
  (deriv (fun y => (f y).1) z, deriv (fun y => (f y).2.1) z,
   deriv (fun y => (f y).2.2) z)
def dot (a b : Vec) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

lemma metric (R x t : ℝ) :
    let a := tangent (fun y => sphere R y t) x
    let b := tangent (sphere R x) t
    dot a a = R^2 * sin t ^ 2 ∧ dot a b = 0 ∧ dot b b = R^2 := by
  have hx := sin_sq_add_cos_sq x
  have ht := sin_sq_add_cos_sq t
  simp [dot, tangent, sphere]
  grind

-- In longitude and colatitude coordinates the two tangent vectors
-- have squared lengths R² sin² t and R² and are perpendicular.
def sector (R a : ℝ) :=
  ∫ _x in (0:ℝ)..a, ∫ t in (0:ℝ)..π, √((R^2 * sin t ^ 2) * R^2)

lemma single (R a : ℝ) : sector R a = 2*a*R^2 := by
  have h : (∫ t in (0:ℝ)..π, √((R^2 * sin t ^ 2) * R^2)) = 2*R^2 := by
    calc
      _ = ∫ t in (0:ℝ)..π, R^2 * sin t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le pi_pos.le] at ht
        dsimp only
        rw [show (R^2 * sin t ^ 2) * R^2 = (R^2 * sin t)^2 by ring,
          sqrt_sq (mul_nonneg (sq_nonneg _) (sin_nonneg_of_mem_Icc ht))]
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_sin]; simp; ring
  unfold sector
  simp [h]
  ring

/-- geo.surfaces.girard.proof, step 1 in spherical coordinates. -/
theorem doubleSector (R a : ℝ) :
    sector R a + sector R a = 4*a*R^2 ∧ sector R (2*π) = 4*π*R^2 := by
  rw [single, single]
  constructor <;> ring

-- The signs are coordinates in the basis of the three vertices.
abbrev Signs := Bool × Bool × Bool
def ab (s : Signs) := s.1 == s.2.1
def bc (s : Signs) := s.2.1 == s.2.2
def ca (s : Signs) := s.2.2 == s.1
def same (s : Signs) := ab s && bc s

lemma multiplicity (s : Signs) (w : ℝ) :
    (if bc s then w else 0) + (if ca s then w else 0) + (if ab s then w else 0) =
      w + 2 * (if same s then w else 0) := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp [same, ab, bc, ca] <;> ring

-- Pair every cell with its antipode before counting.
def opp (s : Signs) : Signs := (!s.1, !s.2.1, !s.2.2)
def weight (w : Signs → ℝ) (s : Signs) := (w s + w (opp s))/2
def area (w : Signs → ℝ) (p : Signs → Bool) :=
  ∑ s, if p s then weight w s else 0

lemma equalSigns (w : Signs → ℝ) :
    area w same = 2 * weight w (true,true,true) := by
  simp [area, Fintype.sum_prod_type, same, ab, bc, weight, opp]
  ring

/-- geo.surfaces.girard.proof, step 2 for the eight sign cells. -/
theorem count (w : Signs → ℝ) :
    weight w (true,true,true) =
      (area w bc + area w ca + area w ab - ∑ s, weight w s) / 4 := by
  have h : area w bc + area w ca + area w ab =
      (∑ s, weight w s) + 2 * area w same := by
    unfold area
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => multiplicity s _
  rw [h, equalSigns]
  ring

end
end Arche.Lessons.Surfaces.Girard
