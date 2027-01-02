import Arche.Drills.Items.ThreeWays
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

set_option autoImplicit false

namespace Arche.Developments.ThreeWays.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.circle.degree.three-ways`, stated in the solution of the
problem "Any four points".
-/

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Drills.Items.ThreeWays

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of the triangle `A B P`. -/
def cross (A B P : Plane) : ℝ := (B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)

theorem dist_sq (P Q : Plane) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- The distance of `P` from the line `AB`, times the length `AB`, is twice the area. -/
theorem infDist_mul (A B P : Plane) (h : A ≠ B) :
    Metric.infDist P line[ℝ, A, B] * dist A B = |cross A B P| := by
  have hd : 0 < dist A B := dist_pos.mpr h
  have hL := dist_sq A B
  have hL0 : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 ≠ 0 := by rw [← hL]; positivity
  have ne : (line[ℝ, A, B] : Set Plane).Nonempty := ⟨A, left_mem_affineSpan_pair ℝ A B⟩
  have pt (s : ℝ) (i : Fin 2) : AffineMap.lineMap A B s i = s * (B i - A i) + A i := by
    simp [AffineMap.lineMap_apply]
  apply le_antisymm
  · set s : ℝ := ((P 0 - A 0) * (B 0 - A 0) + (P 1 - A 1) * (B 1 - A 1)) /
      ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) with hs
    have h1 := Metric.infDist_le_dist_of_mem (x := P)
      (AffineMap.lineMap_mem_affineSpan_pair s A B)
    refine (mul_le_mul_of_nonneg_right h1 hd.le).trans (le_of_eq ?_)
    rw [← abs_of_nonneg (mul_nonneg dist_nonneg hd.le), ← sq_eq_sq_iff_abs_eq_abs, mul_pow, hL,
      dist_sq, pt, pt, cross]
    have hs' : s * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) =
        (P 0 - A 0) * (B 0 - A 0) + (P 1 - A 1) * (B 1 - A 1) := div_mul_cancel₀ _ hL0
    linear_combination (s * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) -
      ((P 0 - A 0) * (B 0 - A 0) + (P 1 - A 1) * (B 1 - A 1))) * hs'
  · rw [← div_le_iff₀ hd, Metric.le_infDist ne]
    intro X hX
    obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
    rw [div_le_iff₀ hd]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hL, dist_sq, pt, pt, cross]
    nlinarith [sq_nonneg ((P 0 - (s * (B 0 - A 0) + A 0)) * (B 0 - A 0) +
      (P 1 - (s * (B 1 - A 1) + A 1)) * (B 1 - A 1))]

/-- For three points `A ≠ B` and `P` of a circle of radius `r`, the distance of `P` from the line
`AB` times the diameter is `PA · PB`. -/
theorem infDist_circle (O A B P : Plane) (r : ℝ) (h : A ≠ B) (hA : dist A O = r)
    (hB : dist B O = r) (hP : dist P O = r) :
    Metric.infDist P line[ℝ, A, B] * (2 * r) = dist P A * dist P B := by
  have hd : 0 < dist A B := dist_pos.mpr h
  have hr : 0 ≤ r := hA ▸ dist_nonneg
  have h1 : |cross A B P| * (2 * r) = dist A B * (dist P A * dist P B) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have eA := dist_sq A O
    have eB := dist_sq B O
    have eP := dist_sq P O
    rw [hA] at eA
    rw [hB] at eB
    rw [hP] at eP
    simp only [mul_pow, sq_abs, dist_sq, cross]
    obtain ⟨a, ha⟩ : ∃ a, a = A 0 - O 0 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = A 1 - O 1 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = B 0 - O 0 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = B 1 - O 1 := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = P 0 - O 0 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = P 1 - O 1 := ⟨_, rfl⟩
    rw [← ha, ← hb] at eA
    rw [← hc, ← hd] at eB
    rw [← hp, ← hq] at eP
    rw [show B 0 - A 0 = c - a by linarith, show P 1 - A 1 = q - b by linarith,
      show B 1 - A 1 = d - b by linarith, show P 0 - A 0 = p - a by linarith,
      show A 0 - B 0 = a - c by linarith, show A 1 - B 1 = b - d by linarith,
      show P 0 - B 0 = p - c by linarith, show P 1 - B 1 = q - d by linarith]
    clear ha hb hc hd hp hq hA hB hP
    grind
  have h2 := infDist_mul A B P h
  refine mul_right_cancel₀ hd.ne' ?_
  linear_combination 2 * r * h2 + h1

/-- The function `2 sin((t - α)/2) sin((t - β)/2)` of the problem. -/
noncomputable def g (α β t : ℝ) : ℝ := 2 * Real.sin ((t - α) / 2) * Real.sin ((t - β) / 2)

/-- For real `α`, `β` the function `g` is `cos((α - β)/2) - cos(t - (α + β)/2)`, and it is in `T` and
has the degree `1`. For four points `A`, `B`, `C`, `D` of a circle in the plane, of any centre and any
radius, with neighbours `A, B` and `B, C` and `C, D` and `D, A` different so that the four lines are
defined, and for a point `P` of the circle, the product of the distances of `P` from the lines `AB`
and `CD` is the product of its distances from the lines `BC` and `DA`. -/
theorem certificate :
    IsRing ∧
    (∀ α β t : ℝ, g α β t = Real.cos ((α - β) / 2) - Real.cos (t - (α + β) / 2)) ∧
    (∀ α β : ℝ, ∃ f : Trig, fn f = g α β ∧ deg f = 1) ∧
    (∀ (O A B C D P : Plane) (r : ℝ), A ∈ Metric.sphere O r → B ∈ Metric.sphere O r →
      C ∈ Metric.sphere O r → D ∈ Metric.sphere O r → P ∈ Metric.sphere O r →
      A ≠ B → B ≠ C → C ≠ D → D ≠ A →
      Metric.infDist P line[ℝ, A, B] * Metric.infDist P line[ℝ, C, D] =
        Metric.infDist P line[ℝ, B, C] * Metric.infDist P line[ℝ, D, A]) := by
  have hg (α β t : ℝ) : g α β t = Real.cos ((α - β) / 2) - Real.cos (t - (α + β) / 2) := by
    rw [g, show (α - β) / 2 = (t - β) / 2 - (t - α) / 2 by ring,
      show t - (α + β) / 2 = (t - β) / 2 + (t - α) / 2 by ring, Real.cos_sub, Real.cos_add]
    ring
  refine ⟨isRing, hg, fun α β => ⟨line (Real.cos ((α - β) / 2)) (-Real.cos ((α + β) / 2))
    (-Real.sin ((α + β) / 2)), ?_, deg_line ?_⟩, ?_⟩
  · ext t
    refine Complex.ofReal_injective ?_
    rw [fn_apply, val_line, hg, Real.cos_sub t]
    congr 1
    ring
  · by_contra! h
    have := Real.cos_sq_add_sin_sq ((α + β) / 2)
    rw [neg_eq_zero.mp h.1, neg_eq_zero.mp h.2] at this
    norm_num at this
  · intro O A B C D P r hA hB hC hD hP h1 h2 h3 h4
    rw [Metric.mem_sphere] at hA hB hC hD hP
    have hr : r ≠ 0 := by
      rintro rfl
      exact h1 ((dist_eq_zero.mp hA).trans (dist_eq_zero.mp hB).symm)
    have e1 := infDist_circle O A B P r h1 hA hB hP
    have e2 := infDist_circle O C D P r h3 hC hD hP
    have e3 := infDist_circle O B C P r h2 hB hC hP
    have e4 := infDist_circle O D A P r h4 hD hA hP
    refine mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hr)) ?_
    calc _ = (Metric.infDist P line[ℝ, A, B] * (2 * r)) *
          (Metric.infDist P line[ℝ, C, D] * (2 * r)) := by ring
      _ = (Metric.infDist P line[ℝ, B, C] * (2 * r)) *
          (Metric.infDist P line[ℝ, D, A] * (2 * r)) := by rw [e1, e2, e3, e4]; ring
      _ = _ := by ring

end Arche.Developments.ThreeWays.Claim7
