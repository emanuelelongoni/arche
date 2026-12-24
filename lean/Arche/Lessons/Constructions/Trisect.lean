import Arche.Lessons.Straightedge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! The angle of 60° cannot be divided into three equal parts with ruler and compass. -/

noncomputable section
namespace Arche.Lessons.Constructions.Trisect

open Arche.Straightedge Polynomial Module IntermediateField
open Arche.Straightedge.Figure

/-- `2 cos 20°`. -/
def x : ℝ := 2 * Real.cos (Real.pi / 9)

/-- The equation. -/
lemma equation : x^3 - 3 * x - 1 = 0 := by
  have h := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h
  unfold x
  linear_combination (-2) * h

/-- No rational root. -/
lemma no_rational_root (q : ℚ) : q^3 - 3 * q - 1 ≠ 0 := by
  intro h
  let p : ℤ[X] := X^3 - C 3 * X - C 1
  have m : p.Monic := by unfold p; monicity!
  have root : aeval q p = 0 := by
    simp only [p, map_sub, map_pow, map_mul, aeval_X, aeval_C]
    norm_num
    exact h
  obtain ⟨n, rfl, d⟩ := exists_integer_of_is_root_of_monic m root
  have c0 : p.coeff 0 = -1 := by simp [p]
  rw [c0, dvd_neg, ← isUnit_iff_dvd_one, Int.isUnit_iff] at d
  obtain rfl | rfl := d <;> norm_num at h

def cubic : ℚ[X] := X^3 - C 3 * X - C 1

lemma cubic_irreducible : Irreducible cubic := by
  have deg : cubic.natDegree = 3 := by unfold cubic; compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) fun q hq => ?_
  exact no_rational_root q (by simpa [cubic, IsRoot] using hq)

lemma degree : finrank ℚ ℚ⟮x⟯ = 3 := by
  have mon : cubic.Monic := by unfold cubic; monicity!
  have root : aeval x cubic = 0 := by simpa [cubic] using equation
  have hi : IsIntegral ℚ x := ⟨cubic, mon, root⟩
  rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic cubic_irreducible root mon]
  unfold cubic
  compute_degree!

/-- The conclusion for `2 cos 20°`. -/
lemma not_marked : ¬ Xmark x := by
  intro h
  obtain ⟨n, d⟩ := required _ h
  rw [degree] at d
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (dvd_of_eq d))

lemma cos_not_marked : ¬ Xmark (Real.cos (Real.pi / 9)) := by
  intro h
  apply not_marked
  have two : Xmark 2 := by
    change (2 : ℝ) ∈ drawn
    norm_num
  exact times two h

/-- From a marked point one marks its first coordinate. -/
lemma first_coordinate {u v : ℝ} (h : Marked (point u v)) : Xmark u := by
  obtain ⟨E, t, hu, -⟩ := forward h
  exact reverse t hu

/-- The unit circle is drawn. -/
lemma unit_circle : Marked (.circle 0 0 (-1)) :=
  roundPoint .origin .unit (by norm_num [Cc]) (by norm_num) (by norm_num)

/-- A point of the unit circle is marked, if twice its first coordinate is marked on the axis. -/
lemma on_circle {u v : ℝ} (h : Xmark (2 * u)) (ne : 2 * u ≠ 0) (one : u^2 + v^2 = 1) :
    Marked (point u v) :=
  .lc (bisect h .origin ne) unit_circle (by unfold L; ring) (by unfold Cc; linarith)

lemma sixty : Marked (point (Real.cos (Real.pi / 3)) (Real.sin (Real.pi / 3))) := by
  apply on_circle _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _) <;>
    rw [Real.cos_pi_div_three]
  · simpa using Marked.unit
  · norm_num

lemma thirty : Marked (point (Real.cos (Real.pi / 6)) (Real.sin (Real.pi / 6))) := by
  have e : 2 * Real.cos (Real.pi / 6) = √3 := by rw [Real.cos_pi_div_six]; ring
  apply on_circle _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _) <;> rw [e]
  · apply squareMark
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · positivity

/-- geo.constructions.false-trisect.witness. The angle of 60° is given by marked points, but the
point at 20° cannot be marked, and neither can the number `cos 20°`. The angle of 90° can be
divided. -/
theorem no_trisection :
    (x = 2 * Real.cos (Real.pi / 9) ∧ x^3 - 3 * x - 1 = 0 ∧ Irreducible cubic ∧
      finrank ℚ ℚ⟮x⟯ = 3) ∧
    ¬ Xmark (Real.cos (Real.pi / 9)) ∧
    Marked (point (Real.cos (Real.pi / 3)) (Real.sin (Real.pi / 3))) ∧
    ¬ Marked (point (Real.cos (Real.pi / 3 / 3)) (Real.sin (Real.pi / 3 / 3))) ∧
    Marked (point (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2))) ∧
    Marked (point (Real.cos (Real.pi / 2 / 3)) (Real.sin (Real.pi / 2 / 3))) := by
  refine ⟨⟨rfl, equation, cubic_irreducible, degree⟩, cos_not_marked, sixty, ?_, ?_, ?_⟩
  · rw [show Real.pi / 3 / 3 = Real.pi / 9 by ring]
    exact fun h => cos_not_marked (first_coordinate h)
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact (transfer 1).mp .unit
  · rw [show Real.pi / 2 / 3 = Real.pi / 6 by ring]
    exact thirty

end Arche.Lessons.Constructions.Trisect
