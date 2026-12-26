import Arche.Lessons.Constructions.Fold
import Arche.Lessons.Constructions.CosineSums
import Arche.Lessons.Next.N3Reach.SharedC

/-! The regular polygon with 7 sides: its cubic equation and the fold that solves it. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.FoldHeptagon

open Polynomial Module IntermediateField Real EuclideanGeometry
open Arche.Straightedge (Xmark required)
open Arche.Lessons.Constructions Fold SharedC

/-- `2 cos (2πk/7)`. -/
abbrev c (k : ℤ) : ℝ := CosineSums.c 7 k

/-- `ζ^k + ζ^(-k) = 2 cos (2πk/7)` for `ζ = e^(2πi/7)`. -/
lemma as_powers (k : ℤ) : Complex.exp (2 * π * Complex.I / 7) ^ k +
    Complex.exp (2 * π * Complex.I / 7) ^ (-k) = (c k : ℂ) := by
  rw [← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul]
  unfold c CosineSums.c
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

/-- The equation, for `ζ^k` in place of `ζ`: the square, the cube, and the sum of all powers. -/
lemma equation (k : ℤ) (hk : c k + c (2*k) + c (3*k) = -1) :
    c k ^ 3 + c k ^ 2 - 2 * c k - 1 = 0 := by
  have z : c 0 = 2 := by simp [CosineSums.c]
  have sq : c k ^ 2 = c (2*k) + 2 := by
    rw [sq, CosineSums.c_mul, sub_self, ← two_mul]
    exact congrArg _ z
  have cube : c k ^ 3 = c (3*k) + 3 * c k := by
    rw [pow_succ, sq, add_mul, CosineSums.c_mul, show 2*k + k = 3*k by ring,
      show 2*k - k = k by ring]
    ring
  linear_combination sq + cube + hk

lemma sum_three : c 1 + c 2 + c 3 = -1 := by
  have h := CosineSums.c_sum 7 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have z : CosineSums.c 7 ((0 : ℕ) : ℤ) = 2 := by simp [CosineSums.c]
  have h4 := CosineSums.c_eq 7 4 3 1 (by norm_num)
  have h5 := CosineSums.c_eq 7 5 2 1 (by norm_num)
  have h6 := CosineSums.c_eq 7 6 1 1 (by norm_num)
  rw [z] at h
  push_cast at h
  linarith

/-- All three numbers are roots, by the same calculation. -/
lemma roots : (c 1 ^ 3 + c 1 ^ 2 - 2 * c 1 - 1 = 0) ∧ (c 2 ^ 3 + c 2 ^ 2 - 2 * c 2 - 1 = 0) ∧
    (c 3 ^ 3 + c 3 ^ 2 - 2 * c 3 - 1 = 0) := by
  have s := sum_three
  have h4 := CosineSums.c_eq 7 4 3 1 (by norm_num)
  have h6 := CosineSums.c_eq 7 6 1 1 (by norm_num)
  have h9 := CosineSums.c_eq 7 9 2 1 (by norm_num)
  refine ⟨equation 1 (by norm_num; exact s), equation 2 ?_, equation 3 ?_⟩ <;> norm_num only
  · linarith
  · linarith

/-- The size of the three roots. -/
lemma decimals : (1.2469 < c 1 ∧ c 1 < 1.2470) ∧ (-0.4451 < c 2 ∧ c 2 < -0.4450) ∧
    (-1.8020 < c 3 ∧ c 3 < -1.8019) := by
  have pos := pi_pos
  obtain ⟨r1, r2, r3⟩ := roots
  have p1 : 0 < c 1 := by
    have := cos_pos_of_mem_Ioo (x := 2 * π * (1 : ℤ) / (7 : ℕ))
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold c CosineSums.c; linarith
  have p2 : c 2 < 0 := by
    have := cos_neg_of_pi_div_two_lt_of_lt (x := 2 * π * (2 : ℤ) / (7 : ℕ))
      (by push_cast; linarith) (by push_cast; linarith)
    unfold c CosineSums.c; linarith
  have twothirds : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have q2 : -1 < c 2 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π * (2 : ℤ) / (7 : ℕ)) (y := 2 * π / 3)
      (by positivity) (by linarith) (by push_cast; linarith)
    unfold c CosineSums.c; linarith
  have p3 : c 3 < -1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π / 3) (y := 2 * π * (3 : ℤ) / (7 : ℕ))
      (by positivity) (by push_cast; linarith) (by push_cast; linarith)
    unfold c CosineSums.c; linarith
  have q3 : -2 ≤ c 3 := by
    have := neg_one_le_cos (2 * π * (3 : ℤ) / (7 : ℕ))
    unfold c CosineSums.c; linarith
  generalize c 1 = x at *
  generalize c 2 = y at *
  generalize c 3 = z at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra! h
  · nlinarith [mul_nonneg p1.le (sub_nonneg.mpr h), mul_nonneg (mul_nonneg p1.le p1.le) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg p1.le (sub_nonneg.mpr h), mul_nonneg (mul_nonneg p1.le p1.le) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q2.le), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p2.le), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q3), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p3.le), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)]

/-- The three numbers are all real roots. -/
lemma root_iff (t : ℝ) : t^3 + t^2 - 2*t - 1 = 0 ↔ t = c 1 ∨ t = c 2 ∨ t = c 3 := by
  obtain ⟨r1, r2, r3⟩ := roots
  constructor
  · intro h
    obtain ⟨⟨a, _⟩, ⟨b, b'⟩, _, d⟩ := decimals
    by_contra! ne
    obtain ⟨n1, n2, n3⟩ := ne
    -- The second factor after division by `t - c 1`, and then after division by `t - c 2`.
    have e1 : t^2 + t * c 1 + c 1^2 + t + c 1 - 2 = 0 := by
      apply (mul_eq_zero.mp (?_ : (t - c 1) * _ = 0)).resolve_left (sub_ne_zero.mpr n1)
      linear_combination h - r1
    have e2 : c 2^2 + c 2 * c 1 + c 1^2 + c 2 + c 1 - 2 = 0 := by
      apply (mul_eq_zero.mp (?_ : (c 2 - c 1) * _ = 0)).resolve_left (by linarith)
      linear_combination r2 - r1
    have e3 : t + c 2 + c 1 + 1 = 0 := by
      apply (mul_eq_zero.mp (?_ : (t - c 2) * _ = 0)).resolve_left (sub_ne_zero.mpr n2)
      linear_combination e1 - e2
    exact n3 (by linarith [sum_three])
  · rintro (rfl | rfl | rfl)
    exacts [r1, r2, r3]

/-- The polynomial `X³ + X² - 2X - 1`. -/
def f : ℚ[X] := X^3 + X^2 - C 2 * X - 1

lemma f_deg : f.natDegree = 3 := by unfold f; compute_degree!
lemma f_monic : f.Monic := by unfold f; monicity!

/-- A rational root would be 1 or -1, and the values there are -1 and 1. -/
lemma f_irreducible : Irreducible f := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [f_deg]; decide)
  intro q hq
  have z : aeval q (X^3 + X^2 - C 2 * X - 1 : ℤ[X]) = 0 := by
    have : f.eval q = 0 := hq
    rw [map_sub, map_sub, map_add, map_mul, map_pow, map_pow, aeval_C, aeval_X, map_one]
    simpa [f] using this
  have mon : (X^3 + X^2 - C 2 * X - 1 : ℤ[X]).Monic := by monicity!
  obtain ⟨m, hm, d⟩ := exists_integer_of_is_root_of_monic mon z
  have d1 : m ∣ 1 := by simpa [coeff_zero_eq_eval_zero] using d
  have one : f.eval 1 = -1 := by norm_num [f]
  have neg : f.eval (-1) = 1 := by norm_num [f]
  have root : f.eval (m : ℚ) = 0 := by rw [show (m : ℚ) = q by rw [hm]; simp]; exact hq
  obtain rfl | rfl := Int.isUnit_iff.mp (isUnit_of_dvd_one d1)
  · rw [Int.cast_one, one] at root; norm_num at root
  · rw [Int.cast_neg, Int.cast_one, neg] at root; norm_num at root

lemma degree : finrank ℚ ℚ⟮c 1⟯ = 3 := by
  have root : aeval (c 1) f = 0 := by
    have := roots.1
    simpa [f] using this
  rw [adjoin.finrank ⟨f, f_monic, by simpa [aeval_def] using root⟩,
    ← minpoly.eq_of_irreducible_of_monic f_irreducible root f_monic, f_deg]

/-- The number cannot be constructed, and the polygon cannot be drawn. -/
lemma no_drawing : ¬ Xmark (c 1) ∧ ¬ Drawable 7 := by
  have no : ¬ Xmark (c 1) := by
    intro h
    obtain ⟨n, hn⟩ := required _ h
    rw [degree] at hn
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (dvd_of_eq hn))
  refine ⟨no, fun h => no ?_⟩
  have m := (two_mul_iff _).mpr ((drawable_iff (by norm_num)).mp h)
  simpa [c, CosineSums.c] using m

/-- The check of a crease. The midpoints lie on it, and the segments are perpendicular to it. -/
lemma check {t : ℝ} (h : t^3 + t^2 - 2*t - 1 = 0) :
    reflection (slopeLine t (-t - t^2)) !₂[1, 1] = !₂[1 + 2*t, -1] ∧
    reflection (slopeLine t (-t - t^2)) !₂[-1, -2] = !₂[1, -2 - 2/t] := by
  have nz : t ≠ 0 := by rintro rfl; norm_num at h
  constructor
  · apply mirror
    · rw [mem_slopeLine, midpoint_eq_smul_add]
      simp
      ring
    · rw [slopeLine_direction, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq,
        midpoint_eq_smul_add]
      simp
      ring
  · apply mirror
    · rw [mem_slopeLine, midpoint_eq_smul_add]
      simp
      field_simp
      linear_combination h
    · rw [slopeLine_direction, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq,
        midpoint_eq_smul_add]
      simp
      field_simp
      ring

/-- fld.reach.eg-fold-heptagon. The cubic equation of `t = 2 cos (2π/7)` and its three roots, the
degree and the impossible drawing, the three creases, and the check. -/
theorem heptagon :
    (Complex.exp (2 * π * Complex.I / 7) + (Complex.exp (2 * π * Complex.I / 7))⁻¹ =
        ((2 * cos (2 * π / 7) : ℝ) : ℂ) ∧
      (∀ t : ℝ, t^3 + t^2 - 2*t - 1 = 0 ↔
        t = 2 * cos (2 * π / 7) ∨ t = 2 * cos (4 * π / 7) ∨ t = 2 * cos (6 * π / 7)) ∧
      finrank ℚ ℚ⟮2 * cos (2 * π / 7)⟯ = 3 ∧
      ¬ Xmark (2 * cos (2 * π / 7)) ∧ ¬ Drawable 7) ∧
    ((∀ ℓ : AffineSubspace ℝ Plane, (finrank ℝ ℓ.direction = 1 ∧ ∃ _ : Nonempty ℓ,
        reflection ℓ !₂[1, 1] 1 = -1 ∧ reflection ℓ !₂[-1, -2] 0 = 1) ↔
        ∃ t, (t = 2 * cos (2 * π / 7) ∨ t = 2 * cos (4 * π / 7) ∨ t = 2 * cos (6 * π / 7)) ∧
          ℓ = slopeLine t (-t - t^2)) ∧
      (∀ t u : ℝ, (slopeLine t u : Set Plane) = {z | z 1 = t * z 0 + u}) ∧
      ((1.2469 < 2 * cos (2 * π / 7) ∧ 2 * cos (2 * π / 7) < 1.2470) ∧
        (-0.4451 < 2 * cos (4 * π / 7) ∧ 2 * cos (4 * π / 7) < -0.4450) ∧
        (-1.8020 < 2 * cos (6 * π / 7) ∧ 2 * cos (6 * π / 7) < -1.8019))) ∧
    ∀ t : ℝ, t^3 + t^2 - 2*t - 1 = 0 →
      reflection (slopeLine t (-t - t^2)) !₂[1, 1] = !₂[1 + 2*t, -1] ∧
      reflection (slopeLine t (-t - t^2)) !₂[-1, -2] = !₂[1, -2 - 2/t] := by
  have e1 : c 1 = 2 * cos (2 * π / 7) := by simp [c, CosineSums.c]
  have e2 : c 2 = 2 * cos (4 * π / 7) := by unfold c CosineSums.c; congr 2; push_cast; ring
  have e3 : c 3 = 2 * cos (6 * π / 7) := by unfold c CosineSums.c; congr 2; push_cast; ring
  have w := as_powers 1
  rw [zpow_one, zpow_neg_one] at w
  have R := root_iff
  have N := no_drawing
  have S := decimals
  have G : finrank ℚ ℚ⟮2 * cos (2 * π / 7)⟯ = 3 := by rw [← e1]; exact degree
  rw [e1] at w N
  simp only [e1, e2, e3] at R S
  refine ⟨⟨w, R, G, N⟩, ⟨fun ℓ => ?_, fun t u => ?_, S⟩, ?_⟩
  · have b := isFold_iff 1 (-2) (-1) ℓ
    simp only [IsFold, neg_neg] at b
    rw [b]
    refine exists_congr fun t => ?_
    rw [← R]
    refine and_congr ?_ ?_
    · constructor <;> intro h <;> linear_combination h
    · rw [neg_one_mul]
  · ext z
    exact mem_slopeLine t u z
  · intro t h
    exact check h

end Arche.Lessons.Next.N3Reach.FoldHeptagon
