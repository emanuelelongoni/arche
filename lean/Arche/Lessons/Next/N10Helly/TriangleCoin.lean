import Arche.Lessons.Next.N10Helly.SmallestBall
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Certificate for `x.geo.helly.triangle-coin.solution`. The plane is `EuclideanSpace ℝ (Fin 2)`. -/

open Metric EuclideanGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Next.N10Helly.TriangleCoin
open SmallestBall (IsSmallest smallest_ball)

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The disc with the diameter `AB`. -/
noncomputable def thales (A B : Plane) : Set Plane := closedBall (midpoint ℝ A B) (dist A B / 2)

/-- `(A - X) · (B - X) = |X - M|² - |A - B|² / 4`, with the middle `M` of `AB`. -/
lemma product (A B X : Plane) :
    ⟪A - X, B - X⟫ = dist X (midpoint ℝ A B) ^ 2 - dist A B ^ 2 / 4 := by
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : X - midpoint ℝ A B = (-(1 / 2 : ℝ)) • ((A - X) + (B - X)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h2 : A - B = (A - X) - (B - X) := by abel
  rw [h1, h2, norm_smul, mul_pow, norm_add_sq_real (A - X),
    norm_sub_sq_real (A - X)]
  norm_num
  ring

/-- The angle at `X` is at least `90°` exactly if `X` lies in the disc with the diameter `AB`. -/
lemma obtuse_iff (A B X : Plane) : π / 2 ≤ ∠ A X B ↔ X ∈ thales A B := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle,
    vsub_eq_sub, vsub_eq_sub, product, thales, mem_closedBall,
    ← sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)]
  constructor <;> intro h <;> linarith

/-- Smallest-ball criterion for three points, from `geo.helly.smallest-ball` (b). -/
lemma criterion {A B C c : Plane} {R : ℝ} (h0 : 0 ≤ R) (hA : dist A c ≤ R) (hB : dist B c ≤ R)
    (hC : dist C c ≤ R) : IsSmallest {A, B, C} c R ↔
      c ∈ convexHull ℝ {s | s ∈ ({A, B, C} : Set Plane) ∧ dist s c = R} :=
  (smallest_ball ({A, B, C} : Set Plane) (Set.toFinite _).isCompact ⟨A, by simp⟩).2.1 c R h0
    (by rintro _ (rfl | rfl | rfl) <;> assumption)

/-- Step 1, part (a). -/
lemma part_a {A B C : Plane} (h : π / 2 ≤ ∠ A C B) :
    IsSmallest {A, B, C} (midpoint ℝ A B) (dist A B / 2) := by
  have hA : dist A (midpoint ℝ A B) = dist A B / 2 := by
    rw [dist_left_midpoint, Real.norm_ofNat]; ring
  have hB : dist B (midpoint ℝ A B) = dist A B / 2 := by
    rw [dist_right_midpoint, Real.norm_ofNat]; ring
  refine (criterion (by positivity) hA.le hB.le ((obtuse_iff A B C).1 h)).2 ?_
  have mA : A ∈ {s | s ∈ ({A, B, C} : Set Plane) ∧ dist s (midpoint ℝ A B) = dist A B / 2} :=
    ⟨by simp, hA⟩
  have mB : B ∈ {s | s ∈ ({A, B, C} : Set Plane) ∧ dist s (midpoint ℝ A B) = dist A B / 2} :=
    ⟨by simp, hB⟩
  exact segment_subset_convexHull mA mB (midpoint_mem_segment A B)

/-- Step 2, one corner. If `C` were not on the boundary, then `c` would be a corner, or the middle of
`A` and `B`, and the angle at `C` would be at least `90°`. -/
lemma on_boundary {A B C c : Plane} {R : ℝ} (hAC : A ≠ C) (hBC : B ≠ C)
    (hC : dist C c ≤ R) (angle : ∠ A C B < π / 2)
    (hc : c ∈ convexHull ℝ {s | s ∈ ({A, B, C} : Set Plane) ∧ dist s c = R}) :
    dist C c = R := by
  by_contra out
  refine absurd angle (not_lt.2 ((obtuse_iff A B C).2 ?_))
  have two : {s | s ∈ ({A, B, C} : Set Plane) ∧ dist s c = R} ⊆ {A, B} := by
    rintro s ⟨rfl | rfl | rfl, h⟩
    · simp
    · simp
    · exact absurd h out
  -- a single point is impossible, since then `c` is this point and `R = 0`
  have single : ∀ P : Plane, P ≠ C → ¬ {s | s ∈ ({A, B, C} : Set Plane) ∧ dist s c = R} ⊆ {P} := by
    intro P hP hh
    have e : c = P := by simpa using convexHull_mono hh hc
    obtain ⟨s, hs⟩ := convexHull_nonempty_iff.1 ⟨c, hc⟩
    have es : s = P := hh hs
    have : R = 0 := by rw [← hs.2, es, e, dist_self]
    exact hP (by rw [← e]; exact (dist_le_zero.1 (this ▸ hC)).symm)
  have hA : dist A c = R := by
    by_contra hh
    refine single B hBC fun s hs => ?_
    rcases two hs with rfl | h
    · exact absurd hs.2 hh
    · exact h
  have hB : dist B c = R := by
    by_contra hh
    refine single A hAC fun s hs => ?_
    rcases two hs with h | rfl
    · exact h
    · exact absurd hs.2 hh
  -- `c` is on the segment and has equal distances from the ends
  have seg : c ∈ segment ℝ A B := by simpa [convexHull_pair] using convexHull_mono two hc
  have mid : c = midpoint ℝ A B := by
    obtain ⟨a, b, -, -, hab, e⟩ := seg
    obtain rfl : a = 1 - b := by linarith
    have x1 : A - c = b • (A - B) := by rw [← e]; module
    have x2 : B - c = (b - 1) • (A - B) := by rw [← e]; module
    by_cases AB : A = B
    · subst AB; rw [midpoint_self, ← e]; module
    have pos : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 AB)
    have eq := hA.trans hB.symm
    rw [dist_eq_norm, dist_eq_norm, x1, x2, norm_smul, norm_smul] at eq
    have eq := mul_right_cancel₀ pos.ne' eq
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at eq
    have : b = 1 / 2 := by
      rcases abs_eq_abs.1 eq with h | h <;> linarith
    rw [← e, this, midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [thales, mem_closedBall, ← mid]
  have : dist A B = 2 * R := by
    have := dist_left_midpoint (𝕜 := ℝ) A B
    rw [← mid, hA, Real.norm_ofNat] at this
    linarith
  rw [this]; linarith

/-- The three points are not on one line, in coordinates. -/
lemma det_ne {A B C : Plane} (h : ¬ Collinear ℝ {A, B, C}) :
    (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := by
  intro z
  apply h
  by_cases AB : B = A
  · subst AB; simpa using collinear_pair ℝ B C
  rw [collinear_iff_of_mem (p₀ := A) (by simp)]
  refine ⟨B - A, ?_⟩
  have pos : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    by_contra hh
    have h0 : B 0 - A 0 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
    have h1 : B 1 - A 1 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
    exact AB (by ext i; fin_cases i <;> simp <;> linarith)
  rintro p (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨((B 0 - A 0) * (p 0 - A 0) + (B 1 - A 1) * (p 1 - A 1)) /
      ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp
    · linear_combination -(B 1 - A 1) * z
    · linear_combination (B 0 - A 0) * z

lemma dist_sq (P Q : Plane) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- There is at most one circle through three points that are not on one line. -/
lemma circle_unique {A B C : Plane} (h : ¬ Collinear ℝ {A, B, C}) {c c' : Plane} {R R' : ℝ}
    (hA : dist A c = R) (hB : dist B c = R) (hC : dist C c = R)
    (hA' : dist A c' = R') (hB' : dist B c' = R') (hC' : dist C c' = R') : c' = c ∧ R' = R := by
  have D := det_ne h
  have a := dist_sq A c; have b := dist_sq B c; have e := dist_sq C c
  have a' := dist_sq A c'; have b' := dist_sq B c'; have e' := dist_sq C c'
  rw [hA] at a; rw [hB] at b; rw [hC] at e; rw [hA'] at a'; rw [hB'] at b'; rw [hC'] at e'
  have x0 : c' 0 = c 0 := by
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left D
    linear_combination ((C 1 - A 1) * (b' - a' - b + a) - (B 1 - A 1) * (e' - a' - e + a)) / 2
  have x1 : c' 1 = c 1 := by
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left D
    linear_combination ((B 0 - A 0) * (e' - a' - e + a) - (C 0 - A 0) * (b' - a' - b + a)) / 2
  have : c' = c := by ext i; fin_cases i; exacts [x0, x1]
  exact ⟨this, by rw [← hA', ← hA, this]⟩

/-- Step 2, part (b): the smallest disc is the disc of a circle through the corners. -/
lemma part_b {A B C : Plane} (h : ¬ Collinear ℝ {A, B, C}) (a : ∠ B A C < π / 2)
    (b : ∠ C B A < π / 2) (g : ∠ A C B < π / 2) :
    ∃ c R, IsSmallest {A, B, C} c R ∧ dist A c = R ∧ dist B c = R ∧ dist C c = R := by
  obtain ⟨⟨c, R⟩, hs, -⟩ :=
    (smallest_ball ({A, B, C} : Set Plane) (Set.toFinite _).isCompact ⟨A, by simp⟩).1
  replace hs : IsSmallest ({A, B, C} : Set Plane) c R := hs
  have hA : dist A c ≤ R := hs.2.1 (by simp)
  have hB : dist B c ≤ R := hs.2.1 (by simp)
  have hC : dist C c ≤ R := hs.2.1 (by simp)
  have hc := (criterion hs.1 hA hB hC).1 hs
  have ne1 : A ≠ B := by rintro rfl; exact h (by simpa using collinear_pair ℝ A C)
  have ne2 : B ≠ C := by rintro rfl; exact h (by simpa using collinear_pair ℝ A B)
  have ne3 : C ≠ A := by
    rintro rfl; exact h (by rw [Set.pair_comm, ← Set.insert_comm]; simpa using collinear_pair ℝ C B)
  have r1 : ({A, B, C} : Set Plane) = {B, C, A} := by ext; simp; tauto
  have r2 : ({A, B, C} : Set Plane) = {C, A, B} := by ext; simp; tauto
  exact ⟨c, R, hs, on_boundary ne1.symm ne3 hA a (r1 ▸ hc), on_boundary ne2.symm ne1 hB b (r2 ▸ hc),
    on_boundary ne3.symm ne2 hC g hc⟩

/-- **x.geo.helly.triangle-coin.solution.** Let `A`, `B`, `C` be points of the plane that are not on
one line. (a) If the angle at `C` is at least `90°`, the smallest disc has the diameter `AB`.
(b) If all three angles are less than `90°`, it is the disc of the circle through the points: there
is one and only one circle through them, and its disc is the smallest. (c) For `(-5, 0)`, `(5, 0)`,
`(0, 1)` the smallest disc has the centre `(0, 0)` and the radius `5`; the only circle through the
points has the centre `(0, -12)` and the radius `13`. -/
theorem triangle_coin :
    (∀ A B C : Plane, ¬ Collinear ℝ {A, B, C} →
      (π / 2 ≤ ∠ A C B → IsSmallest {A, B, C} (midpoint ℝ A B) (dist A B / 2)) ∧
      (∠ B A C < π / 2 → ∠ C B A < π / 2 → ∠ A C B < π / 2 →
        (∃! D : Plane × ℝ, dist A D.1 = D.2 ∧ dist B D.1 = D.2 ∧ dist C D.1 = D.2) ∧
        ∀ c R, dist A c = R → dist B c = R → dist C c = R → IsSmallest {A, B, C} c R)) ∧
    ¬ Collinear ℝ {(!₂[-5, 0] : Plane), !₂[5, 0], !₂[0, 1]} ∧
    IsSmallest {(!₂[-5, 0] : Plane), !₂[5, 0], !₂[0, 1]} !₂[0, 0] 5 ∧
    ∀ (c : Plane) (R : ℝ), (dist !₂[-5, 0] c = R ∧ dist !₂[5, 0] c = R ∧ dist !₂[0, 1] c = R) ↔
      c = !₂[0, -12] ∧ R = 13 := by
  refine ⟨fun A B C h => ⟨part_a, fun a b g => ?_⟩, ?_⟩
  · obtain ⟨c, R, hs, hA, hB, hC⟩ := part_b h a b g
    refine ⟨⟨(c, R), ⟨hA, hB, hC⟩, fun D hD => ?_⟩, fun c' R' hA' hB' hC' => ?_⟩
    · have := circle_unique h hA hB hC hD.1 hD.2.1 hD.2.2
      exact Prod.ext this.1 this.2
    · obtain ⟨rfl, rfl⟩ := circle_unique h hA hB hC hA' hB' hC'
      exact hs
  -- Step 3, part (c)
  have line : ¬ Collinear ℝ {(!₂[-5, 0] : Plane), !₂[5, 0], !₂[0, 1]} := by
    intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := (!₂[-5, 0] : Plane)) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv !₂[5, 0] (by simp)
    obtain ⟨t, ht⟩ := hv !₂[0, 1] (by simp)
    have r0 := congrArg (fun p : Plane => p 0) hr
    have r1 := congrArg (fun p : Plane => p 1) hr
    have t1 := congrArg (fun p : Plane => p 1) ht
    simp at r0 r1 t1
    rcases r1 with rfl | h1
    · norm_num at r0
    · simp [h1] at t1
  have dval : ∀ {P Q : Plane} {r : ℝ}, 0 ≤ r → (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = r ^ 2 →
      dist P Q = r := fun hr h => (sq_eq_sq₀ dist_nonneg hr).1 ((dist_sq _ _).trans h)
  refine ⟨line, ?_, fun c R => ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩⟩
  · have obt : π / 2 ≤ ∠ (!₂[-5, 0] : Plane) !₂[0, 1] !₂[5, 0] := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
      simp [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num
    have := part_a obt
    have m : midpoint ℝ (!₂[-5, 0] : Plane) !₂[5, 0] = !₂[0, 0] := by
      rw [midpoint_eq_smul_add]; ext i; fin_cases i <;> simp
    have d : dist (!₂[-5, 0] : Plane) !₂[5, 0] = 10 := dval (by norm_num) (by norm_num)
    rw [m, d] at this
    norm_num at this
    simpa using this
  · exact circle_unique line (dval (by norm_num) (by norm_num)) (dval (by norm_num) (by norm_num))
      (dval (by norm_num) (by norm_num)) h1 h2 h3
  · rintro ⟨rfl, rfl⟩
    exact ⟨dval (by norm_num) (by norm_num), dval (by norm_num) (by norm_num),
      dval (by norm_num) (by norm_num)⟩

end Arche.Lessons.Next.N10Helly.TriangleCoin
