import Arche.Lessons.Conics.DandelinEllipse
import Arche.Lessons.Next.N10Table.SharedA

/-!
# Two balls in a paper cone

Certificate for `geo.table.eg-cone`: the cone `x² + y² = z²`, the plane `√7 x + 5z = 9√2` and the two
spheres of `geo.conics.dandelin-ellipse`.
-/

namespace Arche.Lessons.Next.N10Table.EgCone

open Real Metric
open Arche.Lessons.Conics.Dandelin (Space cone plane IsCircle tangentSphere dandelin)
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics
open SharedA
open scoped RealInnerProductSpace

/-- The axis. -/
noncomputable def n : Space := !₂[0, 0, 1]

/-- The unit normal vector of the plane. -/
noncomputable def m : Space := (1 / (4 * √2)) • !₂[√7, 0, 5]

/-- The cone `x² + y² = z²`. -/
def C : Set Space := {X | X 0 ^ 2 + X 1 ^ 2 = X 2 ^ 2}

/-- The plane `√7 x + 5z = 9√2`. -/
def E : Set Space := {X | √7 * X 0 + 5 * X 2 = 9 * √2}

/-- The sphere with the centre `(0, 0, s)` and the radius `r`. -/
noncomputable def S (s r : ℝ) : Set Space := sphere !₂[0, 0, s] r

lemma two : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
lemma seven : √7 ^ 2 = 7 := sq_sqrt (by norm_num)
lemma r2 : 0 < √2 := by positivity

lemma inner_eq (X Y : Space) : ⟪X, Y⟫ = X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma inner_n (X : Space) : ⟪X, n⟫ = X 2 := by rw [inner_eq]; simp [n]

lemma norm_sq (X : Space) : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

lemma norm_n : ‖n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq]; simp [n]

/-- The vector `(√7, 0, 5)` has the length `4√2`. -/
lemma length : ‖(!₂[√7, 0, 5] : Space)‖ = 4 * √2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq, mul_pow, two]
  simp; norm_num

lemma norm_m : ‖m‖ = 1 := by
  rw [m, norm_smul, length, norm_of_nonneg (by positivity)]; field_simp

lemma kappa : ⟪m, n⟫ = 5 / (4 * √2) := by rw [inner_n]; simp [m]; ring

lemma sin_a : sin (π / 4) = 1 / √2 := by
  rw [sin_pi_div_four]; field_simp; exact two

lemma cos_a : cos (π / 4) = 1 / √2 := by rw [cos_pi_div_four, ← sin_pi_div_four, sin_a]

lemma cone_eq : cone n (π / 4) = C := by
  ext X
  change ⟪X, n⟫ ^ 2 = cos (π / 4) ^ 2 * ‖X‖ ^ 2 ↔ _ = _
  rw [inner_n, norm_sq, cos_a, div_pow, two]
  constructor <;> intro h <;> linarith

lemma plane_eq : plane m (9 / 4) = E := by
  ext X
  change ⟪X, m⟫ = 9 / 4 ↔ _ = _
  have : ⟪X, m⟫ = (√7 * X 0 + 5 * X 2) / (4 * √2) := by rw [inner_eq]; simp [m]; ring
  rw [this, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

lemma centre (s : ℝ) : s • n = !₂[0, 0, s] := by ext i; fin_cases i <;> simp [n]

/-- A ball with the centre `(0, 0, s)` and the radius `s/√2` touches the cone, in a circle. -/
theorem touches_cone {s : ℝ} (hs : 0 < s) : IsCircle (S s (s / √2) ∩ C) := by
  have h := Dandelin.step_two (s := s) norm_n (α := π / 4) (by rw [sin_a]; positivity)
    (by rw [cos_a]; positivity)
  have c := Dandelin.step_two_circle (s := s) norm_n (α := π / 4) (by rw [sin_a]; positivity)
    (by rw [cos_a]; positivity) hs.ne'
  rw [← h, tangentSphere, abs_of_pos hs, sin_a, cone_eq, centre] at c
  rw [S, div_eq_mul_one_div]; exact c

/-- The two values of `geo.conics.dandelin-ellipse`. -/
lemma value_one : (9 / 4 : ℝ) / (5 / (4 * √2) + 1 / √2) = √2 := by
  have := r2; field_simp; norm_num
lemma value_two : (9 / 4 : ℝ) / (5 / (4 * √2) - 1 / √2) = 9 * √2 := by
  have h : 5 / (4 * √2) - 1 / √2 = 1 / (4 * √2) := by have := r2; field_simp; norm_num
  rw [h]; field_simp

/-- `geo.table.eg-cone`: all claims of the example, in the order of the text. -/
theorem eg_cone :
    -- the cone
    ((∀ X, X ∈ C ↔ |⟪X, n⟫| = cos (π / 4) * ‖X‖) ∧ sin (π / 4) = 1 / √2 ∧ cos (π / 4) = 1 / √2 ∧
      (∀ s : ℝ, 0 < s → IsCircle (S s (s / √2) ∩ C)) ∧ √2 / √2 = 1 ∧ 9 * √2 / √2 = 9 ∧
      dist (!₂[0, 0, √2] : Space) !₂[0, 0, 9 * √2] = 8 * √2 ∧ 10 < 8 * √2 ∧
      Disjoint (closedBall (!₂[0, 0, √2] : Space) 1) (closedBall !₂[0, 0, 9 * √2] 9)) ∧
    -- the plane
    (‖(!₂[√7, 0, 5] : Space)‖ = 4 * √2 ∧ ‖m‖ = 1 ∧ E = plane m (9 / 4) ∧ ⟪m, n⟫ = 5 / (4 * √2) ∧
      1 / √2 < 5 / (4 * √2) ∧ (9 / 4 : ℝ) / (5 / (4 * √2) + 1 / √2) = √2 ∧
      (9 / 4 : ℝ) / (5 / (4 * √2) - 1 / √2) = 9 * √2) ∧
    -- the points of contact and the cut
    ∃ F₁ F₂ : Space, S √2 1 ∩ E = {F₁} ∧ S (9 * √2) 9 ∩ E = {F₂} ∧
      (∀ X ∈ E, X ∈ C ↔ dist X F₁ + dist X F₂ = 8) ∧ dist F₁ F₂ = 2 * √7 ∧ √(16 - 7) = 3 ∧
      ∃ g : Plane → Space, Isometry g ∧ Set.range g = E ∧ g !₂[√7, 0] = F₁ ∧ g !₂[-√7, 0] = F₂ ∧
        g '' {P | P 0 ^ 2 / 16 + P 1 ^ 2 / 9 = 1} = E ∩ C := by
  have p := r2
  have dc : dist (!₂[0, 0, √2] : Space) !₂[0, 0, 9 * √2] = 8 * √2 := by
    rw [← centre, ← centre, dist_eq_norm, ← sub_smul, norm_smul, norm_n, norm_eq_abs,
      show √2 - 9 * √2 = -(8 * √2) by ring, abs_neg, abs_of_pos (by positivity), mul_one]
  have ten : 10 < 8 * √2 := by nlinarith [two]
  have hκ : 1 / √2 < 5 / (4 * √2) := by
    rw [div_lt_div_iff₀ p (by positivity)]; nlinarith
  refine ⟨⟨fun X => ?_, sin_a, cos_a, fun s hs => touches_cone hs, div_self p.ne', by field_simp, dc,
    ten, closedBall_disjoint_closedBall (by rw [dc]; linarith)⟩, ⟨length, norm_m, plane_eq.symm, kappa, hκ,
    value_one, value_two⟩, ?_⟩
  · rw [← cone_eq]
    change _ ^ 2 = _ ↔ _
    rw [← mul_pow, ← sq_abs, sq_eq_sq₀ (abs_nonneg _) (by rw [cos_a]; positivity)]
  obtain ⟨F₁, F₂, ⟨t1, -⟩, ⟨t2, -⟩, sec, d, -⟩ := DandelinEllipse.dandelin_ellipse n m (π / 4) (9 / 4)
    √2 (9 * √2) norm_n norm_m (by positivity) (by linarith [pi_pos]) (by norm_num)
    (by rw [sin_a, kappa]; exact hκ) (by rw [sin_a, kappa, value_one]) (by rw [sin_a, kappa, value_two])
  rw [centre, sin_a, plane_eq] at t1 t2
  rw [show √2 * (1 / √2) = 1 by field_simp] at t1
  rw [show 9 * √2 * (1 / √2) = 9 by field_simp] at t2
  -- the sum of the distances
  rw [plane_eq, cone_eq, cos_a, show (9 * √2 - √2) * (1 / √2) = 8 by field_simp; norm_num] at sec
  -- the distance of the two points
  have hd : dist F₁ F₂ = 2 * √7 := by
    rw [d, kappa, show 1 - (5 / (4 * √2)) ^ 2 = (√7 / (4 * √2)) ^ 2 by
      rw [div_pow, div_pow, mul_pow, two, seven]; norm_num, sqrt_sq (by positivity)]
    field_simp; norm_num
  have nine : √(16 - 7) = 3 := by rw [show (16 - 7 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨F₁, F₂, t1, t2, sec, hd, nine, ?_⟩
  have hF1 : F₁ ∈ plane m (9 / 4) := plane_eq ▸ (t1.symm.subset rfl).2
  have hF2 : F₂ ∈ plane m (9 / 4) := plane_eq ▸ (t2.symm.subset rfl).2
  obtain ⟨g, gi, gr, e1, e2⟩ := exists_coordinates norm_m hF1 hF2 hd
  refine ⟨g, gi, gr.trans plane_eq, e1, e2, ?_⟩
  rw [← plane_eq]
  have cc : √7 ^ 2 = (4 : ℝ) ^ 2 - 3 ^ 2 := by rw [seven]; norm_num
  have set_eq : {P : Plane | P 0 ^ 2 / 16 + P 1 ^ 2 / 9 = 1} = ellipse 4 3 := by
    ext P; simp only [ellipse, Set.mem_ofPred_eq]; norm_num
  rw [set_eq]
  refine image_eq gi gr e1 e2 (fun x y => x + y = 8) (fun X hX => sec X (plane_eq ▸ hX)) fun P => ?_
  rw [show (8 : ℝ) = 2 * 4 by norm_num]
  exact ⟨fun h => (Focal.step_one (by norm_num) (by norm_num) (by positivity) cc h).2.2,
    fun h => Focal.step_two (by norm_num) (by norm_num) cc h⟩

end Arche.Lessons.Next.N10Table.EgCone
