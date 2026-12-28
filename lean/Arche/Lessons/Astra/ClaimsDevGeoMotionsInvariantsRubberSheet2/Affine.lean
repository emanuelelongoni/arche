import Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Metric
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Circumcenter
import Arche.Drills.Items.ThreePoints
namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Affine
open Arche.Drills.Items.ThreePoints
open Arche.Lessons.First.G1Affine.Group
open scoped _root_.Affine
noncomputable section

private def P : E := !₂[1, 1]
private def Q : E := !₂[3, 2]
private def R : E := !₂[9, 5]

theorem along_the_line :
    (∀ t : ℝ, R = P + t • (Q-P) ↔ t = 4) ∧
    ∀ f : E →ᵃ[ℝ] E, f P = 0 → f Q = !₂[2,5] → f R = !₂[8,20] := by
  have eq : R = P + (4 : ℝ) • (Q-P) := by
    ext i
    fin_cases i <;> norm_num [R, P, Q]
  constructor
  · intro t
    refine ⟨fun h => ?_, by rintro rfl; exact eq⟩
    have e := congrArg (fun x : E => x 1) h
    norm_num [R, P, Q] at e
    linarith
  · intro f h k
    have d : f.linear (Q - P) = f Q - f P := f.linear_apply_vsub Q P
    rw [eq, add_comm, ← vadd_eq_add, f.map_vadd, map_smul, d, h, k]
    ext i
    fin_cases i <;> norm_num


def det (u v : E) := u 0 * v 1 - v 0 * u 1
def area (A B C : E) := |det (B-A) (C-A)| / 2
def Quarter (A B C : E) : Prop :=
  area (midpoint ℝ A B) (midpoint ℝ A C) (midpoint ℝ B C) = area A B C / 4

private theorem scale (g : Aff ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ A B C, area (g.1 A) (g.1 B) (g.1 C) = r * area A B C := by
  obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
  let e : E := !₂[1, 0]
  let d : E := !₂[0, 1]
  have sub (A B : E) : F.linear (B-A) = F B - F A := F.linear_apply_vsub B A
  have ht : Tri 0 e d := tri_iff_det.mpr (by simp [e,d])
  have ht' : Tri (g.1 0) (g.1 e) (g.1 d) :=
    (((three_images hasDim_E ht _ _ _).2 g.1 g.2 rfl rfl rfl).mp g.1.bijective).1
  have hn : det (F.linear e) (F.linear d) ≠ 0 := by
    have hh := tri_iff_det.mp ht'
    rw [← hF] at hh
    have part (x : E) : F.linear x = F x - F 0 := by simpa using sub 0 x
    rw [part, part, det, sub_ne_zero]
    simpa using hh
  have lin (x : E) : F.linear x = x 0 • F.linear e + x 1 • F.linear d := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [e, d]
  have mult (x y : E) : det (F.linear x) (F.linear y) =
      det (F.linear e) (F.linear d) * det x y := by
    rw [lin x, lin y]
    simp [det]
    ring
  refine ⟨_, abs_pos.mpr hn, fun A B C => ?_⟩
  rw [← hF, area, ← sub, ← sub, mult, abs_mul, area, mul_div_assoc]

private theorem quarter_kept : Kept Quarter := by
  intro g A B C _ h
  obtain ⟨r, _, er⟩ := scale g
  have mid (X Y : E) : midpoint ℝ (g.1 X) (g.1 Y) = g.1 (midpoint ℝ X Y) := by
    obtain ⟨F,hF⟩ := isAffine_iff_exists.1 g.2
    rw [← hF, F.map_midpoint]
  unfold Quarter at *
  rw [mid, mid, mid, er, er, h, mul_div_assoc]

private theorem quarter (A B C : E) : Quarter A B C := by
  unfold Quarter area
  have h : det (midpoint ℝ A C - midpoint ℝ A B) (midpoint ℝ B C - midpoint ℝ A B) =
      -det (B-A) (C-A) / 4 := by
    simp [det, midpoint_eq_smul_add]
    ring
  rw [h, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring



def Inside (A B C S : E) : Prop :=
  Tri A B C ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a + b + c = 1 ∧ S = a • A + b • B + c • C

def Twice (A B C : E) : Prop := A ≠ B ∧ C - A = (2:ℝ) • (B - A)

theorem sheet_words :
    (∀ (g : Aff ℝ E) (A B : E), g.1 (midpoint ℝ A B) = midpoint ℝ (g.1 A) (g.1 B)) ∧
    (∃ (g : Aff ℝ E) (P Q R : E), Tri P Q R ∧
      inner ℝ (P-Q) (R-Q) = 0 ∧ inner ℝ (g.1 P - g.1 Q) (g.1 R - g.1 Q) ≠ 0 ∧
      area P Q R = 1 ∧ area (g.1 P) (g.1 Q) (g.1 R) ≠ 1) ∧
    (∀ (g : Aff ℝ E) (P Q R : E), Twice P Q R → Twice (g.1 P) (g.1 Q) (g.1 R)) ∧
    (∀ g : Aff ℝ E, ∃ r : ℝ, 0 < r ∧ ∀ A B C, area (g.1 A) (g.1 B) (g.1 C) = r * area A B C) ∧
    (∀ (g : Aff ℝ E) (A B C D S T : E), area A B C = 2 * area D S T →
      area (g.1 A) (g.1 B) (g.1 C) = 2 * area (g.1 D) (g.1 S) (g.1 T)) ∧
    (∀ (g : Aff ℝ E) (A B C S : E), Inside A B C S → Inside (g.1 A) (g.1 B) (g.1 C) (g.1 S)) := by
  refine ⟨?_, ?_, ?_, scale, ?_, ?_⟩
  · intro g A B
    obtain ⟨F,hF⟩ := isAffine_iff_exists.1 g.2
    rw [← hF, F.map_midpoint]
  · have t : Tri !₂[1,0] 0 !₂[0,2] := tri_iff_det.mpr (by norm_num)
    have t' : Tri !₂[2,0] 0 !₂[1,2] := tri_iff_det.mpr (by norm_num)
    obtain ⟨g, ⟨e, h, k⟩, _⟩ := existsUnique_aff hasDim_E t t'
    refine ⟨g, _, _, _, t, ?_⟩
    rw [e,h,k]
    norm_num [inner_E,area,det]
  · rintro g A B C ⟨hne,e⟩
    refine ⟨g.1.injective.ne hne, ?_⟩
    obtain ⟨F,hF⟩ := isAffine_iff_exists.1 g.2
    have sub (X Y : E) : F.linear (X - Y) = F X - F Y := F.linear_apply_vsub X Y
    rw [← hF, ← sub, ← sub, e, map_smul]
  · intro g A B C D S T h
    obtain ⟨r, _, er⟩ := scale g
    rw [er, er, h]
    ring
  · rintro g A B C _ ⟨ht,a,b,c,ha,hb,hc,e,rfl⟩
    refine ⟨(((three_images hasDim_E ht _ _ _).2 g.1 g.2 rfl rfl rfl).mp g.1.bijective).1,
      a,b,c,ha,hb,hc,e,?_⟩
    obtain ⟨F,hF⟩ := isAffine_iff_exists.1 g.2
    have shift (x : E) : F x = F.linear x + F 0 := by simpa using F.map_vadd 0 x
    rw [← hF, shift, map_add, map_add, map_smul, map_smul, map_smul,
      shift A, shift B, shift C, show c = 1 - a - b by linarith]
    module



open EuclideanGeometry

/-- Distinguish the metric constructions from the truth of their conclusions. -/
theorem test_on_one :
    (∀ Q, Kept Q → (∀ A B C, Tri A B C → EqualSides A B C → Q A B C) →
      ∀ A B C, Tri A B C → Q A B C) ∧
    (∀ (g : Aff ℝ E) (A B C S : E), OnMedians A B C S →
      OnMedians (g.1 A) (g.1 B) (g.1 C) (g.1 S)) ∧
    Kept MediansMeet ∧ Kept Quarter ∧ Kept MidlinesParallel ∧
    (∀ A B C, Tri A B C → MediansMeet A B C ∧ Quarter A B C ∧ MidlinesParallel A B C) ∧
    Metric.Fails ∧
    ∀ A B C, Tri A B C →
      (∃ I : E, ∠ B A I = ∠ I A C ∧ ∠ C B I = ∠ I B A ∧ ∠ A C I = ∠ I C B) ∧
      (∃ O : E, dist O A = dist O B ∧ dist O B = dist O C) := by
  refine ⟨fun T => carry, fun g _ _ _ _ => onMedians_image g, mediansMeet_kept,
    quarter_kept, midlinesParallel_kept, fun A B C _ =>
      ⟨mediansMeet A B C, quarter A B C, midlinesParallel A B C⟩,
    Metric.fails, ?_⟩
  intro A B C ht
  let t : Affine.Triangle ℝ E := ⟨![A,B,C], affineIndependent_iff_not_collinear_set.mpr ht⟩
  have dist_eq := t.dist_circumcenter_eq_circumradius
  refine ⟨⟨t.incenter, ?_, ?_, ?_⟩, ⟨t.circumcenter, ?_, ?_⟩⟩
  · exact t.angle_incenter (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  · exact t.angle_incenter (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
  · exact t.angle_incenter (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  · rw [dist_comm _ A, dist_comm _ B]
    exact (dist_eq 0).trans (dist_eq 1).symm
  · rw [dist_comm _ B, dist_comm _ C]
    exact (dist_eq 1).trans (dist_eq 2).symm

end

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Affine
