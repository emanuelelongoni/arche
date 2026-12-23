import Mathlib
import Arche.Lessons.Hyperbolic.Angles

noncomputable section
namespace Arche.Lessons.Hyperbolic.FalseSimilar
open Real UpperHalfPlane MeasureTheory Set

open Angles

def Quarter (A B C : ℍ) := angle A B C = π/4 ∧ angle B C A = π/4 ∧ angle C A B = π/4

lemma first {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : arccos ((cosh b * cosh c - cosh a)/(sinh b*sinh c)) = π/4) :
    0 < b ∧ 0 < c ∧ cosh b * cosh c - cosh a = cos (π/4) * (sinh b*sinh c) := by
  have p := pi_pos
  rcases hb.eq_or_lt with rfl|pb
  · simp [arccos_zero] at h; linarith
  rcases hc.eq_or_lt with rfl|pc
  · simp [arccos_zero] at h; linarith
  refine ⟨pb,pc,?_⟩
  let u := (cosh b * cosh c - cosh a)/(sinh b*sinh c)
  change arccos u = _ at h
  have lo : -1 ≤ u := by
    by_contra! e
    linarith [arccos_of_le_neg_one e.le]
  have hi : u ≤ 1 := by
    by_contra! e
    linarith [arccos_of_one_le e.le]
  have eq := cos_arccos lo hi
  rw [h] at eq
  exact (div_eq_iff (mul_pos (sinh_pos_iff.mpr pb) (sinh_pos_iff.mpr pc)).ne').mp eq.symm

lemma gram {a b c : ℝ}
    (h : cosh b * cosh c - cosh a = cos (π/4) * (sinh b*sinh c)) :
    (sin (π/4)*sinh b*sinh c)^2 =
      1-cosh a^2-cosh b^2-cosh c^2+2*cosh a*cosh b*cosh c := by
  rw [mul_pow,mul_pow,sin_sq]
  have e := congrArg (fun t : ℝ => t^2) h
  rw [mul_pow, mul_pow (sinh b), sinh_sq, sinh_sq] at e
  rw [sinh_sq, sinh_sq]
  linear_combination e

/-- geo.hyperbolic.false-similar.witness. The second cosine law at a quarter-angle triple. -/
theorem sideLength {A B C : ℍ} (h : Quarter A B C) :
    0 < dist A B ∧ cosh (dist A B) = 1 + √2 := by
  unfold Quarter angle at h
  rw [dist_comm A C,dist_comm B A,dist_comm C B] at h
  have na : 0 ≤ dist B C := dist_nonneg
  have nb : 0 ≤ dist C A := dist_nonneg
  have nc : 0 ≤ dist A B := dist_nonneg
  generalize dist B C = a, dist C A = b, dist A B = c at h na nb nc ⊢
  obtain ⟨pb,pc,X⟩ := first nb nc h.1
  obtain ⟨_,pa,Y⟩ := first nc na h.2.1
  obtain ⟨_,_,Z⟩ := first na nb h.2.2
  have sa := sinh_pos_iff.mpr pa
  have sb := sinh_pos_iff.mpr pb
  have sc := sinh_pos_iff.mpr pc
  have sp := sin_pos_of_pos_of_lt_pi (show 0 < π/4 by positivity) (by linarith [pi_pos])
  have eq : sin (π/4)*sinh b*sinh c = sin (π/4)*sinh c*sinh a := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [gram X,gram Y]; ring
  have D : (sin (π/4)*sinh b*sinh c)*(sin (π/4)*sinh c*sinh a) =
      1-cosh a^2-cosh b^2-cosh c^2+2*cosh a*cosh b*cosh c := by
    rw [← eq, ← sq, gram X]
  have law : cos (π/4)+cos (π/4)^2 = sin (π/4)^2 * cosh c := by
    apply mul_right_cancel₀ (show sinh a*sinh b*sinh c^2 ≠ 0 by positivity)
    have xy := congrArg₂ (· * ·) X Y
    linear_combination -xy - sinh c^2 * Z - cosh c * D -
      (cosh a*cosh b-cosh c) * (cosh_sq_sub_sinh_sq c)
  refine ⟨pc, ?_⟩
  rw [cos_pi_div_four,sin_pi_div_four,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at law
  linarith

/-- geo.hyperbolic.false-similar.witness. Even one corresponding side cannot double. -/
theorem witness : ∃ A B C : ℍ, Angles.Proper A B C ∧ Quarter A B C ∧
    ∀ D E F : ℍ, Quarter D E F → dist D E ≠ 2 * dist A B := by
  have p : 0 < π/4 := by positivity
  obtain ⟨A,B,C,pr,h⟩ := triangle p p p (by linarith)
  refine ⟨A,B,C,pr,h,?_⟩
  intro D E F k e
  obtain ⟨hp,hq⟩ := sideLength (show Quarter A B C from h)
  have he := cosh_strictMonoOn.injOn dist_nonneg hp.le ((sideLength k).2.trans hq.symm)
  linarith

end Arche.Lessons.Hyperbolic.FalseSimilar
