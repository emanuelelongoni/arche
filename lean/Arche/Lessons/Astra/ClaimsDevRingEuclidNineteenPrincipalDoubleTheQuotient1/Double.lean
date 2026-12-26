import Arche.Lessons.Rings.MinusNineteen
import Arche.Lessons.Next.N1Circle.FiveHalf

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Double

open Arche.Minus19
open Arche.Lessons.Next.N1Circle (FiveHalf)
open Complex
noncomputable section

def theta : ℂ := (1 + I * (Real.sqrt 19 : ℝ))/2

/-- Use the row spacing √19/2 as the vertical unit. -/
def row (z : ℂ) : ℝ := z.im * 2 / Real.sqrt 19

lemma row_im (z : ℂ) : z.im = row z * Real.sqrt 19 / 2 := by
  unfold row
  field_simp

lemma dist_sq (z : ℂ) (a b : ℤ) :
    ‖z - (a + b*theta)‖^2 =
      (z.re - b/2 - a)^2 + 19/4 * (row z - b)^2 := by
  have sq := Real.mul_self_sqrt (show (0:ℝ) ≤ 19 by norm_num)
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp [theta, div_ofNat_re, div_ofNat_im]
  rw [row_im z]
  linear_combination ((row z - b)^2/4) * sq

/-- A gap point doubles to within 0.22 of a row in vertical units. -/
lemma next_row (z : ℂ) (b : ℤ) (hb : |row z - b| ≤ 1/2)
    (far : 1 ≤ ‖z - ((round (z.re - b/2) : ℤ) + b*theta)‖^2) :
    0.39 < |row z - b| ∧ ∃ c : ℤ, |row (2*z) - c| < 0.22 := by
  rw [dist_sq] at far
  have hr := abs_sub_round (z.re - b/2)
  have bound : (z.re - b/2 - round (z.re - b/2))^2 ≤ 1/4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (z.re - b/2 - round (z.re - b/2))]
  have lo : 0.39 < |row z - b| := by
    rw [← sq_abs (row z - b)] at far
    by_contra! h
    nlinarith [abs_nonneg (row z - b)]
  refine ⟨lo,?_⟩
  have e : row (2*z) = 2 * row z := by simp [row]; ring
  rw [e]
  rcases abs_cases (row z - b) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at lo hb
  · exact ⟨2*b+1, by rw [abs_lt]; push_cast; constructor <;> linarith⟩
  · exact ⟨2*b-1, by rw [abs_lt]; push_cast; constructor <;> linarith⟩

theorem near (z : ℂ) : ∃ a b : ℤ,
    ‖z - (a + b*theta)‖ < 1 ∨ ‖2*z - (a + b*theta)‖^2 < 0.48 := by
  let b := round (row z)
  by_cases h : ‖z - ((round (z.re - b/2) : ℤ) + b*theta)‖ < 1
  · exact ⟨_,b,Or.inl h⟩
  have far := not_lt.mp (mt (sq_lt_one_iff₀ (norm_nonneg _)).mp h)
  obtain ⟨c,hc⟩ := (next_row z b (abs_sub_round _) far).2
  refine ⟨round ((2*z).re - c/2),c,Or.inr ?_⟩
  rw [dist_sq]
  have vert : (row (2*z) - c)^2 < 0.22^2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (row (2*z) - c)]
  have horiz (x : ℝ) : (x - round x)^2 ≤ 1/4 := by
    rw [← sq_abs]; nlinarith [abs_sub_round x, abs_nonneg (x - round x)]
  linarith [horiz ((2*z).re - c/2)]

theorem contrast : (2 : FiveHalf.R) ∣ FiveHalf.el 1 1 ^ 2 := by
  refine ⟨FiveHalf.el (-2) 1, Subtype.ext ?_⟩
  simp only [FiveHalf.el]
  push_cast [FiveHalf.two_R]
  linear_combination FiveHalf.w_sq

theorem m5 :
    (∀ a b : R, a ≠ 0 → ¬ a ∣ b → ∃ x y : R, a*x+b*y ≠ 0 ∧ N (a*x+b*y) < N a) ∧
    (∀ z : ℂ, ∃ a b : ℤ,
      ‖z - (a + b*theta)‖ < 1 ∨ ‖2*z - (a + b*theta)‖^2 < 0.48) ∧
    IsPrincipalIdealRing R ∧ (2 : FiveHalf.R) ∣ FiveHalf.el 1 1 ^ 2 := by
  refine ⟨fun a b ha nd => ?_, near, principal, contrast⟩
  obtain ⟨x,y,hpos,hlt⟩ := descend ha nd
  exact ⟨x,y,fun h => hpos.ne' (nz.mpr h),hlt⟩

end
end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Double
