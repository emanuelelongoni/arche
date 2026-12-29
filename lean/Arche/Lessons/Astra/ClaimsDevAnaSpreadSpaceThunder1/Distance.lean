import Mathlib
open Set Real
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Distance
noncomputable section

abbrev P := EuclideanSpace ℝ (Fin 2)
def vertical (h : ℝ) := dist (!₂[1,0] : P) !₂[0,h]
def horizontal (s : ℝ) := dist (0:P) !₂[s,1]

private lemma heights (h : ℝ) : vertical h ^ 2 = 1+h^2 := by
  rw [vertical,dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,sq_abs]

private lemma across (s : ℝ) : horizontal s ^ 2 = 1+s^2 := by
  rw [horizontal,dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,sq_abs,add_comm]

theorem certificate :
    vertical '' Icc 0 3 = Icc 1 (√10) ∧
    horizontal '' {s | |s| ≤ 3/2} = Icc 1 (√13 / 2) ∧
    3*√10 - 3 ∈ Ioo 6.4 6.5 ∧
    3*√13/2 - 3 ∈ Ioo 2.4 2.5 := by
  have h10 := sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have h13 := sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have hn := sqrt_nonneg 10
  have hm := sqrt_nonneg 13
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext d
    constructor
    · rintro ⟨h, ⟨h0,h3⟩, rfl⟩
      have hv : 0 ≤ vertical h := dist_nonneg
      constructor <;> nlinarith [heights h]
    · rintro ⟨h1,h2⟩
      have he := sq_sqrt (show 0 ≤ d^2 - 1 by nlinarith)
      refine ⟨√(d^2 - 1), ⟨sqrt_nonneg _, by nlinarith⟩, ?_⟩
      apply (sq_eq_sq₀ (show 0 ≤ vertical _ from dist_nonneg) (by linarith)).mp
      rw [heights,he]
      ring
  · ext d
    constructor
    · rintro ⟨s,hs,rfl⟩
      have h := abs_le.mp (show |s| ≤ 3/2 from hs)
      have hv : 0 ≤ horizontal s := dist_nonneg
      constructor <;> nlinarith [across s,h.1,h.2]
    · rintro ⟨h1,h2⟩
      have he := sq_sqrt (show 0 ≤ d^2 - 1 by nlinarith)
      refine ⟨√(d^2 - 1), ?_, ?_⟩
      · change |√(d^2-1)| ≤ 3/2
        rw [abs_of_nonneg (sqrt_nonneg _)]
        nlinarith
      · apply (sq_eq_sq₀ (show 0 ≤ horizontal _ from dist_nonneg) (by linarith)).mp
        rw [across,he]
        ring
  · constructor <;> nlinarith
  · constructor <;> nlinarith

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Distance
