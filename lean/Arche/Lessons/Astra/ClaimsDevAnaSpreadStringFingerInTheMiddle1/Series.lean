import Mathlib
open Real Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Series

def triangle (a x : ℝ) := if x ≤ a then x/a else (1-x)/(1-a)
def b (a : ℝ) (n : ℕ) := 2 * sin (n*π*a) / (a*(1-a)*π^2*n^2)
def tone (a x : ℝ) (n : ℕ) := b a n * sin (n*π*x)

lemma parabola (y : ℝ) (hy : |y| ≤ 2) :
    HasSum (fun n : ℕ => 1 / (n:ℝ)^2 * cos (n*π*y))
      (π^2 * ((|y|/2)^2 - |y|/2 + 6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=1) (by decide)
    (show |y|/2 ∈ Icc (0:ℝ) 1 from ⟨by positivity,by linarith⟩)
  rw [show 2 * 1 = (2:ℕ) by decide, ← bernoulliFun,bernoulliFun_two] at h
  norm_num [Nat.factorial] at h
  convert h using 1
  · funext n
    rw [show 2*π*n*(|y|/2) = n*π*|y| by ring]
    rcases le_total 0 y with h'|h'
    · simp [abs_of_nonneg h']
    · simp [abs_of_nonpos h']
  · ring

lemma base {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (tone a x) (triangle a x) := by
  obtain ⟨ap,al⟩ := ha
  obtain ⟨xp,xl⟩ := hx
  have h := ((parabola (a-x) (by rw [abs_le]; constructor <;> linarith)).sub
    (parabola (a+x) (by rw [abs_le]; constructor <;> linarith))).div_const (a*(1-a)*π^2)
  convert h using 1
  · funext n
    unfold tone b
    rw [mul_sub,mul_add,cos_sub,cos_add]
    ring
  · rw [abs_of_nonneg (show 0 ≤ a+x by linarith)]
    unfold triangle
    have hp := sub_pos.mpr al
    split
    · rw [abs_of_nonneg (show 0 ≤ a-x by linarith)]
      field_simp; ring
    · rw [abs_of_nonpos (show a-x ≤ 0 by linarith)]
      field_simp; ring
