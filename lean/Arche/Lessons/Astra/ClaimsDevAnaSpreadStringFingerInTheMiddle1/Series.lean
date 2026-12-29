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
    rw [mul_sub _ a x,mul_add,cos_sub,cos_add]
    rw [← div_div]
    ring
  · rw [abs_of_nonneg (show 0 ≤ a+x by linarith)]
    unfold triangle
    have hp := sub_pos.mpr al
    split
    · rw [abs_of_nonneg (show 0 ≤ a-x by linarith)]
      field_simp; ring
    · rw [abs_of_nonpos (show a-x ≤ 0 by linarith)]
      field_simp; ring

def Extension (a : ℝ) (F : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, F x = triangle a x) ∧ (∀ x, F (-x) = -F x) ∧ Function.Periodic F 2

lemma period (a : ℝ) : Function.Periodic (tone a) 2 := by
  intro x
  funext n
  unfold tone
  rw [show n*π*(x+2) = n*π*x + n*(2*π) by ring, sin_add_nat_mul_two_pi]

lemma neg (a x : ℝ) : tone a (-x) = -tone a x := by
  funext n
  simp [tone]

/-- The term at n = 0 vanishes, so the natural-number sums begin effectively at n = 1. -/
theorem certificate {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (∀ x ∈ Icc (0:ℝ) 1, HasSum (tone a x) (triangle a x) ∧
      Summable (fun n => |tone a x n|)) ∧
    (∃ F, Extension a F) ∧
    ∀ F, Extension a F → ∀ x t : ℝ,
      HasSum (fun n : ℕ => b a n * cos (n*π*t) * sin (n*π*x)) ((F (x+t) + F (x-t))/2) := by
  refine ⟨fun _ hx => ⟨base ha hx,(base ha hx).summable.abs⟩,?_,?_⟩
  · refine ⟨fun x => ∑' n, tone a x n,fun _ hx => (base ha hx).tsum_eq,?_,?_⟩
    · intro x
      dsimp only
      rw [neg]
      exact tsum_neg
    · intro x
      dsimp only
      rw [period a x]
  rintro F ⟨hf,ho,hp⟩ x t
  have all (y : ℝ) : HasSum (tone a y) (F y) := by
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ) < 2) y (-1)
    rw [← (hp.zsmul m).sub_eq y,← ((period a).zsmul m).sub_eq y]
    generalize y - m • (2:ℝ) = z at *
    obtain ⟨l,u⟩ := hm
    by_cases h : 0 ≤ z
    · have hz : z ∈ Icc (0:ℝ) 1 := ⟨h, by linarith⟩
      rw [hf z hz]
      exact base ha hz
    · have hz : -z ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have e := base ha hz
      rw [← hf _ hz,ho,neg] at e
      simpa using e.neg
  apply (((all (x+t)).add (all (x-t))).div_const 2).congr_fun
  intro n
  unfold tone
  rw [mul_add,mul_sub,sin_add,sin_sub]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Series
