import Mathlib

open Filter Set MeasureTheory

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Block

def h : ℝ → ℝ := (Icc (-1/2 : ℝ) (1/2)).indicator fun _ => 1

def avg (x r : ℝ) : ℝ := (∫ t in Icc (x-r) (x+r), h t) / (2*r)

def maximal (x : ℝ) := sSup (avg x '' Ioi (0:ℝ))

lemma value (x r : ℝ) :
    avg x r = volume.real (Icc (x-r) (x+r) ∩ Icc (-1/2) (1/2)) / (2*r) := by
  rw [avg,h,setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]

lemma bounded (x : ℝ) : BddAbove (avg x '' Ioi (0:ℝ)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  change 0 < r at hr
  rw [value,div_le_iff₀ (by positivity),one_mul]
  refine (measureReal_mono inter_subset_left (isCompact_Icc.measure_lt_top.ne)).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith

lemma covers (x : ℝ) (hx : 1/2 < x) : avg x (x+1/2) = 1/(2*x+1) := by
  have sub : Icc (-1/2:ℝ) (1/2) ⊆ Icc (x-(x+1/2)) (x+(x+1/2)) := by
    rintro y ⟨a,b⟩
    exact ⟨by linarith,by linarith⟩
  rw [value,inter_eq_right.mpr sub,Real.volume_real_Icc_of_le (by norm_num)]
  ring

theorem certificate :
    (∀ x : ℝ, 1/2 < x → ∃ r : ℝ, 0 < r ∧ 1/(2*x+1) ≤ avg x r) ∧
    (∀ x : ℝ, 1/2 < x → 1/(2*x+1) ≤ maximal x) ∧
    ¬ Integrable maximal volume := by
  have lower (x : ℝ) (hx : 1/2 < x) : 1/(2*x+1) ≤ maximal x := by
    rw [← covers x hx]
    exact le_csSup (bounded x) ⟨x+1/2,by rw [mem_Ioi]; linarith,rfl⟩
  refine ⟨fun x hx => ⟨x+1/2,by linarith,(covers x hx).ge⟩,lower,?_⟩
  intro hi
  apply not_integrableOn_Ioi_inv (a := 1)
  refine ((hi.const_mul (3 : ℝ)).integrableOn).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with x hx
  change 1 < x at hx
  have xp : 0 < x := by linarith
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower x (by linarith)) (by norm_num : (0:ℝ) ≤ 3))
  field_simp
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Block
end
