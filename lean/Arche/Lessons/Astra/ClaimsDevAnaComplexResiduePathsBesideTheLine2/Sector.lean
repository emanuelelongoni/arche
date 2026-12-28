import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Sector
open Complex
open scoped Real
noncomputable section

def turn (t : ℝ) := exp ((t : ℂ) * (2 * π * I))
def repeats (n : ℕ) (t : ℝ) :=
  ∀ r : ℝ, 0 ≤ r → 1 + ((r : ℂ) * turn t)^n = 1 + (r : ℂ)^n

lemma same (s t : ℝ) : turn s = turn t ↔ ∃ j : ℤ, s = t + j := by
  rw [turn, turn, exp_eq_exp_iff_exists_int]
  have ne : (2 * π * I : ℂ) ≠ 0 := by exact_mod_cast (show (2 * (π:ℂ) * I : ℂ) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  simp_rw [← add_mul, mul_left_inj' ne]
  norm_cast

lemma raise (t : ℝ) (n : ℕ) : turn t ^ n = turn (n*t) := by
  simp only [turn, ← exp_natCast_mul, ofReal_mul,ofReal_natCast,mul_assoc]

lemma least (n : ℕ) (hn : 0 < n) :
    IsLeast {t : ℝ | 0 < t ∧ repeats n t} (1/n) := by
  have hp : (0:ℝ) < n := by positivity
  have he : turn 0 = 1 := by simp [turn]
  constructor
  · refine ⟨by positivity, fun r _ => ?_⟩
    rw [mul_pow,raise,show (n:ℝ)*(1/n) = 1 by field_simp,
      (same 1 0).mpr ⟨1,by norm_num⟩,he,mul_one]
  · rintro t ⟨ht,h⟩
    have e := h 1 zero_le_one
    simp only [ofReal_one,one_mul,one_pow,add_right_inj,raise] at e
    obtain ⟨j,hj⟩ := (same _ _).mp (e.trans he.symm)
    have hpos : (0:ℝ) < j := by linarith [mul_pos hp ht]
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show (1:ℤ) ≤ j from
      Int.add_one_le_of_lt (by exact_mod_cast hpos : (0:ℤ) < j))
    rw [div_le_iff₀ hp]
    nlinarith

def den (z : ℂ) := 1+z^6
def poles := {z : ℂ | (∃ r t : ℝ, 0 < r ∧ 0 < t ∧ t < 1/3 ∧ z = r * turn t) ∧
  meromorphicOrderAt den⁻¹ z < 0}

lemma pole (z : ℂ) : meromorphicOrderAt den⁻¹ z < 0 ↔ z^6 = -1 := by
  have ha : AnalyticAt ℂ den z := by unfold den; fun_prop
  rw [meromorphicOrderAt_inv,ha.meromorphicOrderAt_eq]
  by_cases h : z^6 = -1
  · have nz : z ≠ 0 := by rintro rfl; norm_num at h
    have d : deriv den z = 6*z^5 := by
      unfold den
      simp
    rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [den,h]) (by rw [d]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ nz))]
    norm_num [h]
    exact WithTop.coe_lt_coe.mpr (show (-1:ℤ) < 0 by decide)
  · have e : den z ≠ 0 := fun he => h (by unfold den at he; linear_combination he)
    rw [ha.analyticOrderAt_eq_zero.mpr e]
    simp [h]

lemma half : turn (1/2) = -1 := by
  rw [turn,show ((↑((1:ℝ)/2)) * (2*π*I) : ℂ) = π*I by push_cast; ring,exp_pi_mul_I]

lemma pair : poles = {turn (1/12),turn (1/4)} := by
  ext z
  simp only [poles,Set.mem_ofPred_eq,pole,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨r,t,hr,ht,hu,rfl⟩,h⟩
    have en := congrArg norm h
    have hn : ‖turn t‖ = 1 := by simp [turn,norm_exp]
    rw [norm_pow,norm_mul,hn,mul_one,norm_real,Real.norm_of_nonneg hr.le,norm_neg,norm_one] at en
    have hr1 : r = 1 := by
      apply (pow_left_strictMonoOn₀ (show (6:ℕ) ≠ 0 by decide)).injOn hr.le zero_le_one
      simpa using en
    subst r
    rw [ofReal_one,one_mul,raise,← half] at h
    obtain ⟨j,hj⟩ := (same _ _).mp h
    norm_num at hj
    have lo : (-1:ℝ) < j := by linarith
    have hi : (j:ℝ) < 2 := by linarith
    have l : (-1:ℤ) < j := by exact_mod_cast lo
    have u : j < 2 := by exact_mod_cast hi
    interval_cases j
    · left; norm_num at hj; rw [show t = 1/12 by linarith]; simp
    · right; norm_num at hj; rw [show t = 1/4 by linarith]; simp
  · rintro (rfl|rfl)
    · refine ⟨⟨1,1/12,by norm_num,by norm_num,by norm_num,by simp⟩,?_⟩
      rw [raise,← half]; congr 1; norm_num
    · refine ⟨⟨1,1/4,by norm_num,by norm_num,by norm_num,by simp⟩,?_⟩
      rw [raise,← half,same]; exact ⟨1,by norm_num⟩

theorem certificate :
    IsLeast {t : ℝ | 0 < t ∧ repeats 5 t} (1/5) ∧
    IsLeast {t : ℝ | 0 < t ∧ repeats 6 t} (1/6) ∧
    poles = {turn (1/12),turn (1/4)} ∧ poles.ncard = 2 := by
  refine ⟨least 5 (by decide),least 6 (by decide),pair,?_⟩
  rw [pair]
  apply Set.ncard_pair
  intro h
  obtain ⟨j,hj⟩ := (same _ _).mp h
  have lo : (-1:ℝ) < j := by linarith
  have hi : (j:ℝ) < 0 := by linarith
  have l : (-1:ℤ) < j := by exact_mod_cast lo
  have u : j < 0 := by exact_mod_cast hi
  omega

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Sector
