import Arche.Lessons.Astra.LevelsAboveTreatises.LinearRods

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearChances

open Matrix LinearRods Filter Topology
noncomputable section

def step : Table := (1/6:ℝ) • M
def fixed : Vec := ![7/20,8/20,5/20]
def s : Vec := ![-1,0,1]
def t : Vec := ![1,-1,0]

theorem rows :
    ![(7:ℝ),8,5] ᵥ* M = ![42,48,30] ∧ fixed ᵥ* step = fixed ∧
    s ᵥ* step = (1/3:ℝ) • s ∧ t ᵥ* step = (1/6:ℝ) • t := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext j <;> fin_cases j <;>
    norm_num [vecMul,dotProduct,Fin.sum_univ_succ,step,M,fixed,s,t]

theorem powers (p : Vec) (hp : p 0+p 1+p 2 = 1) (n : ℕ) :
    p ᵥ* step^n = fixed + ((p 2-5/20)*(1/3)^n) • s + ((8/20-p 1)*(1/6)^n) • t := by
  induction n with
  | zero =>
    simp only [pow_zero, vecMul_one, mul_one]
    ext i
    fin_cases i <;> simp [fixed,s,t]
    linarith
  | succ n ih =>
    rw [pow_succ, ← vecMul_vecMul, ih]
    simp only [add_vecMul, smul_vecMul, rows.2.1, rows.2.2.1, rows.2.2.2,
      smul_smul, pow_succ, mul_assoc]

theorem chances (p : Vec) (hp : p 0+p 1+p 2 = 1) :
    Tendsto (fun n : ℕ => p ᵥ* step^n) atTop (𝓝 fixed) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)
  simp_rw [powers p hp]
  simpa using ((tendsto_const_nhds (x := fixed)).add
    ((a.const_mul (p 2-5/20)).smul (tendsto_const_nhds (x := s)))).add
    ((b.const_mul (8/20-p 1)).smul (tendsto_const_nhds (x := t)))

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearChances
