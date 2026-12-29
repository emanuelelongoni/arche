import Mathlib
import Arche.Lessons.LieGroups.Products


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Robot

open NormedSpace Asymptotics
open scoped Matrix.Norms.Operator Topology

noncomputable def drive (h : ℝ) (p : ℝ × ℝ × ℝ) :=
  (p.1 + h * Real.cos p.2.2, p.2.1 + h * Real.sin p.2.2, p.2.2)
noncomputable def turn (h : ℝ) (p : ℝ × ℝ × ℝ) := (p.1,p.2.1,p.2.2 + h)

theorem pose (h : ℝ) :
    turn (-h) (drive (-h) (turn h (drive h (0,0,0)))) =
    (h - h * Real.cos h, -h * Real.sin h, 0) := by
  simp [turn, drive, sub_eq_add_neg]

theorem certificate {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    ((fun h : ℝ => exp (h • X) * exp (h • Y) * exp ((-h) • X) * exp ((-h) • Y)
      - 1 - h^2 • (X*Y - Y*X)) =O[𝓝 0] fun h => h^3) ∧
    (let D : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,1; 0,0,0; 0,0,0]
     let T : Matrix (Fin 3) (Fin 3) ℝ := !![0,-1,0; 1,0,0; 0,0,0]
     D*T - T*D = !![0,0,0; 0,0,-1; 0,0,0]) := by
  constructor
  · simpa only [smul_neg, neg_smul] using! Arche.Lessons.LieGroups.Products.rectangle X Y
  · dsimp
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Robot
