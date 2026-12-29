import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Powers
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}

def Cpow (n i : ℕ) := df (2*i+(n-2)) / (df (n-2) * df (2*i+1))

theorem sin_odd (k : ℕ) :
    (∫ s in Icc (0:ℝ) (π/2), Real.sin s ^ (2*k+1)) = df (2*k) / df (2*k+1) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  induction k with
  | zero => simp [df,Nat.doubleFactorial]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, integral_sin_pow,ih,
      show 2*(k+1)=2*k+2 by omega,df_two (2*k),df_two (2*k+1)]
    simp only [Real.sin_zero,Real.sin_pi_div_two,Real.cos_pi_div_two,mul_zero,
      zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,zero_div,zero_add]
    push_cast
    have := df_pos (2*k+1)
    field_simp
    ring

theorem raised (i k : ℕ) (a : ℝ) :
    raise k (fun y => a*y^(2*i)) =
    fun y => ((2*((i:ℝ)+k)+3)*a) * y^(2*i) := by
  funext y
  unfold raise
  rw [deriv_const_mul_field,deriv_pow_field]
  cases i with
  | zero => simp
  | succ j =>
    rw [show 2*(j+1)-1=2*j+1 by omega,show 2*(j+1)=2*j+1+1 by omega,pow_succ _ (2*j+1)]
    push_cast;ring

theorem core_pow (i k : ℕ) (a : ℝ) (r : ℝ) :
    core k (fun y => a*y^(2*i)) r = df (2*(i+k)+1) / df (2*i+1) * a * r^(2*i+1) := by
  induction k generalizing a with
  | zero =>
    simp [core,(df_pos (2*i+1)).ne',pow_succ];ring
  | succ k ih =>
    change core k (raise k (fun y => a*y^(2*i))) r = _
    rw [raised,ih,show 2*(i+(k+1))+1=(2*(i+k)+1)+2 by omega,df_two]
    push_cast;ring

theorem mix_pow (i k : ℕ) (a : ℝ) :
    mix (π/2) (fun s => Real.sin s ^ (2*k+1)) Real.sin (fun y => a*y^(2*i)) =
    fun r => (df (2*(i+k)) / df (2*(i+k)+1) * a) * r^(2*i) := by
  funext r
  unfold mix
  rw [← sin_odd,mul_assoc,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  dsimp only
  rw [show 2*(i+k)+1=2*k+1+2*i by omega,pow_add (Real.sin s) (2*k+1) (2*i),mul_pow]
  ring

/-- Step 1, with a scalar coefficient. -/
theorem power (hn : 2 ≤ n) (i : ℕ) (a : ℝ) :
    L n (fun y => a*y^(2*i)) = fun r => a * Cpow n i * r^(2*i+1) := by
  funext r
  unfold L Cpow base
  rcases dim_cases hn with ⟨eq,h⟩|⟨eq,h⟩
  · rw [ite_eq_left h,core_pow,show 2*i+(n-2)=2*(i+N n)+1 by omega]; ring
  · rw [ite_eq_right h,show n-1=2*N n+1 by omega,mix_pow,core_pow,
      show 2*i+(n-2)=2*(i+N n) by omega]
    have := df_pos (2*(i+N n)+1)
    have := df_pos (2*i+1)
    have := df_pos (n-2)
    field_simp

theorem Czero (n : ℕ) : Cpow n 0 = 1 := by
  simp [Cpow,show df 1 = 1 by simp [df,Nat.doubleFactorial],(df_pos (n-2)).ne']

theorem ratio (hn : 2 ≤ n) (i : ℕ) :
    (2*(i:ℝ)+3) * Cpow n (i+1) = (2*(i:ℝ)+n) * Cpow n i := by
  unfold Cpow
  rw [show 2*(i+1)+(n-2)=(2*i+(n-2))+2 by omega,
    show 2*(i+1)+1=(2*i+1)+2 by omega,df_two,df_two]
  push_cast [Nat.cast_sub hn]
  have := df_pos (n-2)
  have := df_pos (2*i+1)
  field_simp
  ring
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Powers

