import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Powers

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Powers Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}

theorem core_init (k : ℕ) (h : Sm m) :
    core k m 0 = 0 ∧ deriv (core k m) 0 = df (2*k+1) * m 0 := by
  induction k generalizing m with
  | zero =>
    have d := ((hasDerivAt_id' 0).mul (diff h 0)).deriv
    exact ⟨zero_mul _,by simpa [df,Nat.doubleFactorial] using! d⟩
  | succ k ih =>
    obtain ⟨d,f⟩ := ih (smRaise k h)
    refine ⟨d,?_⟩
    change deriv (core k (raise k m)) 0 = _
    rw [f,show 2*(k+1)+1=(2*k+1)+2 by omega,df_two]
    unfold raise;push_cast;ring

theorem init (hn : 2 ≤ n) (h : Sm m) : L n m 0 = 0 ∧ deriv (L n m) 0 = m 0 := by
  let l := fun x : ℝ => m 0*x^(2*0:ℕ)
  have f : Sm l := by simp [l];exact contDiff_const
  have eq : base n m 0 = base n l 0 := by
    unfold base;split <;> simp [mix,l]
  have z := core_init (N n) (smBase n h)
  have d : deriv (L n m) 0 = deriv (L n l) 0 := by
    unfold L
    rw [deriv_div_const,deriv_div_const,z.2,(core_init (N n) (smBase n f)).2,eq]
  refine ⟨by unfold L; rw [z.1,zero_div],d.trans ?_⟩
  unfold l
  rw [power hn,Czero]
  simp

theorem Dpow (a : ℝ) (i : ℕ) :
    deriv (fun y : ℝ => a*y^(i+1)) = fun y => a*(i+1:ℝ)*y^i := by
  funext y
  rw [deriv_const_mul_field,deriv_pow_field]
  push_cast; simp [mul_assoc]

theorem Apow (n i : ℕ) (a : ℝ) :
    A n (fun y => a*y^(2*(i+1))) = fun y => a*(2*(i:ℝ)+2)*(2*i+n)*y^(2*i) := by
  let m := fun y : ℝ => a*y^(2*(i+1))
  have h : Sm m := by unfold m Sm;fun_prop
  have dm : deriv m = fun y => a*(2*(i:ℝ)+2)*y^(2*i+1) := by
    unfold m;rw [show 2*(i+1)=2*i+1+1 by omega,Dpow]
    push_cast;funext;ring
  have eq (r : ℝ) (hr : r ≠ 0) : A n m r = a*(2*(i:ℝ)+2)*(2*i+n)*r^(2*i) := by
    have d := div_r h r
    simp only [dm,zero_pow (Nat.succ_ne_zero _),mul_zero,sub_zero] at d
    rw [pow_succ r] at d
    rw [Dpow] at d
    unfold A
    rw [dm,Dpow]
    apply mul_left_cancel₀ hr
    rw [mul_add,mul_left_comm r ((n:ℝ)-1),d]
    push_cast; ring
  have g : Continuous (fun y : ℝ => a*(2*(i:ℝ)+2)*(2*i+n)*y^(2*i)) := by fun_prop
  have b : EqOn (A n m) (fun y : ℝ => a*(2*(i:ℝ)+2)*(2*i+n)*y^(2*i)) {0}ᶜ := fun r hr => eq r hr
  exact funext fun r => b.closure (smA n h).continuous g (dense_compl_singleton (0:ℝ) r)

def Law (n : ℕ) (m : ℝ → ℝ) := deriv (deriv (L n m)) = L n (A n m)

theorem power_law (hn : 2 ≤ n) (i : ℕ) (a : ℝ) :
    Law n (fun y => a*y^(2*i)) := by
  unfold Law
  cases i with
  | zero =>
    have z : A n (fun y => a*y^(2*0:ℕ)) = fun y => 0*y^(2*0:ℕ) := by
      funext y; simp [A,mix]
    rw [z,power hn,power hn]
    simp
  | succ i =>
    rw [Apow,power hn,power hn,Dpow, show 2*(i+1)=2*i+1+1 by omega,Dpow]
    funext y
    push_cast
    have a1 := ratio hn i
    linear_combination a * (2*(i:ℝ)+2) * y^(2*i+1) * a1

theorem add_law (h : Sm m) (g : Sm l) (a : Law n m) (b : Law n l) :
    Law n (fun y => m y+l y) := by
  unfold Law
  rw [Ladd n h g, Aadd n h g,Ladd n (smA n h) (smA n g),
    ddAdd (smL n h) (smL n g),ddAdd (smD (smL n h)) (smD (smL n g)),a,b]
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers

