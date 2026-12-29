import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Global
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.TwoByTwo

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Periods
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global TwoByTwo

variable {q : ℝ → ℝ} {T : ℝ}

def periodMap (h : Continuous q) (T : ℝ) : Matˣ :=
  unit (X q T) (wronskian (matrix h) T)

/-- Step 1, including negative numbers of periods. -/
theorem translate (h : Continuous q) (p : Periodic q T) (t : ℝ) (k : ℤ) :
    X q (t+k*T) = X q t * ((periodMap h T ^ k : Matˣ) : Mat) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,shift h p,ih,
      zpow_add,zpow_one,Units.val_mul,mul_assoc]
    rfl
  | pred k ih =>
    let U := periodMap h T
    apply (show IsUnit (X q T) from U.isUnit).mul_right_cancel
    rw [← shift h p,show t+((-(k:ℤ)-1:ℤ):ℝ)*T+T = t+((-(k:ℤ):ℤ):ℝ)*T by push_cast; ring,ih]
    rw [mul_assoc,show X q T = (U : Mat) from rfl,← Units.val_mul]
    change _ = X q t * ((U^(-(k:ℤ)-1) * U : Matˣ) : Mat)
    rw [← zpow_add_one,sub_add_cancel]

/-- In a complex eigen-coordinate the recurrence becomes multiplication
by u+i b. Its conjugate is the other root, and b > 0 separates them. -/
def diagonal (u b : ℝ) (f : ℤ → ℝ) (k : ℤ) : ℂ :=
  (f (k+1) : ℂ) - ((u:ℂ)-b*I) * f k

lemma diagonal_step (u b : ℝ) (circle : u^2+b^2=1)
    (f : ℤ → ℝ) (stepRec : ∀ k, f (k+1+1) = 2*u*f (k+1)-f k) (k : ℤ) :
    diagonal u b f (k+1) = ((u:ℂ)+b*I) * diagonal u b f k := by
  apply Complex.ext <;> simp [diagonal,stepRec]
  · linear_combination f k * circle
  · ring

lemma scalar_bound (u b : ℝ) (pos : 0 < b) (circle : u^2+b^2=1)
    (f : ℤ → ℝ) (stepRec : ∀ k, f (k+1+1) = 2*u*f (k+1)-f k) :
    ∃ C : ℝ, ∀ k, |f k| ≤ C := by
  have one : ‖(u:ℂ)+b*I‖ = 1 := by
    have e : ‖(u:ℂ)+b*I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [sq] using circle
    nlinarith [norm_nonneg ((u:ℂ)+b*I)]
  have step (k : ℤ) : ‖diagonal u b f (k+1)‖ = ‖diagonal u b f k‖ := by
    rw [diagonal_step u b circle f stepRec k,norm_mul,one,one_mul]
  have same (k : ℤ) : ‖diagonal u b f k‖ = ‖diagonal u b f 0‖ := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (step _).trans ih
    | pred k ih =>
      rw [← step, sub_add_cancel]
      exact ih
  refine ⟨‖diagonal u b f 0‖/b,fun k => ?_⟩
  apply (le_div_iff₀ pos).mpr
  rw [← same k,mul_comm,← show |b*f k|=b*|f k| by rw [abs_mul,abs_of_pos pos]]
  have im : (diagonal u b f k).im = b*f k := by simp [diagonal]
  rw [← im]
  exact Complex.abs_im_le_norm _

lemma powers (M : Matˣ) (d : det (M : Mat) = 1) (s : |trace (M : Mat)| < 2)
    (v : ℂ) : ∃ c : ℝ, ∀ k : ℤ, ‖((M ^ k : Matˣ) : Mat) v‖ ≤ c := by
  let u := trace (M : Mat)/2
  let b := √(1-u^2)
  have m : 0 < 1-u^2 := by
    obtain ⟨l,r⟩ := abs_lt.mp s
    unfold u
    nlinarith [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]
  have bp : 0 < b := Real.sqrt_pos.mpr m
  have cb : u^2+b^2=1 := by rw [show b^2 = _ from Real.sq_sqrt m.le];ring
  let z := fun k : ℤ => ((M ^ k : Matˣ) : Mat) v
  have one_more (k : ℤ) : z (k+1) = (M : Mat) (z k) := by
    unfold z
    rw [add_comm k 1,zpow_add,zpow_one,Units.val_mul,mat_apply]
  have e (k : ℤ) : z (k+1+1) = (2*u) • z (k+1) - z k := by
    rw [one_more (k+1),one_more k,characteristic,d,one_smul,show 2*u=trace (M:Mat) by unfold u;ring]
  obtain ⟨C,hC⟩ := scalar_bound u b bp cb (fun k => (z k).re) (fun k => by
    rw [e];simp)
  obtain ⟨D,hD⟩ := scalar_bound u b bp cb (fun k => (z k).im) (fun k => by
    rw [e];simp)
  exact ⟨C+D,fun k => (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hC k) (hD k))⟩

lemma reduce (p : 0 < T) (r : ℝ) : ∃ t ∈ Icc 0 T, ∃ k : ℤ, r = t + k*T := by
  refine ⟨r-⌊r/T⌋*T,⟨sub_nonneg.mpr ((le_div_iff₀ p).mp (Int.floor_le _)),?_⟩,
    ⌊r/T⌋,by ring⟩
  linarith [(div_lt_iff₀ p).mp (Int.lt_floor_add_one (r/T))]

/-- Step 2. Bounded motion on one period and bounded powers at the
endpoints give bounds on the entire real line. -/
theorem stable (h : Continuous q) (p : Periodic q T) (pos : 0 < T) (s : |trace (X q T)| < 2)
    {x : ℝ → ℝ} (a : Solution q x) : Bounded x ∧ Bounded (deriv x) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) (matrix h).cont.continuousOn
  obtain ⟨D,hD⟩ := powers (periodMap h T) (wronskian (matrix h) T) s (state x 0)
  have nC : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,pos.le⟩)
  have bound (r : ℝ) : ‖state x r‖ ≤ C*D := by
    obtain ⟨t,m,k,rfl⟩ := reduce pos r
    rw [representation h a,translate h p,mat_apply]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    exact mul_le_mul (hC t m) (hD k) (norm_nonneg _) nC
  exact ⟨⟨C*D,fun t => by simpa using (Complex.abs_re_le_norm _).trans (bound t)⟩,
    ⟨C*D,fun t => by simpa using (Complex.abs_im_le_norm _).trans (bound t)⟩⟩

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Periods
