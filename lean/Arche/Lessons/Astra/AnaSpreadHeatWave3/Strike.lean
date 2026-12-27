import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Strike
open Set Real MeasureTheory

def velocity (a δ v : ℝ) : ℝ → ℝ := (Ioo (a-δ) (a+δ)).indicator (fun _ => v)
def d (a δ v : ℝ) (n : ℕ) := 2 * ∫ x in (0:ℝ)..1, velocity a δ v x * sin (n*π*x)
def s (a δ v c : ℝ) (n : ℕ) := d a δ v n / (n*π*c)

lemma share {a δ v : ℝ} {n : ℕ} (hδ : 0 < δ) (l : 0 ≤ a - δ) (r : a + δ ≤ 1)
    (hn : 0 < n) :
    d a δ v n = 4*v/(n*π)*sin (n*π*a)*sin (n*π*δ) := by
  have sub : Ioo (a-δ) (a+δ) ⊆ Ioc (0:ℝ) 1 :=
    fun _ h => ⟨l.trans_lt h.1,h.2.le.trans r⟩
  have e : (fun x => velocity a δ v x * sin (n*π*x)) =
      (Ioo (a-δ) (a+δ)).indicator (fun x => v * sin (n*π*x)) := by
    funext x
    exact (indicator_mul_left _ (fun _ => v) (fun y => sin (n*π*y))).symm
  have p : 0 < (n:ℝ)*π := by positivity
  have h (x : ℝ) : HasDerivAt (fun y => -cos (n*π*y)/(n*π)) (sin (n*π*x)) x := by
    convert (((hasDerivAt_id' x).const_mul ((n:ℝ)*π)).cos.neg.div_const (n*π)) using 1
    field_simp
  have c : Continuous (fun y => sin (n*π*y)) := by fun_prop
  rw [d,e,intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr sub, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show a-δ ≤ a+δ by linarith),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (c.intervalIntegrable _ _),
    mul_add,mul_sub ((n:ℝ)*π) a δ,cos_add,cos_sub]
  ring

theorem stroke {a δ v c : ℝ} {n : ℕ} (hδ : 0 < δ) (hv : 0 < v) (hc : 0 < c)
    (l : 0 ≤ a - δ) (r : a + δ ≤ 1) (hn : 0 < n) :
    d a δ v n = 4*v/(n*π)*sin (n*π*a)*sin (n*π*δ) ∧
    s a δ v c n = 4*v/(n^2*π^2*c)*sin (n*π*a)*sin (n*π*δ) ∧
    |s a δ v c n| ≤ 4*v*δ/(n*π*c) ∧ |s a δ v c n| ≤ 4*v/(n^2*π^2*c) ∧
    ((n:ℝ) < 1/(π*δ) → 4*v*δ/(n*π*c) < 4*v/(n^2*π^2*c)) := by
  have dn := share (v := v) hδ l r hn
  let k := 4*v/(n^2*π^2*c)
  have sn : s a δ v c n = k*sin (n*π*a)*sin (n*π*δ) := by
    rw [s,dn]; unfold k; ring
  have kp : 0 < k := by unfold k; positivity
  have bd : |s a δ v c n| ≤ k * |sin (n*π*δ)| := by
    rw [sn,abs_mul,abs_mul,abs_of_pos kp]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right kp.le (abs_sin_le_one _))
      (abs_nonneg _)
  have e : 4*v*δ/(n*π*c) = k * (n*π*δ) := by unfold k; field_simp
  refine ⟨dn,sn,?_,bd.trans (mul_le_of_le_one_right kp.le (abs_sin_le_one _)),?_⟩
  · rw [e]
    exact bd.trans (mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans_eq
      (abs_of_pos (by positivity))) kp.le)
  · intro h
    rw [e]
    exact mul_lt_of_lt_one_right kp (by rw [mul_assoc]; exact (lt_div_iff₀ (by positivity)).mp h)

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Strike
