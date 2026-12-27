import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Logarithm
noncomputable section

def p (x : ℝ) := 1/7+x
def u (x : ℝ) := log (1+7*x)
def v (x : ℝ) := log 8 - u x
def G (x s : ℝ) := u (min x s) * v (max x s) / log 8

lemma du (x : ℝ) (hx : 0 ≤ x) : HasDerivAt u (p x)⁻¹ x := by
  have h := ((hasDerivAt_id' x).const_mul 7).const_add 1
  convert! h.log (by linarith : 1 + 7*x ≠ 0) using 1
  unfold p
  have h1 : 1 + 7*x ≠ 0 := by linarith
  have h2 : 1/7+x ≠ 0 := by linarith
  field_simp

lemma dv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt v (-(p x)⁻¹) x :=
  (du x hx).const_sub _

lemma value : G (1/7) (3/7) = log 2 / 3 := by
  have h8 : log 8 = 3 * log 2 := by
    convert! log_pow (2:ℝ) 3 using 1; norm_num
  have h4 : log 4 = 2 * log 2 := by
    convert! log_pow (2:ℝ) 2 using 1; norm_num
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  norm_num [G,u,v,min_def,max_def,h8,h4]
  field_simp
  ring

theorem certificate :
    (∀ x ∈ Icc (0:ℝ) 1, p x * deriv u x = 1 ∧ p x * deriv v x = -1) ∧
    G (1/7) (3/7) = log 2 / 3 ∧ G (3/7) (1/7) = log 2 / 3 ∧
    ∀ s ∈ Ioo (0:ℝ) 1, G 0 s = 0 ∧ G 1 s = 0 ∧
      ∃ L R : ℝ, L - R = 1 ∧
      (∀ x ∈ Ioo 0 s, DifferentiableAt ℝ (fun y => G y s) x ∧ p x * deriv (fun y => G y s) x = L) ∧
      (∀ x ∈ Ioo s 1, DifferentiableAt ℝ (fun y => G y s) x ∧ p x * deriv (fun y => G y s) x = R) := by
  refine ⟨?_,value,by rw [G,min_comm,max_comm]; exact value,?_⟩
  · intro x hx
    have hp : p x ≠ 0 := by unfold p; linarith [hx.1]
    rw [(du x hx.1).deriv,(dv x hx.1).deriv,mul_neg,mul_inv_cancel₀ hp]
    exact ⟨rfl,rfl⟩
  intro s hs
  refine ⟨?_,?_,v s / log 8, -u s / log 8,?_,?_,?_⟩
  · simp [G,min_eq_left hs.1.le,u]
  · norm_num [G,max_eq_left hs.2.le,v,u]
  · unfold v
    rw [← sub_div, sub_neg_eq_add, sub_add_cancel]
    exact div_self (log_pos (by norm_num : (1:ℝ) < 8)).ne'
  · intro x hx
    have hp : p x ≠ 0 := by unfold p; linarith [hx.1]
    have h := ((du x hx.1.le).mul_const (v s)).div_const (log 8)
    have he : (fun y => G y s) =ᶠ[𝓝 x] fun y => u y * v s / log 8 := by
      filter_upwards [gt_mem_nhds hx.2] with y hy
      simp [G,min_eq_left (le_of_lt hy),max_eq_right (le_of_lt hy)]
    refine ⟨(h.congr_of_eventuallyEq he).differentiableAt,?_⟩
    rw [(h.congr_of_eventuallyEq he).deriv]
    field_simp
  · intro x hx
    have h0 := hs.1.trans hx.1
    have hp : p x ≠ 0 := by unfold p; linarith
    have h := ((dv x h0.le).const_mul (u s)).div_const (log 8)
    have he : (fun y => G y s) =ᶠ[𝓝 x] fun y => u s * v y / log 8 := by
      filter_upwards [lt_mem_nhds hx.1] with y hy
      simp [G,min_eq_right (le_of_lt hy),max_eq_left (le_of_lt hy)]
    refine ⟨(h.congr_of_eventuallyEq he).differentiableAt,?_⟩
    rw [(h.congr_of_eventuallyEq he).deriv]
    field_simp

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Logarithm
