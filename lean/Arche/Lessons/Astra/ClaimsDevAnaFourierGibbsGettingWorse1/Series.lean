import Arche.Lessons.FourierPointwise.Gibbs
import Mathlib.NumberTheory.ZetaValues
open Real Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Series
open FourierPointwise Gibbs
noncomputable section

def term (a : ℝ) (n : ℕ) := sin (a*n)/(a*n)
def Limits (a u v : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, term a (k+1)) atTop (𝓝 u) ∧
  Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (term a (k+1))^2) atTop (𝓝 v)

lemma first (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, term a (k+1)) atTop
      (𝓝 (w (a/(2*π))*π/a)) := by
  apply (((converge (a/(2*π))).mul_const π).div_const a).congr
  intro N
  unfold s Kernel.sines
  rw [div_mul_cancel₀ _ pi_ne_zero,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term
  push_cast
  rw [show 2*π*(k+1)*(a/(2*π)) = a*(k+1) by field_simp]
  field_simp

set_option maxHeartbeats 600000 in
lemma second {a x : ℝ} (k : ℤ) (hx : x ∈ Icc (0:ℝ) 1) (e : a = (k+x)*π) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (term a (j+1))^2) atTop
      (𝓝 (π^2*x*(1-x)/(2*a^2))) := by
  have b := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  change HasSum (fun n : ℕ => 1/(n:ℝ)^2*cos (2*π*n*x))
    ((-1:ℝ)^2*(2*π)^2/2/(Nat.factorial 2)*bernoulliFun 2 x) at b
  rw [bernoulliFun_two] at b
  have h : HasSum (fun n => (term a n)^2) (π^2*x*(1-x)/(2*a^2)) := by
    have hb := (hasSum_zeta_two.sub b).div_const (2*a^2)
    rw [show π^2*x*(1-x)/(2*a^2) = (π^2/6 - (-1:ℝ)^2*(2*π)^2/2/(Nat.factorial 2)*(x^2-x+6⁻¹))/(2*a^2) by norm_num [Nat.factorial]; ring]
    refine hb.congr_fun ?_
    · intro n
      dsimp [term]
      rw [div_pow,sin_sq_eq_half_sub,show 2*(a*n) = 2*π*n*x+((k*n:ℤ):ℝ)*(2*π) by
        rw [e]; push_cast; ring,cos_add_int_mul_two_pi]
      simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring
  have l := (hasSum_nat_add_iff' 1).mpr h
  simpa [term] using l.tendsto_sum_nat

lemma small (a : ℝ) (ha : 0 < a) (hb : a ≤ π) :
    Limits a ((π/a-1)/2) ((π/a-1)/2) := by
  have f := first a ha
  rw [w_in (by positivity) ((div_lt_one (by positivity)).mpr (by linarith [pi_pos]))] at f
  have g := second (a := a) (x := a/π) 0
    ⟨by positivity,(div_le_one pi_pos).mpr hb⟩ (by simp [pi_ne_zero])
  constructor
  · convert f using 2
    field_simp
  · convert g using 2
    field_simp
