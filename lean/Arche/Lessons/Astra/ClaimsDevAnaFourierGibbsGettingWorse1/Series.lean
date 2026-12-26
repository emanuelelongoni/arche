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
  rw [show (2:ℕ)*1=2 by rfl] at b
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

lemma multiple {a u v : ℝ} (h : Limits a u v) (e : ∃ k : ℤ, a = k*π) : u = v := by
  obtain ⟨k,rfl⟩ := e
  have z (n : ℕ) : term (k*π) n = 0 := by
    unfold term
    rw [show (k:ℝ)*π*n = ((k*n : ℤ):ℝ)*π by push_cast; ring,sin_int_mul_pi,zero_div]
  apply tendsto_nhds_unique h.1
  simpa only [z,zero_pow (by decide : 2 ≠ 0)] using h.2

lemma large (a : ℝ) (ha : π < a) :
    ∃ u v : ℝ, Limits a u v ∧ (u = v ↔ ∃ k : ℤ, a = k*π) := by
  have pa := pi_pos.trans ha
  let y := a/(2*π)
  let x := Int.fract y
  let k := ⌊y⌋
  have h0 : 0 ≤ x := Int.fract_nonneg _
  have h1 : x < 1 := Int.fract_lt_one _
  have e : a = (2*k+2*x)*π := by
    have hy : (k:ℝ)+x = a/(2*π) := Int.floor_add_fract y
    rw [eq_div_iff (by positivity)] at hy
    linarith
  have f := first a pa
  change Tendsto _ _ (𝓝 (w y * π / a)) at f
  by_cases h : x ≤ 1/2
  · have g := second (a := a) (x := 2*x) (2*k)
      ⟨by positivity,by linarith⟩ (by push_cast; exact e)
    refine ⟨_,_,⟨f,g⟩,?_,multiple ⟨f,g⟩⟩
    intro eq
    by_cases hx : x = 0
    · exact ⟨2*k,by push_cast; simpa [hx] using e⟩
    by_cases hb : x = 1/2
    · exact ⟨2*k+1,by push_cast; rw [hb] at e; norm_num at e; exact e⟩
    rw [show w y = 1/2-x from ite_eq_right hx] at eq
    field_simp at eq
    have pos := mul_pos (show 0 < 1-2*x by linarith [lt_of_le_of_ne h hb]) (show 0 < a-2*π*x by
      nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le])
    exfalso
    nlinarith only [pos,eq]
  · have g := second (a := a) (x := 2*x-1) (2*k+1)
      ⟨by linarith,by linarith⟩ (by push_cast; linarith)
    refine ⟨_,_,⟨f,g⟩,?_,multiple ⟨f,g⟩⟩
    intro eq
    rw [show w y = 1/2-x from ite_eq_right (show x ≠ 0 by linarith)] at eq
    have neg : (1/2-x)*π/a < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) pi_pos) pa
    have p1 : 0 < 2*x-1 := by linarith
    have p2 : 0 < 1-(2*x-1) := by linarith
    exact False.elim ((ne_of_lt (neg.trans (by positivity))) eq)

theorem certificate :
    (∀ a : ℝ, 0 < a → a ≤ π → Limits a ((π/a-1)/2) ((π/a-1)/2)) ∧
    (∀ a : ℝ, π < a → ∃ u v : ℝ, Limits a u v ∧ (u = v ↔ ∃ k : ℤ, a = k*π)) :=
  ⟨small,large⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Series
