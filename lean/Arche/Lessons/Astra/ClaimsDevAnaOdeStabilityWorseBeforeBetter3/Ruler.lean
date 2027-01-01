import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Nonpositive
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Ruler
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def q (c g : ℝ) := c / (2 * (1 + g))
def r (c g : ℝ) := (1 + 2*c*q c g) / (2*g)
def V (c g x y : ℝ) := x^2/2 + 2*q c g*x*y + r c g*y^2

lemma positive (c g : ℝ) (hg : 0 < g) (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < V c g x y := by
  have one : 0 < 1 + g := by linarith
  have eq : V c g x y = (x + 2*q c g*y)^2/2 +
      ((1+g)^2 + c^2) / (2*g*(1+g)^2) * y^2 := by
    unfold V r q
    field_simp
    ring
  rw [eq]
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    rw [hy, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    positivity
  · positivity

lemma bound (c g x y : ℝ) :
    V c g x y ≤ (1 + (q c g)^2 + |r c g|) * (x^2 + y^2) := by
  unfold V
  nlinarith [sq_nonneg (q c g*x - y), sq_nonneg (q c g*y),
    mul_nonneg (abs_nonneg (r c g)) (sq_nonneg x),
    mul_le_mul_of_nonneg_right (le_abs_self (r c g)) (sq_nonneg y)]

lemma tailIntegral (F E : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hf : ∀ t, 0 ≤ F t) (he : ∀ t, 0 ≤ E t) (hb : ∀ t, F t ≤ C * E t)
    (hd : ∀ t, HasDerivAt F (-E t) t) (a : ℝ) :
    IntegrableOn E (Ioi a) ∧ (∫ t in Ioi a, E t) = F a := by
  have anti := antitone_of_hasDerivAt_nonpos hd (fun t => neg_nonpos.mpr (he t))
  have below : BddBelow (range F) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hf t⟩
  let L := ⨅ t, F t
  have eq : L = 0 := by
    refine le_antisymm ?_ (le_ciInf hf)
    by_contra! h
    have d (t : ℝ) : HasDerivAt (fun s => C * F s + s * L) (C * (-E t) + L) t := by
      simpa using ((hd t).const_mul C).fun_add ((hasDerivAt_id' t).mul_const L)
    have dec := antitone_of_hasDerivAt_nonpos d (by
      intro t
      change C * (-E t) + L ≤ 0
      have le : L ≤ F t := ciInf_le below t
      linarith [hb t])
    let T := (C * F 0 + 1) / L
    have ht : 0 ≤ T := div_nonneg (by linarith [mul_nonneg hc (hf 0)]) h.le
    have k : C * F T + T * L ≤ C * F 0 + 0 * L := dec ht
    rw [show T * L = C * F 0 + 1 from div_mul_cancel₀ _ h.ne'] at k
    linarith [mul_nonneg hc (hf T)]
  have lim : Tendsto F atTop (𝓝 0) := eq ▸ tendsto_atTop_ciInf anti below
  have dn (t : ℝ) : HasDerivAt (-F) (E t) t := by simpa using (hd t).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => dn t) (fun t _ => he t) lim.neg,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (a := a) (fun t _ => dn t) (fun t _ => he t) lim.neg⟩

open Nonpositive

theorem certificate (c g : ℝ) :
    (0 < g →
      (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < V c g x y) ∧
      ∀ x y, Sol c g x y → ∀ t,
        HasDerivAt (fun s => V c g (x s) (y s)) (-(x t^2 + y t^2)) t ∧
        IntegrableOn (fun s => x s^2 + y s^2) (Ioi t) ∧
        (∫ s in Ioi t, x s^2 + y s^2) = V c g (x t) (y t)) ∧ Cases c g := by
  refine ⟨fun hg => ⟨positive c g hg, ?_⟩, cases_proof c g⟩
  intro x y sol t
  have d (s : ℝ) : HasDerivAt (fun u => V c g (x u) (y u)) (-(x s^2 + y s^2)) s := by
    obtain ⟨dx, dy⟩ := sol s
    have one : 0 < 1 + g := by linarith
    convert (((dx.pow 2).div_const 2).add ((dx.const_mul (2*q c g)).mul dy)).add
      ((dy.pow 2).const_mul (r c g)) using 1
    · rfl
    · unfold r q
      field_simp
      ring
  refine ⟨d t, tailIntegral (fun s => V c g (x s) (y s)) (fun s => x s^2 + y s^2)
    (1 + (q c g)^2 + |r c g|) (by positivity) ?_ (fun _ => by positivity)
    (fun s => bound c g (x s) (y s)) d t⟩
  intro s
  by_cases h : x s ≠ 0 ∨ y s ≠ 0
  · exact (positive c g hg _ _ h).le
  push Not at h
  simp [V, h.1, h.2]

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Ruler
