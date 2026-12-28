import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf3.Optimum
open Real Set Filter
open scoped Topology

def cost (C ρ p h : ℝ) := C * h ^ p + ρ / h

def step (C ρ p : ℝ) := (ρ / (p * C)) ^ (1 / (p + 1))

private lemma slope (C ρ p x : ℝ) (hx : 0 < x) :
    HasDerivAt (cost C ρ p) ((p*C*x^(p+1) - ρ) / x^2) x := by
  have h := hasDerivAt_id' x
  apply ((((h.rpow_const (p:=p) (.inl hx.ne')).const_mul C).add
    ((hasDerivAt_const x ρ).div h hx.ne'))).congr_deriv
  rw [rpow_sub_one hx.ne', rpow_add_one hx.ne']
  field_simp
  ring

private lemma unique (C ρ p : ℝ) (hC : 0 < C) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < step C ρ p ∧
    ∀ h : ℝ, 0 < h → h ≠ step C ρ p → cost C ρ p (step C ρ p) < cost C ρ p h := by
  let a := step C ρ p
  have ha : 0 < a := by unfold a step; positivity
  have balance : p*C*a^(p+1) = ρ := by
    unfold a step
    rw [← rpow_mul (by positivity),one_div,inv_mul_cancel₀ (by positivity),rpow_one]
    field_simp
  refine ⟨ha,?_⟩
  intro h hh ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have down : StrictAntiOn (cost C ρ p) (Ioc 0 a) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      · exact fun x hx => (slope C ρ p x hx.1).continuousAt.continuousWithinAt
      rw [interior_Ioc]
      intro x hx
      rw [(slope C ρ p x hx.1).deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx.1)
      apply sub_neg.mpr
      exact (mul_lt_mul_of_pos_left (rpow_lt_rpow hx.1.le hx.2 (by positivity))
        (mul_pos hp hC)).trans_eq balance
    exact down ⟨hh,lt.le⟩ ⟨ha,le_rfl⟩ lt
  · have up : StrictMonoOn (cost C ρ p) (Ici a) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · exact fun x hx => (slope C ρ p x (ha.trans_le hx)).continuousAt.continuousWithinAt
      rw [interior_Ici]
      intro x hx
      have xp : 0 < x := ha.trans hx
      rw [(slope C ρ p x xp).deriv]
      apply div_pos _ (sq_pos_of_pos xp)
      apply sub_pos.mpr
      exact balance.symm.trans_lt (mul_lt_mul_of_pos_left
        (rpow_lt_rpow ha.le hx (by positivity)) (mul_pos hp hC))
    exact up (mem_Ici.mpr le_rfl) (mem_Ici.mpr gt.le) gt

theorem certificate (C : ℝ) (hC : 0 < C) :
    (∀ ρ p : ℝ, 0 < ρ → 0 < p → 0 < step C ρ p ∧
      ∀ h : ℝ, 0 < h → h ≠ step C ρ p → cost C ρ p (step C ρ p) < cost C ρ p h) ∧
    ∀ p q : ℝ, 0 < q → q < p →
      Tendsto (fun ρ => step C ρ p / step C ρ q) (𝓝[>] 0) atTop := by
  refine ⟨fun ρ p hρ hp => unique C ρ p hC hρ hp,?_⟩
  intro p q hq lt
  have hp := hq.trans lt
  have neg : 1/(p+1)-1/(q+1) < 0 :=
    sub_neg.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have pos : 0 < (q*C)^(1/(q+1)) / (p*C)^(1/(p+1)) := by positivity
  apply ((tendsto_rpow_neg_nhdsGT_zero neg).const_mul_atTop pos).congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have r : 0 < ρ := hρ
  unfold step
  rw [Real.div_rpow r.le (mul_pos hp hC).le,Real.div_rpow r.le (mul_pos hq hC).le,
    Real.rpow_sub r]
  simp only [div_eq_mul_inv, mul_inv_rev,inv_inv]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf3.Optimum
