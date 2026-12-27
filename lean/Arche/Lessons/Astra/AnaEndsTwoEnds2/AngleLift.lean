import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleBase

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
open Set Filter Real Topology MeasureTheory intervalIntegral

theorem endpoint {α β : ℝ} (hne : α ≠ 0 ∨ β ≠ 0) :
    ∃ A ∈ Ico 0 π, ∃ B ∈ Ioc 0 π, α * sin A + β * cos A = 0 ∧
      ∀ t, α * sin t + β * cos t = 0 ↔ ∃ k : ℤ, t = B + k*π := by
  let F t := α * sin t + β * cos t
  have root : ∃ A ∈ Ico 0 π, ∃ B ∈ Ioc 0 π, F A = 0 ∧ F B = 0 := by
    by_cases h : β = 0
    · exact ⟨0, ⟨le_rfl,pi_pos⟩, π, ⟨pi_pos,le_rfl⟩, by simp [F,h], by simp [F,h]⟩
    have hc : ContinuousOn F (Icc 0 π) := by unfold F; fun_prop
    have e : (0:ℝ) ∈ F '' Ioo 0 π := by
      rcases h.lt_or_gt with h|h
      · exact intermediate_value_Ioo pi_pos.le hc (by simp [F,h])
      · exact intermediate_value_Ioo' pi_pos.le hc (by simp [F,h])
    obtain ⟨t, ht, et⟩ := e
    exact ⟨t, ⟨ht.1.le,ht.2⟩, t, ⟨ht.1,ht.2.le⟩, et, et⟩
  obtain ⟨A,hA,B,hB,ra,rb⟩ := root
  refine ⟨A,hA,B,hB,ra,fun t => ?_⟩
  unfold F at rb
  have nz : α * cos B - β * sin B ≠ 0 := by
    intro e
    rcases hne with h|h
    · apply h
      linear_combination sin B * rb + cos B * e - α * sin_sq_add_cos_sq B
    · apply h
      linear_combination cos B * rb - sin B * e - β * sin_sq_add_cos_sq B
  have iden : α * sin t + β * cos t = (α * cos B - β * sin B) * sin (t-B) := by
    rw [sin_sub]
    linear_combination (sin t * sin B + cos t * cos B) * rb -
      (α * sin t + β * cos t) * sin_sq_add_cos_sq B
  rw [iden, mul_eq_zero, or_iff_right nz, sin_eq_zero_iff]
  exact exists_congr fun k => by constructor <;> intro e <;> linarith

private lemma constant {a b : ℝ} (f : ℝ → ℝ)
    (d : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a :=
  constant_of_has_deriv_right_zero (fun x hx => (d x hx).continuousWithinAt)
    (fun x hx => (d x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))

/-- The component along the angle, divided by the radius, is constant. -/
private lemma projection {u v t : ℝ → ℝ} {x U V : ℝ} {s : Set ℝ}
    (du : HasDerivWithinAt u U s x) (dv : HasDerivWithinAt v V s x)
    (h : 0 < u x ^ 2 + v x ^ 2)
    (dt : HasDerivWithinAt t ((U * v x - u x * V) / (u x ^ 2 + v x ^ 2)) s x) :
    HasDerivWithinAt (fun r => (u r * sin (t r) + v r * cos (t r)) /
      √(u r ^ 2 + v r ^ 2)) 0 s x := by
  have dr := ((du.pow 2).add (dv.pow 2)).sqrt h.ne'
  convert ((du.mul dt.sin).add (dv.mul dt.cos)).div dr (sqrt_pos_of_pos h).ne' using 1
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  rw [sq_sqrt h.le]
  ring

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
