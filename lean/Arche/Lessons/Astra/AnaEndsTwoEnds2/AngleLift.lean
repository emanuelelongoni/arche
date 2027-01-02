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
      rcases lt_or_gt_of_ne h with h|h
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

theorem lift {a b A : ℝ} {u v U V : ℝ → ℝ} (ab : a < b)
    (init : u a = sin A ∧ v a = cos A)
    (nz : ∀ x ∈ Icc a b, u x ≠ 0 ∨ v x ≠ 0)
    (der : ∀ x ∈ Icc a b, HasDerivWithinAt u (U x) (Icc a b) x ∧
      HasDerivWithinAt v (V x) (Icc a b) x)
    (cU : ContinuousOn U (Icc a b)) (cV : ContinuousOn V (Icc a b)) :
    ∃ t : ℝ → ℝ, t a = A ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt t ((U x * v x - u x * V x) / (u x^2 + v x^2))
        (Icc a b) x) ∧
      ∀ x ∈ Icc a b, ∃ R : ℝ, 0 < R ∧ u x = R * sin (t x) ∧ v x = R * cos (t x) := by
  let d x := (U x * v x - u x * V x) / (u x^2 + v x^2)
  have pos (x) (hx : x ∈ Icc a b) : 0 < u x^2 + v x^2 := by
    rcases nz x hx with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have cu : ContinuousOn u (Icc a b) := fun x hx => (der x hx).1.continuousWithinAt
  have cv : ContinuousOn v (Icc a b) := fun x hx => (der x hx).2.continuousWithinAt
  have cd : ContinuousOn d (Icc a b) := ((cU.mul cv).sub (cu.mul cV)).div
    ((cu.pow 2).add (cv.pow 2)) (fun x hx => (pos x hx).ne')
  let D := IccExtend ab.le ((Icc a b).domRestrict d)
  have cD : Continuous D := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp cd)
  let t x := A + ∫ r in a..x, D r
  have ta : t a = A := by simp [t]
  have dt (x) (hx : x ∈ Icc a b) : HasDerivWithinAt t (d x) (Icc a b) x := by
    have de : D x = d x := by unfold D; rw [IccExtend_of_mem _ _ hx]; rfl
    rw [← de]
    exact ((integral_hasDerivAt_right (cD.intervalIntegrable _ _)
      cD.aestronglyMeasurable.stronglyMeasurableAtFilter cD.continuousAt).const_add A).hasDerivWithinAt
  refine ⟨t,ta,dt, fun x hx => ?_⟩
  have e := constant _ (fun r hr =>
    projection (der r hr).1 (der r hr).2 (pos r hr) (dt r hr)) x hx
  let R := √(u x^2 + v x^2)
  have rp : 0 < R := sqrt_pos_of_pos (pos x hx)
  have dot : u x * sin (t x) + v x * cos (t x) = R := by
    apply (div_eq_one_iff_eq rp.ne').mp
    simpa [R, ta, init.1, init.2, ← sq, sin_sq_add_cos_sq] using e
  have rsq : R ^ 2 = u x ^ 2 + v x ^ 2 := sq_sqrt (pos x hx).le
  have e0 : (u x - R * sin (t x))^2 + (v x - R * cos (t x))^2 = 0 := by
    linear_combination R^2 * sin_sq_add_cos_sq (t x) - 2*R*dot - rsq
  exact ⟨R, rp, sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v x - R * cos (t x))] :
    (u x - R * sin (t x))^2 = 0)), sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (u x - R * sin (t x))] : (v x - R * cos (t x))^2 = 0))⟩

theorem liftFamily {a b A : ℝ} {p q w : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (ab : a < b) (cp : ContinuousOn p (Icc a b)) (cq : ContinuousOn q (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (pp : ∀ x ∈ Icc a b, 0 < p x)
    (pw : ∀ x ∈ Icc a b, 0 < w x) (ha : A ∈ Ico 0 π)
    (init : ∀ l, u l a = sin A ∧ v l a = cos A)
    (nz : ∀ l x, x ∈ Icc a b → u l x ≠ 0 ∨ v l x ≠ 0)
    (der : ∀ l x, x ∈ Icc a b → HasDerivWithinAt (u l) (v l x / p x) (Icc a b) x ∧
      HasDerivWithinAt (v l) ((q x - l*w x)*u l x) (Icc a b) x) :
    ∃ θ, Family a b A p q w θ ∧ ∀ l x, x ∈ Icc a b → ∃ R : ℝ,
      0 < R ∧ u l x = R*sin (θ l x) ∧ v l x = R*cos (θ l x) := by
  have cu l : ContinuousOn (u l) (Icc a b) := fun x hx => (der l x hx).1.continuousWithinAt
  have cv l : ContinuousOn (v l) (Icc a b) := fun x hx => (der l x hx).2.continuousWithinAt
  have lifts l := lift ab (init l) (nz l) (der l)
    ((cv l).div cp fun x hx => (pp x hx).ne')
    ((cq.sub (continuousOn_const.mul cw)).mul (cu l))
  choose θ start dt polar using lifts
  refine ⟨θ, ⟨ab,cp,cq,cw,pp,pw,ha,start,?_⟩, polar⟩
  intro l x hx
  obtain ⟨R,hr,hu,hv⟩ := polar l x hx
  convert dt l x hx using 1
  rw [hu,hv, mul_pow, mul_pow, ← mul_add (R^2), sin_sq_add_cos_sq, mul_one]
  have hp := pp x hx
  field_simp
  ring

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
