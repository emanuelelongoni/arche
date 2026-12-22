import Mathlib

namespace Arche.Lessons.Inequalities.Convex
open Real Set Finset

private lemma support {p m u : ℝ} (hp : 1 ≤ p) (hm : 0 < m) (hu : 0 ≤ u) :
    m^p + p*m^(p-1)*(u-m) ≤ u^p := by
  let h := fun x : ℝ => x^p - m^p - p*m^(p-1)*(x-m)
  have P : 0 ≤ p := by linarith
  have c : Continuous h := by
    exact ((continuous_rpow_const P).sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have d (x : ℝ) : HasDerivAt h (p*(x^(p-1)-m^(p-1))) x := by
    rw [mul_sub]
    simpa using! (((hasDerivAt_rpow_const (x := x) (.inr hp)).sub_const (m^p)).sub
      (((hasDerivAt_id' x).sub_const m).const_mul (p*m^(p-1))))
  have left : AntitoneOn h (Icc 0 m) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) c.continuousOn
      (f' := fun x => p*(x^(p-1)-m^(p-1))) (fun x _ => (d x).hasDerivWithinAt)
    intro x hx
    have e : x ∈ Icc 0 m := interior_subset hx
    exact mul_nonpos_of_nonneg_of_nonpos P
      (sub_nonpos.mpr (rpow_le_rpow e.1 e.2 (sub_nonneg.mpr hp)))
  have right : MonotoneOn h (Ici m) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) c.continuousOn
      (f' := fun x => p*(x^(p-1)-m^(p-1))) (fun x _ => (d x).hasDerivWithinAt)
    intro x hx
    exact mul_nonneg P (sub_nonneg.mpr
      (rpow_le_rpow hm.le (mem_Ici.mp (interior_subset hx)) (sub_nonneg.mpr hp)))
  have e : h m ≤ h u := by
    rcases le_total u m with l|r
    · exact left ⟨hu,l⟩ ⟨hm.le,le_rfl⟩ l
    · exact right (mem_Ici.mpr le_rfl) r r
  unfold h at e
  linarith

/-- ana.ineq.power-convex.proof -/
theorem power {p x y t : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (t*x+(1-t)*y)^p ≤ t*x^p+(1-t)*y^p := by
  let m := t*x+(1-t)*y
  have ht1 := sub_nonneg.mpr ht'
  have hm : 0 ≤ m := by unfold m; positivity
  rcases hm.eq_or_lt with z|pos
  · change m^p ≤ _
    rw [← z, zero_rpow (by linarith : p ≠ 0)]
    positivity
  have e := add_le_add (mul_le_mul_of_nonneg_left (support hp pos hx) ht)
    (mul_le_mul_of_nonneg_left (support hp pos hy) ht1)
  unfold m at e
  linarith

/-- ana.ineq.jensen.proof-by-induction -/
theorem jensen {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {n : ℕ} (hn : 1 ≤ n) (x w : Fin n → ℝ) (hx : ∀ i, x i ∈ I)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i*x i) ∈ I ∧ f (∑ i, w i*x i) ≤ ∑ i, w i*f (x i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp at hs
    simp [hs, hx]
  | succ n hn ih =>
    rw [Fin.sum_univ_castSucc] at hs
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => w i*f (x i))]
    let l := Fin.last n
    have sum : ∑ i : Fin n, w i.castSucc = 1-w l := eq_sub_of_add_eq hs
    have W : w l ≤ 1 := sub_nonneg.mp (sum ▸
      (sum_nonneg (s := univ) (fun i : Fin n => fun _ => hw i.castSucc)))
    rcases W.eq_or_lt with h|h
    · rw [h, sub_self] at sum
      have z := (sum_eq_zero_iff_of_nonneg
        (fun i : Fin n => fun _ => hw i.castSucc)).mp sum
      have zz (i : Fin n) := z i (mem_univ i)
      simp [zz, show w (Fin.last n) = 1 from h, hx]
    have pos := sub_pos.mpr h
    let v := fun i : Fin n => w i.castSucc / (1-w l)
    have V : ∑ i, v i = 1 := by
      unfold v
      rw [← sum_div, sum, div_self pos.ne']
    obtain ⟨mem, bound⟩ := ih (fun i => x i.castSucc) v (fun i => hx _)
      (fun i => div_nonneg (hw _) pos.le) V
    have scale (g : Fin (n+1) → ℝ) :
        (1-w l)*(∑ i, v i*g i.castSucc) = ∑ i : Fin n, w i.castSucc*g i.castSucc := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold v
      rw [← mul_assoc, mul_div_cancel₀ _ pos.ne']
    have weights : 1-w l+w l = 1 := sub_add_cancel _ _
    rw [← scale x]
    refine ⟨hf.1 mem (hx l) pos.le (hw l) weights, ?_⟩
    refine (hf.2 mem (hx l) pos.le (hw l) weights).trans ?_
    simp only [smul_eq_mul]
    rw [← scale (fun i => f (x i))]
    exact add_le_add_left (mul_le_mul_of_nonneg_left bound pos.le) _

end Arche.Lessons.Inequalities.Convex
