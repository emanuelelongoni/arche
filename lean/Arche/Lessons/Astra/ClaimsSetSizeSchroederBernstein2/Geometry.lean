import Mathlib

namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Geometry

open Set Metric Bornology

noncomputable section

def Shrinks (e : ℂ ≃ ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x y, dist (e x) (e y) = r * dist x y

private theorem fit {X Y : Set ℂ} (hX : IsBounded X)
    {c : ℂ} {s : ℝ} (hs : 0 < s) (hY : ball c s ⊆ Y) :
    ∃ e : ℂ ≃ ℂ, Shrinks e ∧ e '' X ⊆ Y ∧ (Y \ e '' X).Nonempty := by
  obtain ⟨R,hR⟩ := hX.exists_norm_le
  let r := min (1/2) (s/2 / (|R| + 1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let e : ℂ ≃ ℂ :=
    { toFun := fun z => c + r*z
      invFun := fun z => (z-c)/r
      left_inv := fun z => by field_simp; ring
      right_inv := fun z => by field_simp; ring }
  have small : e '' X ⊆ ball c (s/2) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball,dist_eq_norm]
    change ‖c + r*z - c‖ < _
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ < r * (|R| + 1) := mul_lt_mul_of_pos_left
        ((hR z hz).trans_lt (by linarith [le_abs_self R])) hr
      _ ≤ s/2 := (le_div_iff₀ (by positivity : 0 < |R|+1)).mp (min_le_right _ _)
  refine ⟨e, ⟨r, hr, hr', ?_⟩, small.trans ((ball_subset_ball (by linarith)).trans hY), ?_⟩
  · intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖c + r*x - (c + r*y)‖ = _
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  · have he : dist (c + (↑(s/2 : ℝ) : ℂ)) c = s/2 := by
      rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact ⟨_, hY (mem_ball.mpr (he.trans_lt (by linarith))),
      fun h => (mem_ball.mp (small h)).ne he⟩

def Pieces (X Y : Set ℂ) : Prop :=
  ∃ (A A' B B' : Set ℂ) (f g : ℂ ≃ ℂ),
    A.Nonempty ∧ A'.Nonempty ∧ B.Nonempty ∧ B'.Nonempty ∧
    X = A ∪ A' ∧ Y = B ∪ B' ∧ Disjoint A A' ∧ Disjoint B B' ∧
    Shrinks f ∧ (∃ r : ℝ, 1 < r ∧ ∀ x y, dist (g x) (g y) = r * dist x y) ∧
    f '' A = B ∧ g '' A' = B'

theorem general (X Y : Set ℂ) (bx : IsBounded X) (by' : IsBounded Y)
    {c d : ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : ball c s ⊆ X) (hy : ball d t ⊆ Y) : Pieces X Y := by
  obtain ⟨f,hf,fX,nY⟩ := fit bx ht hy
  obtain ⟨g,⟨r,hr,hr',hg⟩,gY,nX⟩ := fit by' hs hx
  let T : Set ℂ →o Set ℂ :=
    { toFun := fun A => X \ g '' (Y \ f '' A)
      monotone' := fun _ _ h => sdiff_subset_sdiff Subset.rfl
        (image_mono (sdiff_subset_sdiff Subset.rfl (image_mono h))) }
  let A := T.gfp
  let B := f '' A
  have fix : A = X \ g '' (Y \ B) := T.map_gfp.symm
  have ax : A ⊆ X := fix ▸ sdiff_subset
  have bys : B ⊆ Y := (image_mono ax).trans fX
  have ga : g '' (Y \ B) ⊆ X := (image_mono sdiff_subset).trans gY
  have ca : X \ A = g '' (Y \ B) := by
    conv => lhs; rw [fix]
    exact sdiff_sdiff_cancel_left ga
  have a : A.Nonempty := by
    rw [fix]
    exact nX.mono (sdiff_subset_sdiff Subset.rfl (image_mono sdiff_subset))
  have b : (Y \ B).Nonempty := nY.mono (sdiff_subset_sdiff Subset.rfl (image_mono ax))
  refine ⟨A, X \ A, B, Y \ B, f, g.symm, a, ca.symm ▸ b.image g, a.image f, b,
    (union_sdiff_cancel ax).symm, (union_sdiff_cancel bys).symm,
    disjoint_sdiff_right, disjoint_sdiff_right, hf, ⟨r⁻¹, one_lt_inv₀ hr |>.mpr hr', ?_⟩,
    rfl, ?_⟩
  · intro x y
    rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, hg]
    simp [hr.ne']
  · rw [ca]
    simp

/-- The full square centred at d, with the vector u pointing to a side midpoint. -/
def square (d u : ℂ) : Set ℂ :=
  {z | |((z - d) / u).re| ≤ 1 ∧ |((z - d) / u).im| ≤ 1}

theorem certificate (c d u : ℂ) (s : ℝ) (hs : 0 < s) (hu : u ≠ 0) :
    Pieces (closedBall c s) (square d u) := by
  have hp := norm_pos_iff.mpr hu
  refine general (d := d) _ _ isBounded_closedBall ?_ hs hp (ball_subset_closedBall (x := c)) ?_
  · refine (isBounded_closedBall (x := d) (r := 2 * ‖u‖)).subset ?_
    intro z hz
    have h := (Complex.norm_le_abs_re_add_abs_im ((z-d)/u)).trans (add_le_add hz.1 hz.2)
    rw [norm_div, div_le_iff₀ hp, one_add_one_eq_two] at h
    rwa [mem_closedBall, dist_eq_norm]
  · intro z hz
    have h : ‖(z-d)/u‖ ≤ 1 := by
      rw [norm_div, div_le_iff₀ hp, one_mul]
      simpa [dist_eq_norm] using (mem_ball.mp hz).le
    exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

end

end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Geometry
