import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Angle
open Set Real Topology

lemma once {a b c : ℝ} {f d : ℝ → ℝ}
    (df : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (up : ∀ x ∈ Icc a b, f x = c → 0 < d x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (fx : f x = c) (fy : f y = c) (lt : x < y) : False := by
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have lo : IsMinOn f (Icc x y) y := by
    have cn : ContinuousOn (-f) (Icc x y) := fun t ht =>
      ((df t (sub ht)).neg.continuousWithinAt.mono sub)
    have dr (t : ℝ) (ht : t ∈ Ico x y) : HasDerivWithinAt (-f) (-d t) (Ici t) t := by
      apply ((df t (sub (Ico_subset_Icc_self ht))).neg).mono_of_mem_nhdsWithin
      exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc (hx.1.trans ht.1) hy.2)
    have h := image_le_of_deriv_right_lt_deriv_boundary (f' := fun t => -d t) cn dr
      (B := fun _ => -c) (B' := fun _ => 0) (by simp [fx]) (fun _ => hasDerivAt_const _ _)
      (fun t ht e => neg_neg_of_pos (up t (sub (Ico_subset_Icc_self ht)) (by simpa using e)))
    intro t ht
    simpa [fy] using h ht
  have tc : x-y ∈ posTangentConeAt (Icc x y) y :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc lt.le])
  have no : 0 ≤ (x-y) * d y := by
    simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,smul_eq_mul]
      using! lo.isLocalMinOn.hasFDerivWithinAt_nonneg ((df y hy).mono sub) tc
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (up y hy fy)).not_ge no

theorem certificate {a b L : ℝ} (ab : a < b)
    (p q w u v r dr t dt : ℝ → ℝ)
    (pp : ∀ x ∈ Icc a b, 0 < p x) (rp : ∀ x ∈ Icc a b, 0 < r x)
    (du : ∀ x ∈ Icc a b, HasDerivWithinAt u (v x) (Icc a b) x)
    (eqn : ∀ x ∈ Icc a b, HasDerivWithinAt (fun s => p s * v s)
      ((q x - L * w x) * u x) (Icc a b) x)
    (rad : ∀ x ∈ Icc a b, HasDerivWithinAt r (dr x) (Icc a b) x)
    (ang : ∀ x ∈ Icc a b, HasDerivWithinAt t (dt x) (Icc a b) x)
    (X : ∀ x ∈ Icc a b, p x * v x = r x * cos (t x))
    (Y : ∀ x ∈ Icc a b, u x = r x * sin (t x)) :
    (∀ x ∈ Icc a b, dt x = cos (t x)^2 / p x + (L * w x - q x) * sin (t x)^2) ∧
    ∀ k : ℤ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, t x = k * π → t y = k * π → x = y := by
  have speed (x : ℝ) (hx : x ∈ Icc a b) :
      dt x = cos (t x)^2 / p x + (L * w x - q x) * sin (t x)^2 := by
    have un := uniqueDiffOn_Icc ab x hx
    have A := (eqn x hx).derivWithin un
    have B := (du x hx).derivWithin un
    rw [(((rad x hx).mul (ang x hx).cos).congr_of_mem X hx).derivWithin un,Y x hx] at A
    rw [(((rad x hx).mul (ang x hx).sin).congr_of_mem Y hx).derivWithin un] at B
    have E := X x hx
    rw [← B] at E
    apply mul_left_cancel₀ (rp x hx).ne'
    have hp := (pp x hx).ne'
    field_simp
    linear_combination cos (t x) * E - p x * sin (t x) * A -
      r x * p x * dt x * Real.sin_sq_add_cos_sq (t x)
  refine ⟨speed,?_⟩
  intro k x hx y hy fx fy
  have up (z : ℝ) (hz : z ∈ Icc a b) (e : t z = k * π) : 0 < dt z := by
    rw [speed z hz,e,cos_sq',sin_int_mul_pi]
    simpa using (pp z hz)
  exact le_antisymm (le_of_not_gt (once ang up hy hx fy fx)) (le_of_not_gt (once ang up hx hy fx fy))
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Angle
