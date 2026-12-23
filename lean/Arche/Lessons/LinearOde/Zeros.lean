import Mathlib

namespace Arche.Lessons.LinearOde.Zeros
open Real Set

-- Strict Sturm comparison, specialized to a translated sine.
private lemma interval (z v : ℝ → ℝ) (hz : ∀ t, HasDerivAt z (v t) t)
    (hv : ∀ t, HasDerivAt v (-(1 + exp (-t)) * z t) t) (a : ℝ) :
    ∃ t ∈ Ioo a (a + π), z t = 0 := by
  let b := a + π
  have ab : a < b := lt_add_of_pos_right _ pi_pos
  let y := fun t => sin (t-a)
  let d := fun t => cos (t-a)
  have dy (t : ℝ) : HasDerivAt y (d t) t := by
    simpa [y,d] using ((hasDerivAt_id' t).sub_const a).sin
  have dd (t : ℝ) : HasDerivAt d (-y t) t := by
    simpa [y,d] using ((hasDerivAt_id' t).sub_const a).cos
  have py (t) (ht : t ∈ Ioo a b) : 0 < y t :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1) (by unfold b at ht; linarith [ht.2])
  by_contra! no
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr ab
  let Z := fun t => z m * z t
  let V := fun t => z m * v t
  have dz (t) : HasDerivAt Z (V t) t := (hz t).const_mul _
  have dv (t) : HasDerivAt V (z m * (-(1 + exp (-t)) * z t)) t := (hv t).const_mul _
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  have nz (t) (ht : t ∈ Ioo a b) : Z t ≠ 0 := mul_ne_zero (no m hm) (no t ht)
  have pos (t) (ht : t ∈ Ioo a b) : 0 < Z t := by
    by_contra! h
    obtain ⟨s,hs,e⟩ := isPreconnected_Ioo.intermediate_value ht hm cz.continuousOn
      (show (0:ℝ) ∈ Icc (Z t) (Z m) from ⟨h,mul_self_nonneg _⟩)
    exact nz s hs e
  have ends : Icc a b ⊆ {t | 0 ≤ Z t} := by
    rw [← closure_Ioo ab.ne]
    exact closure_minimal (fun t ht => (pos t ht).le) (isClosed_le continuous_const cz)
  let W := fun t => y t * V t - d t * Z t
  have dw (t) : HasDerivAt W (-(exp (-t) * y t * Z t)) t := by
    convert ((dy t).mul (dv t)).sub ((dd t).mul (dz t)) using 1
    unfold Z V
    ring
  have anti : StrictAntiOn W (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · exact fun t _ => (dw t).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(dw t).deriv]
    exact neg_neg_of_pos (mul_pos (mul_pos (exp_pos _) (py t ht)) (pos t ht))
  have h := anti (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab
  have ha : 0 ≤ Z a := ends (left_mem_Icc.mpr ab.le)
  have hb : 0 ≤ Z b := ends (right_mem_Icc.mpr ab.le)
  simp [W,y,d,b] at h
  unfold b at hb
  linarith

/-- x.ana.ode.zeros.solution. Each open interval of length π contains a zero. -/
theorem oscillation (z v : ℝ → ℝ) (hz : ∀ t, HasDerivAt z (v t) t)
    (hv : ∀ t, HasDerivAt v (-(1 + exp (-t)) * z t) t) :
    (∀ a, ∃ t ∈ Ioo a (a + π), z t = 0) ∧ {t | z t = 0}.Infinite := by
  have h := interval z v hz hv
  refine ⟨h, infinite_of_not_bddAbove (not_bddAbove_iff.mpr ?_)⟩
  intro x
  obtain ⟨k,hk⟩ := exists_int_gt (x / π)
  obtain ⟨t,ht,e⟩ := h (k * π)
  exact ⟨t,e,lt_trans ((div_lt_iff₀ pi_pos).mp hk) ht.1⟩

end Arche.Lessons.LinearOde.Zeros
