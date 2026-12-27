import Mathlib
open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Harmless

abbrev D := Ici (0:ℝ)
def Bdd (g : ℝ → ℂ) := ∃ B : ℝ, ∀ x ∈ D, ‖g x‖ ≤ B
def Answer (a b : ℂ) (g u v : ℝ → ℂ) :=
  u 0 = 0 ∧ v 0 = 0 ∧ ∀ t ∈ D, HasDerivWithinAt u (v t) D t ∧
    HasDerivWithinAt v (g t - a * v t - b * u t) D t
def Stable (a b : ℂ) := ∀ g : ℝ → ℂ, ContinuousOn g D → Bdd g →
  ∃ u v, Answer a b g u v ∧ Bdd u

def p := (-1 + (√3 : ℝ) * Complex.I)/2
def q := (-1 - (√3 : ℝ) * Complex.I)/2

lemma roots : p+q = -1 ∧ p*q = 1 ∧ p.re < 0 ∧ q.re < 0 := by
  have s : ((√3 : ℝ):ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold p q
  refine ⟨by ring,?_,by norm_num [Complex.div_re,Complex.normSq_apply],by norm_num [Complex.div_re,Complex.normSq_apply]⟩
  linear_combination -(Complex.I^2)/4 * s - 3/4 * Complex.I_sq


lemma first (r : ℂ) (hr : 0 < r.re) (g : ℝ → ℂ) (cg : ContinuousOn g D) (bg : Bdd g) :
    ∃ u : ℝ → ℂ, u 0 = 0 ∧ Bdd u ∧ ∀ t ∈ D, HasDerivWithinAt u (g t - r*u t) D t := by
  let f := fun t : ℝ => Complex.exp (r*t) * g (max 0 t)
  have cf : Continuous f := by
    exact Continuous.mul (by fun_prop) (cg.comp_continuous (by fun_prop) (fun t => mem_Ici.mpr (le_max_left _ _)))
  let u := fun t : ℝ => Complex.exp (-(r*t)) * ∫ s in (0:ℝ)..t, f s
  refine ⟨u,by simp [u],?_,?_⟩
  · obtain ⟨B,h⟩ := bg
    have b : 0 ≤ B := (norm_nonneg _).trans (h 0 (mem_Ici.mpr le_rfl))
    refine ⟨B/r.re,fun t ht => ?_⟩
    let A := fun s : ℝ => Real.exp (r.re*s) * B
    have ci : IntervalIntegrable A volume 0 t := Continuous.intervalIntegrable (by unfold A; fun_prop) _ _
    have e : ‖∫ s in (0:ℝ)..t, f s‖ ≤ ∫ s in (0:ℝ)..t, A s := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht _ ci
      refine ae_of_all _ (fun s _ => ?_)
      simp only [f,A,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left (h _ (mem_Ici.mpr (le_max_left _ _))) (exp_pos _).le
    have eq : ∫ s in (0:ℝ)..t, A s = Real.exp (r.re*t) * (B/r.re) - Real.exp (r.re*0) * (B/r.re) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (r.re*s) * (B/r.re)) _ ci
      intro s _
      convert (((hasDerivAt_id' s).const_mul r.re).exp.mul_const (B/r.re)) using 1
      unfold A; field_simp
    unfold u
    rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact e.trans (eq.le.trans (sub_le_self _ (by positivity)))
  · intro t ht
    have d := (((hasDerivAt_id' t).ofReal_comp.const_mul r).neg.cexp).mul
      (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
        (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt (a := 0))
    apply HasDerivAt.hasDerivWithinAt
    convert d using 1
    unfold u f
    rw [max_eq_right (show 0 ≤ t from ht),Complex.ofReal_one]
    have e : Complex.exp (-(r*t)) * Complex.exp (r*t) = 1 := by rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
    linear_combination -g t * e

lemma good (a b r s : ℂ) (hr : 0 < r.re) (hs : 0 < s.re) (ha : r+s = a) (hb : r*s = b) :
    Stable a b := by
  subst a b
  intro g cg bg
  obtain ⟨y,yo,yb,dy⟩ := first r hr g cg bg
  obtain ⟨u,uo,ub,du⟩ := first s hs y (fun t ht => (dy t ht).continuousWithinAt) yb
  refine ⟨u,fun t => y t - s*u t,⟨uo,by simp [yo,uo],fun t ht => ⟨du t ht,?_⟩⟩,ub⟩
  convert (dy t ht).sub ((du t ht).const_mul s) using 1
  ring

lemma unique {a b : ℂ} {g u v x y : ℝ → ℂ} (hu : Answer a b g u v) (hx : Answer a b g x y) :
    EqOn u x D := by
  intro z hz
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-a) • ContinuousLinearMap.snd ℂ ℂ ℂ - b • ContinuousLinearMap.fst ℂ ℂ ℂ)
  let F := fun (t : ℝ) (p : ℂ × ℂ) => (p.2,g t - a*p.2 - b*p.1)
  have lip (t : ℝ) : LipschitzOnWith ‖L‖₊ (F t) univ := by
    have eq : F t = fun p => L p + (0,g t) := by
      funext p; ext1 <;> simp [F,L]; ring
    rw [eq]
    intro i _ j _; simp only [edist_add_right]; exact L.lipschitzWith i j
  have pair (u v : ℝ → ℂ) (s : Answer a b g u v) (t) (ht : t ∈ D) :
      HasDerivWithinAt (fun t => (u t,v t)) (F t (u t,v t)) D t :=
    (s.2.2 t ht).1.prodMk (s.2.2 t ht).2
  have e := ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => univ) (a:=0) (b:=z)
    (f := fun t => (u t,v t)) (g := fun t => (x t,y t))
    (fun t _ => lip t) (fun t ht => ((pair _ _ hu t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun t ht => (pair _ _ hu t ht.1).mono (Ici_subset_Ici.mpr ht.1)) (fun _ _ => mem_univ _)
    (fun t ht => ((pair _ _ hx t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun t ht => (pair _ _ hx t ht.1).mono (Ici_subset_Ici.mpr ht.1)) (fun _ _ => mem_univ _)
    (by simp [hu.1,hu.2.1,hx.1,hx.2.1])
  exact congrArg Prod.fst (e (right_mem_Icc.mpr hz))

lemma bad (b : ℝ) (g u v : ℝ → ℝ) (cg : Continuous g) (B : ℝ) (bg : ∀ t, |g t| ≤ B)
    (u0 : u 0 = 0) (v0 : v 0 = 0) (du : ∀ t, HasDerivAt u (v t) t)
    (dv : ∀ t, HasDerivAt v (g t - b*u t) t) (big : ∀ A, ∃ t, 0 ≤ t ∧ A < u t) :
    ¬ Stable 0 b := by
  intro s
  obtain ⟨x,y,hx,M,m⟩ := s (fun t => (g t : ℂ)) (by fun_prop)
    ⟨B,fun t _ => by simpa using bg t⟩
  have h : Answer 0 b (fun t => g t) (fun t => u t) (fun t => v t) := by
    refine ⟨by simp [u0],by simp [v0],fun t _ => ⟨(du t).ofReal_comp.hasDerivWithinAt,?_⟩⟩
    simpa using (dv t).ofReal_comp.hasDerivWithinAt (s := D)
  obtain ⟨t,ht,hm⟩ := big M
  have a := m t ht
  rw [unique hx h ht] at a
  exact hm.not_ge ((le_abs_self _).trans (by simpa using a))

lemma resonance : ¬ Stable 0 1 := by
  rw [← Complex.ofReal_one]
  refine bad 1 (fun t => 2*cos t) (fun t => t*sin t) (fun t => sin t + t*cos t)
    (by fun_prop) 2 (fun t => ?_) (by simp) (by simp) (fun t => ?_) (fun t => ?_) (fun A => ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_cos_le_one t]
  · simpa using! (hasDerivAt_id' t).mul (hasDerivAt_sin t)
  · convert (hasDerivAt_sin t).add ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
    ring
  · obtain ⟨n,hn⟩ := exists_nat_gt (A / (2*π))
    have hb := (div_lt_iff₀ (by positivity)).mp hn
    refine ⟨π/2 + n*(2*π),by positivity,?_⟩
    rw [sin_add_nat_mul_two_pi,sin_pi_div_two]
    linarith [pi_pos]

lemma growing : ¬ Stable 0 (-1) := by
  rw [← Complex.ofReal_one,← Complex.ofReal_neg]
  refine bad (-1) (fun _ => 2) (fun t => exp t + exp (-t) - 2) (fun t => exp t - exp (-t))
    (by fun_prop) 2 (by intro; norm_num) (by norm_num) (by norm_num) (fun t => ?_) (fun t => ?_) (fun A => ?_)
  · convert ((hasDerivAt_exp t).add (hasDerivAt_id' t).neg.exp).sub_const 2 using 1
    simp [sub_eq_add_neg]
  · convert (hasDerivAt_exp t).sub (hasDerivAt_id' t).neg.exp using 1
    simp
  · refine ⟨|A|+2,by positivity,?_⟩
    linarith [add_one_le_exp (|A|+2),exp_pos (-(|A|+2)),le_abs_self A]

theorem certificate : (Stable 1 1 ∧ ¬ Stable 0 1 ∧ ¬ Stable 0 (-1) ∧ Stable 3 2) ∧
    ∀ z : ℂ, (z^2 + z + 1 = 0 ↔ z = p ∨ z = q) ∧
      (z^2 + 1 = 0 ↔ z = Complex.I ∨ z = -Complex.I) ∧
      (z^2 - 1 = 0 ↔ z = 1 ∨ z = -1) ∧
      (z^2 + 3*z + 2 = 0 ↔ z = -1 ∨ z = -2) := by
  refine ⟨⟨good _ _ (-p) (-q) ?_ ?_ ?_ ?_,resonance,growing,
    good _ _ 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,?_⟩
  · simpa using roots.2.2.1
  · simpa using roots.2.2.2
  · linear_combination -roots.1
  · simpa using roots.2.1
  · intro z
    have pair (r s : ℂ) : (z-r)*(z-s) = 0 ↔ z = r ∨ z = s := by
      rw [mul_eq_zero,sub_eq_zero,sub_eq_zero]
    refine ⟨?_,?_,?_,?_⟩
    · rw [← pair,show z^2 + z + 1 = (z-p)*(z-q) by linear_combination z*roots.1 - roots.2.1]
    · rw [← pair,show z^2 + 1 = (z-Complex.I)*(z- -Complex.I) by linear_combination Complex.I_sq]
    · rw [← pair,show z^2 - 1 = (z-1)*(z- -1) by ring]
    · rw [← pair,show z^2 + 3*z + 2 = (z- -1)*(z- -2) by ring]

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Harmless
