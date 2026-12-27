import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Swing
noncomputable section
open Real Set

structure Motion (k : ℝ) (f x v : ℝ → ℝ) : Prop where
  rest : x 0 = 0
  still : v 0 = 0
  dx : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Ici 0) t
  dv : ∀ t ≥ 0, HasDerivWithinAt v (f t - k*x t) (Ici 0) t

def grows (x : ℝ → ℝ) := ∀ M : ℝ, ∃ t ≥ 0, M < |x t|

lemma unique {k : ℝ} {f x v y w : ℝ → ℝ} (hk : 0 < k)
    (h : Motion k f x v) (g : Motion k f y w) : EqOn x y (Ici 0) := by
  let E := fun t => k*(x t-y t)^2+(v t-w t)^2
  have d (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt E 0 (Ici 0) t := by
    convert ((((h.dx t ht).sub (g.dx t ht)).pow 2).const_mul k).add
      (((h.dv t ht).sub (g.dv t ht)).pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  intro t ht
  have e : E t = E 0 := (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun s hs => (d s hs).differentiableWithinAt)
    (fun s hs => by rw [(d s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ s hs)]; simp)
    ht (le_refl (0:ℝ))
  simp only [E,h.rest,g.rest,h.still,g.still] at e
  by_contra hn
  nlinarith [mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),sq_nonneg (v t-w t)]

def Result (k : ℝ) (f x v : ℝ → ℝ) (answer : Prop) :=
  Motion k f x v ∧ ∀ y w, Motion k f y w → EqOn y x (Ici 0) ∧ (grows y ↔ answer)

lemma result {k : ℝ} {f x v : ℝ → ℝ} {a : Prop} (hk : 0 < k)
    (h : Motion k f x v) (ha : grows x ↔ a) : Result k f x v a := by
  refine ⟨h,fun y w hy => ?_⟩
  have e := unique hk hy h
  refine ⟨e, Iff.trans ?_ ha⟩
  constructor <;> intro hg M <;> obtain ⟨t,ht,hm⟩ := hg M <;>
    exact ⟨t,ht,by simpa [e (show t ∈ Ici (0:ℝ) from ht)] using hm⟩

theorem which_grow :
    Result 1 (fun t => sin (2*t)) (fun t => (2*sin t-sin (2*t))/3)
      (fun t => (2*cos t-2*cos (2*t))/3) False ∧
    Result 1 cos (fun t => t*sin t/2) (fun t => (sin t+t*cos t)/2) True ∧
    Result 4 (fun t => sin (2*t)) (fun t => sin (2*t)/8-t*cos (2*t)/4)
      (fun t => t*sin (2*t)/2) True ∧
    Result 1 (fun _ => 1) (fun t => 1-cos t) sin False := by
  refine ⟨result (by norm_num) ?_ ?_,result (by norm_num) ?_ ?_,
    result (by norm_num) ?_ ?_,result (by norm_num) ?_ ?_⟩
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_sin t).const_mul 2).sub
        ((hasDerivAt_id' t).const_mul 2).sin).div_const 3 using 1
      ring
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_cos t).const_mul 2).sub
        (((hasDerivAt_id' t).const_mul 2).cos.const_mul 2)).div_const 3 using 1
      ring
  · simp only [iff_false]
    intro h
    obtain ⟨t,_,ht⟩ := h 1
    rw [lt_abs] at ht
    rcases ht with h|h <;> linarith [neg_one_le_sin t,sin_le_one t,neg_one_le_sin (2*t),sin_le_one (2*t)]
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).mul (hasDerivAt_sin t)).div_const 2 using 1
      ring
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_sin t).add ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).div_const 2 using 1
      ring
  · rw [iff_true]
    intro M
    obtain ⟨n,hn⟩ := exists_nat_gt (2*M)
    refine ⟨π/2+n*(2*π),by positivity,?_⟩
    dsimp only
    rw [sin_add_nat_mul_two_pi,sin_pi_div_two]
    apply lt_of_lt_of_le _ (le_abs_self _)
    nlinarith [pi_gt_three, show 0 ≤ (n:ℝ) by positivity]
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      have d := (hasDerivAt_id' t).const_mul 2
      convert (d.sin.div_const 8).sub (((hasDerivAt_id' t).mul d.cos).div_const 4) using 1
      ring
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_mul 2).sin).div_const 2 using 1
      ring
  · rw [iff_true]
    intro M
    obtain ⟨n,hn⟩ := exists_nat_gt (4*M)
    refine ⟨n*π,by positivity,?_⟩
    dsimp only
    rw [show 2*((n:ℝ)*π) = 0+n*(2*π) by ring,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,
      sin_zero,cos_zero]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    nlinarith [pi_gt_three, show 0 ≤ (n:ℝ) by positivity]
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      simpa using ((hasDerivAt_cos t).const_sub 1).hasDerivWithinAt (s := Ici 0)
    · intro t _
      simpa using (hasDerivAt_sin t).hasDerivWithinAt (s := Ici 0)
  · rw [iff_false]
    intro h
    obtain ⟨t,_,ht⟩ := h 2
    rw [lt_abs] at ht
    rcases ht with h|h <;> linarith [neg_one_le_cos t,cos_le_one t]
open MeasureTheory Filter Topology

lemma firstMoment (z : ℂ) (hz : z.re < 0) :
    IntegrableOn (fun t : ℝ => (t : ℂ)*Complex.exp (z*t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ)*Complex.exp (z*t)) = (1/z)^2 := by
  have h : 0 < -z.re := by linarith
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ)*Complex.exp (z*t)) (Ioi 0) := by
    have ht : IntegrableOn (fun t : ℝ => t*exp (z.re*t)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
        (by norm_num) zero_lt_one h
    apply Integrable.mono' ht (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [Complex.norm_exp,abs_of_pos (show 0 < t from ht)]
  have lim : Tendsto (fun t : ℝ => (t : ℂ)*Complex.exp (z*t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop h)).div_const (-z.re)
    rw [zero_div] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [Complex.norm_exp,abs_of_pos ht]
    field_simp [hz.ne]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)*Complex.exp (z*t))
      (Complex.exp (z*t)+z*(t*Complex.exp (z*t))) t := by
    have h₁ := (hasDerivAt_id' t).ofReal_comp
    convert h₁.mul ((h₁.const_mul z).cexp) using 1
    simp; ring
  have he := integrableOn_exp_mul_complex_Ioi hz 0
  have e := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (hd 0).continuousAt.continuousWithinAt (fun t _ => hd t) (he.add (hi.const_mul z)) lim
  simp only [integral_add he (hi.const_mul z), integral_const_mul,
    integral_exp_mul_complex_Ioi hz,Complex.ofReal_zero,mul_zero,Complex.exp_zero,zero_mul,sub_zero] at e
  have ne : z ≠ 0 := by intro h0; simp [h0] at hz
  refine ⟨hi,?_⟩
  field_simp at e ⊢
  linear_combination e


def price (p : ℝ) (x : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), exp (-p*t)*x t

set_option maxHeartbeats 800000 in
theorem prices (p : ℝ) (hp : 0 < p) :
    price p (fun t => (2*sin t-sin (2*t))/3) = 2/((p^2+1)*(p^2+4)) ∧
    price p (fun t => t*sin t/2) = p/(p^2+1)^2 ∧
    price p (fun t => sin (2*t)/8-t*cos (2*t)/4) = 2/(p^2+4)^2 ∧
    price p (fun t => 1-cos t) = 1/(p*(p^2+1)) := by
  let z (k : ℝ) : ℂ := ⟨-p,k⟩
  have hz (k : ℝ) : (z k).re < 0 := neg_lt_zero.mpr hp
  let E (k t : ℝ) := Complex.exp (z k*t)
  let M (k t : ℝ) := (t:ℂ)*E k t
  have ei (k) : IntegrableOn (E k) (Ioi 0) := integrableOn_exp_mul_complex_Ioi (hz k) 0
  have mi (k) : IntegrableOn (M k) (Ioi 0) := (firstMoment _ (hz k)).1
  have e (k) : (∫ t in Ioi (0:ℝ), E k t) = -1/z k := by
    simpa using integral_exp_mul_complex_Ioi (hz k) 0
  have m (k) : (∫ t in Ioi (0:ℝ), M k t) = (1/z k)^2 := (firstMoment _ (hz k)).2
  unfold price
  refine ⟨?_,?_,?_,?_⟩
  · have eq (t : ℝ) : exp (-p*t)*((2*sin t-sin (2*t))/3) =
        (2*RCLike.im (E 1 t)-RCLike.im (E 2 t))/3 := by
      simp [E,z,Complex.exp_im]; ring
    simp_rw [eq]
    rw [integral_div,integral_sub ((ei 1).im.const_mul 2) (ei 2).im,integral_const_mul,
      integral_im (ei 1),integral_im (ei 2),e,e]
    simp [z,neg_div,Complex.normSq_apply]
    ring_nf
    field_simp
    ring
  · have eq (t : ℝ) : exp (-p*t)*(t*sin t/2) = RCLike.im (M 1 t)/2 := by
      simp [M,E,z,Complex.exp_im]; ring
    simp_rw [eq]
    rw [integral_div,integral_im (mi 1),m]
    simp [z,Complex.normSq_apply,pow_two]
    field_simp
    ring
  · have eq (t : ℝ) : exp (-p*t)*(sin (2*t)/8-t*cos (2*t)/4) =
        RCLike.im (E 2 t)/8-RCLike.re (M 2 t)/4 := by
      simp [M,E,z,Complex.exp_im,Complex.exp_re]; ring
    simp_rw [eq]
    rw [integral_sub ((ei 2).im.div_const 8) ((mi 2).re.div_const 4),
      integral_div,integral_div,integral_im (ei 2),integral_re (mi 2),e,m]
    simp [z,neg_div,Complex.normSq_apply,pow_two]
    ring_nf
    field_simp
    ring
  · have eq (t : ℝ) : exp (-p*t)*(1-cos t) = RCLike.re (E 0 t)-RCLike.re (E 1 t) := by
      simp [E,z,Complex.exp_re]; ring
    simp_rw [eq]
    rw [integral_sub (ei 0).re (ei 1).re,integral_re (ei 0),integral_re (ei 1),e,e]
    simp [z,neg_div,Complex.normSq_apply]
    ring_nf
    field_simp
    ring
end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Swing
