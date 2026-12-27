import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces2.Resonance
open Set Real Topology Filter MeasureTheory
local notation "D" => Icc (0:ℝ) 1

def Solves (k : ℝ) (f u v : ℝ → ℂ) : Prop :=
  u 0 = 0 ∧ u 1 = 0 ∧ (∀ x ∈ D, HasDerivWithinAt u (v x) D x) ∧
  (∀ x ∈ D, HasDerivWithinAt v (-(k:ℂ)^2 * u x - f x) D x)
def Fits (k : ℝ) (f : ℝ → ℂ) := ∃ u v, Solves k f u v

def S (k x : ℝ) : ℂ := sin (k*x)
def C (k x : ℝ) : ℂ := cos (k*x)
lemma ds (k x : ℝ) : HasDerivWithinAt (S k) (C k x * k) D x := by
  simpa only [S,C,mul_one,Complex.ofReal_mul,Complex.ofReal_neg] using! ((((hasDerivAt_id' x).const_mul k).sin.hasDerivWithinAt
      (s := D)).ofReal_comp)
lemma dc (k x : ℝ) : HasDerivWithinAt (C k) (-S k x * k) D x := by
  simpa only [S,C,mul_one,Complex.ofReal_mul,Complex.ofReal_neg] using! ((((hasDerivAt_id' x).const_mul k).cos.hasDerivWithinAt
      (s := D)).ofReal_comp)
lemma circ (k x : ℝ) : S k x ^ 2 + C k x ^ 2 = 1 := by
  unfold S C
  exact_mod_cast sin_sq_add_cos_sq (k*x)

def prim (g : ℝ → ℂ) (x : ℝ) := ∫ y in (0:ℝ)..x, g y
lemma dp {g : ℝ → ℂ} (h : ContinuousOn g D) (x : ℝ) (hx : x ∈ D) :
    HasDerivWithinAt (prim g) (g x) D x := by
  have inst : TendstoIxxClass Ioc (𝓟 D) (𝓟 D) :=
    tendstoIxxClass_principal.mpr fun _ ha _ hb => Ioc_subset_Icc_self.trans
      (ordConnected_Icc.out ha hb)
  have ft : intervalIntegral.FTCFilter x (𝓝[D] x) (𝓝[D] x) :=
    { toTendstoIxxClass := tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin hx
      le_nhds := inf_le_left
      meas_gen := measurableSet_Icc.nhdsWithin_isMeasurablyGenerated _ }
  have hi : IntervalIntegrable g volume 0 x :=
    (h.mono (ordConnected_Icc.uIcc_subset (by simp) hx)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (h x hx)

variable {k : ℝ} {f : ℝ → ℂ}

lemma solves_of (hk : k ≠ 0) (hf : ContinuousOn f D)
    (c : ℂ) (hc : c * S k 1 + prim (S k * f) 1 * C k 1 = 0) : Fits k f := by
  let a := fun x => c + prim (C k * f) 1 - prim (C k * f) x
  let b := prim (S k * f)
  have da (x : ℝ) (hx : x ∈ D) : HasDerivWithinAt a (-(C k x * f x)) D x := by
    exact (dp ((show ContinuousOn (C k) D from fun t _ => (dc k t).continuousWithinAt).mul hf) x hx).const_sub _
  have db (x : ℝ) (hx : x ∈ D) : HasDerivWithinAt b (S k x * f x) D x :=
    dp ((show ContinuousOn (S k) D from fun t _ => (ds k t).continuousWithinAt).mul hf) x hx
  let u := fun x => (a x * S k x + b x * C k x) / (k:ℂ)
  let v := fun x => a x * C k x - b x * S k x
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  refine ⟨u,v,by simp [u,S,b,prim],?_,?_,?_⟩
  · simp only [u,a,b,add_sub_cancel_right,hc,zero_div]
  · intro x hx
    convert ((((da x hx).mul (ds k x)).add ((db x hx).mul (dc k x))).div_const (k:ℂ)) using 1
    unfold v
    field_simp
    ring
  · intro x hx
    convert (((da x hx).mul (dc k x)).sub ((db x hx).mul (ds k x))) using 1
    unfold u
    field_simp
    linear_combination f x * circ k x

lemma necessary (hf : ContinuousOn f D) (hs : sin k = 0) (h : Fits k f) :
    prim (S k * f) 1 = 0 := by
  obtain ⟨u,v,u0,u1,du,dv⟩ := h
  let W := fun x => (k:ℂ) * u x * C k x - v x * S k x
  have d (x : ℝ) (hx : x ∈ D) : HasDerivWithinAt W ((S k * f) x) D x := by
    convert ((((du x hx).const_mul (k:ℂ)).mul (dc k x)).sub ((dv x hx).mul (ds k x))) using 1
    simp only [Pi.mul_apply]
    ring
  have c : ContinuousOn (S k * f) D :=
    (show ContinuousOn (S k) D from fun t _ => (ds k t).continuousWithinAt).mul hf
  have hi : IntervalIntegrable (S k * f) volume 0 1 :=
    (show ContinuousOn (S k * f) (uIcc 0 1) by rwa [uIcc_of_le zero_le_one]).intervalIntegrable
  unfold prim
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (show ContinuousOn W D from fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi]
  simp [W,u0,u1,S,-Complex.ofReal_sin,hs]

lemma all_fit (hs : sin k ≠ 0) (hf : ContinuousOn f D) : Fits k f := by
  have nz : S k 1 ≠ 0 := by simp [S,-Complex.ofReal_sin,hs]
  apply solves_of (show k ≠ 0 by rintro rfl; simp at hs) hf (-(prim (S k * f) 1 * C k 1) / S k 1)
  rw [div_mul_cancel₀ _ nz,neg_add_cancel]

def Blocked (k : ℝ) := ∃ f, ContinuousOn f D ∧ ¬ Fits k f
lemma bad (hs : sin k = 0) (x : ℝ) (hx : x ∈ D) (nz : sin (k*x) ≠ 0) : Blocked k := by
  have cont : ContinuousOn (S k) D := fun t _ => (ds k t).continuousWithinAt
  refine ⟨S k,cont,fun h => ?_⟩
  have e := necessary cont hs h
  have p : 0 < ∫ y in (0:ℝ)..1, (sin (k*y))^2 :=
    intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun _ _ => sq_nonneg _)
      ⟨x,hx,sq_pos_of_ne_zero nz⟩
  have q : prim (S k * S k) 1 = (↑(∫ y in (0:ℝ)..1, (sin (k*y))^2) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [prim,S,Pi.mul_apply,Complex.ofReal_mul,sq]
  exact p.ne' (Complex.ofReal_eq_zero.mp (q.symm.trans e))

lemma clear (hs : sin k ≠ 0) : ¬ Blocked k := by
  rintro ⟨f,hf,no⟩
  exact no (all_fit hs hf)

lemma nonzero {x : ℝ} {m : ℤ} (a : m * π < x) (b : x < (m + 1 : ℝ) * π) :
    sin x ≠ 0 := by
  intro eq
  obtain ⟨n,rfl⟩ := sin_eq_zero_iff.mp eq
  have lo : m < n := by exact_mod_cast (lt_of_mul_lt_mul_right a pi_pos.le)
  have hi : n < m + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right b pi_pos.le)
  omega

theorem which_speeds :
    ¬ Blocked 1 ∧ Blocked π ∧ ¬ Blocked 5 ∧ Blocked (2*π) ∧ ¬ Blocked 10 := by
  have p := pi_gt_d4
  have q := pi_lt_d4
  refine ⟨clear (nonzero (m := 0) ?_ ?_),bad sin_pi (1/2) (by norm_num) ?_,
    clear (nonzero (m := 1) ?_ ?_),bad sin_two_pi (1/4) (by norm_num) ?_,
    clear (nonzero (m := 3) ?_ ?_)⟩
  all_goals first | (rw [show π * (1/2) = π/2 by ring,sin_pi_div_two]; norm_num)
                  | (rw [show 2*π * (1/4) = π/2 by ring,sin_pi_div_two]; norm_num)
                  | (solve | norm_num)
                  | (norm_num; linarith)

lemma odd_fit {g : ℝ → ℝ} (cont : Continuous g)
    (odd : ∀ x, g (1-x) = -g x) : Fits π (fun x => (g x : ℂ)) := by
  let h := fun y => sin (π*y) * g y
  have eq : (fun x => h (1 - x)) = fun x => -h x := by
    funext x
    simp only [h,odd,show π*(1-x) = π-π*x by ring,sin_pi_sub,mul_neg]
  have a := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) h 1
  rw [eq,intervalIntegral.integral_neg,sub_self,sub_zero] at a
  have z : (∫ y in (0:ℝ)..1, h y) = 0 := by linarith
  have e : prim (S π * (fun x => (g x : ℂ))) 1 = 0 := by
    have t := congrArg Complex.ofReal z
    rw [← intervalIntegral.integral_ofReal,Complex.ofReal_zero] at t
    simpa only [prim,S,Pi.mul_apply,h,Complex.ofReal_mul] using t
  apply solves_of pi_pos.ne' (by fun_prop) 0
  rw [e,zero_mul,zero_mul,zero_add]

lemma positive_no {g : ℝ → ℝ} (cont : Continuous g)
    (nn : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ g x) (pos : 0 < g (1/2)) :
    ¬ Fits π (fun x => (g x : ℂ)) := by
  intro h
  have eq := necessary (by fun_prop) sin_pi h
  have p : 0 < ∫ y in (0:ℝ)..1, sin (π*y) * g y := by
    apply intervalIntegral.integral_pos zero_lt_one (by fun_prop)
    · intro x hx
      exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1.le)
        (mul_le_of_le_one_right pi_pos.le hx.2)) (nn x hx)
    · refine ⟨1/2,by norm_num,?_⟩
      rwa [show π*(1/2) = π/2 by ring,sin_pi_div_two,one_mul]
  apply p.ne'
  apply Complex.ofReal_eq_zero.mp
  rw [← intervalIntegral.integral_ofReal]
  simpa only [prim,S,Pi.mul_apply,Complex.ofReal_mul] using eq

theorem which_loads :
    ¬ Fits π (S π) ∧ Fits π (S (2*π)) ∧ Fits π (C π) ∧
    Fits π (fun x => ((x-1/2 : ℝ) : ℂ)) ∧ ¬ Fits π (fun x => ((x^2 : ℝ) : ℂ)) := by
  refine ⟨positive_no (g := fun x => sin (π*x)) (by fun_prop) ?_ ?_,
    odd_fit (g := fun x => sin (2*π*x)) (by fun_prop) ?_,
    odd_fit (g := fun x => cos (π*x)) (by fun_prop) ?_,
    odd_fit (g := fun x => x-1/2) (by fun_prop) (fun x => by ring),
    positive_no (g := fun x => x^2) (by fun_prop) (fun x _ => sq_nonneg _) (by norm_num)⟩
  · intro x hx
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1.le)
      (mul_le_of_le_one_right pi_pos.le hx.2)
  · rw [show π*(1/2) = π/2 by ring,sin_pi_div_two]
    exact one_pos
  · intro x
    rw [show 2*π*(1-x) = 2*π-2*π*x by ring,sin_two_pi_sub]
  · intro x
    rw [show π*(1-x) = π-π*x by ring,cos_pi_sub]

/-- For real data, allowing complex-valued solutions does not change solvability. -/
theorem real_iff (g : ℝ → ℝ) : Fits k (fun x => (g x : ℂ)) ↔
    ∃ u v : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧
    (∀ x ∈ D, HasDerivWithinAt u (v x) D x) ∧
    (∀ x ∈ D, HasDerivWithinAt v (-k^2 * u x - g x) D x) := by
  constructor
  · rintro ⟨u,v,h0,h1,d,e⟩
    refine ⟨fun x => (u x).re,fun x => (v x).re,by simp [h0],by simp [h1],?_,?_⟩
    · exact fun x hx => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (d x hx)
    · intro x hx
      have t := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (e x hx)
      rw [← Complex.ofReal_pow] at t
      simpa [Function.comp_def,-Complex.ofReal_pow] using t
  · rintro ⟨u,v,h0,h1,d,e⟩
    refine ⟨fun x => (u x : ℂ),fun x => (v x : ℂ),by simp [h0],by simp [h1],
      fun x hx => (d x hx).ofReal_comp,?_⟩
    intro x hx
    simpa using (e x hx).ofReal_comp

end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces2.Resonance
