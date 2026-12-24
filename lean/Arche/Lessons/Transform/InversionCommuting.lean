import Mathlib

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Transform.InversionCommuting

open FourierTransform LineDeriv
noncomputable section
abbrev S := 𝓢(ℝ, ℂ)
def T : S →L[ℂ] S := (fourierInvCLM ℂ S).comp (fourierCLM ℂ S)
def X := SchwartzMap.smulLeftCLM (E := ℝ) ℂ (inner ℝ · (1 : ℝ))

lemma Xval (f : S) (x : ℝ) : X f x = x • f x := by
  have ht : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
  rw [X, SchwartzMap.smulLeftCLM_apply ht]
  simp [RCLike.inner_apply]

lemma commute (f : S) : T (X f) = X (T f) ∧ T (∂_{(1 : ℝ)} f) = ∂_{(1 : ℝ)} (T f) := by
  constructor
  · have h := congrArg (fun u : S => 𝓕⁻ u) (f.lineDerivOp_fourier_eq 1)
    rw [SchwartzMap.fourierInv_lineDerivOp_eq, fourier_smul, fourierInv_smul] at h
    have ne : -(2 * π * Complex.I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
        Complex.I_ne_zero)
    exact ((smul_right_inj ne).mp h).symm
  · change 𝓕⁻ (𝓕 (∂_{(1 : ℝ)} f)) = ∂_{(1 : ℝ)} (𝓕⁻ (𝓕 f))
    rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.lineDerivOp_fourierInv_eq]

def M (a : ℝ) (g : ℝ → ℂ) := fun x => (x-a) • g x
def Rapid (g : ℝ → ℂ) := ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x|^k * ‖g x‖ ≤ C

lemma Rapid.sub {g h : ℝ → ℂ} (hg : Rapid g) (hh : Rapid h) : Rapid (g-h) := by
  intro k
  obtain ⟨C, hc⟩ := hg k
  obtain ⟨D, hd⟩ := hh k
  refine ⟨C+D, fun x => ?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |x|^k)).trans
    (by rw [mul_add]; exact add_le_add (hc x) (hd x))

lemma Rapid.scale {g : ℝ → ℂ} (hg : Rapid g) (c : ℝ) : Rapid (c • g) := by
  intro k
  obtain ⟨C, hc⟩ := hg k
  refine ⟨‖c‖*C, fun x => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)

lemma Rapid.times {g : ℝ → ℂ} (hg : Rapid g) : Rapid (M 0 g) := by
  intro k
  obtain ⟨C, hc⟩ := hg (k+1)
  exact ⟨C, fun x => by simpa [M, norm_smul, pow_succ, mul_assoc] using hc x⟩

lemma Rapid.divide {g : ℝ → ℂ} {a : ℝ} (hg : Rapid (M a g)) (h : Continuous g) :
    Rapid g := by
  intro k
  obtain ⟨C, hc⟩ := hg k
  obtain ⟨D, hd⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    (show Continuous (fun x : ℝ => |x|^k * ‖g x‖) by fun_prop).continuousOn
  refine ⟨max C D, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall a 1
  · exact le_max_of_le_right ((le_abs_self _).trans (hd x hx))
  apply le_max_of_le_left
  apply le_trans _ (hc x)
  rw [M, norm_smul]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
    (by simpa [Metric.mem_closedBall, dist_eq_norm_sub] using (not_le.mp hx).le)) (by positivity)

lemma leibniz {g : ℝ → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) g) (a : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (M a g) =
      M a (iteratedDeriv (n+1) g) + ((n : ℝ)+1) • iteratedDeriv n g := by
  have d (m : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m+1) g x) x := by
    rw [iteratedDeriv_succ]
    exact (h.differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m) x).hasDerivAt
  have p (m : ℕ) (x : ℝ) : HasDerivAt (M a (iteratedDeriv m g))
      ((x-a) • iteratedDeriv (m+1) g x + iteratedDeriv m g x) x := by
    simpa only [one_smul] using! (((hasDerivAt_id' x).sub_const a).smul (d m x))
  induction n with
  | zero =>
    funext x
    simpa [M] using (p 0 x).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ (n := n+1), ih]
    funext x
    rw [((p (n+1) x).add ((d n x).const_smul ((n : ℝ)+1))).deriv]
    simp only [Pi.add_apply, Pi.smul_apply, M, Nat.cast_add, Nat.cast_one]
    module

lemma schwartz {g : ℝ → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) g)
    (r : ∀ n, Rapid (iteratedDeriv n g)) : ∃ f : S, ⇑f = g := by
  refine ⟨⟨g, h, fun k n => ?_⟩, rfl⟩
  simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using r n k

lemma division (f : S) (a : ℝ) (ha : f a = 0) : ∃ g : S, ⇑f = M a g := by
  let u := fun (x t : ℝ) => deriv ⇑f (a + t*(x-a))
  let g (x : ℝ) := ∫ t in Set.Ioc (0 : ℝ) 1, u x t
  have du : ContDiff ℝ (⊤ : ℕ∞) (deriv ⇑f) := (SchwartzMap.derivCLM ℝ ℂ f).smooth ⊤
  have smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    apply ContDiff.parametric_integral (f := u) isCompact_Icc Set.Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne
    unfold Function.uncurry u
    fun_prop
  have eq : ⇑f = M a g := by
    funext x
    have d (t : ℝ) : HasDerivAt (fun s => f (a + s*(x-a))) ((x-a) • u x t) t := by
      simpa only [one_mul] using! (f.hasDerivAt (a+t*(x-a))).scomp t
        (((hasDerivAt_id' t).mul_const (x-a)).const_add a)
    have c : Continuous (fun t => (x-a) • u x t) := by unfold u; have := du.continuous; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (c.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_smul] at h
    simpa [M, g, ha] using h.symm
  have rd (n : ℕ) : Rapid (iteratedDeriv n ⇑f) :=
    fun k => ⟨_, fun x => f.le_seminorm' ℝ k n x⟩
  have rg (n : ℕ) : Rapid (iteratedDeriv n g) := by
    apply Rapid.divide (a := a) _ (smooth.continuous_iteratedDeriv n (by simp))
    induction n with
    | zero => simpa [eq] using rd 0
    | succ n ih =>
      have h := rd (n+1)
      rw [eq, leibniz smooth] at h
      simpa only [add_sub_cancel_right] using h.sub (show Rapid (((n : ℝ)+1) • iteratedDeriv n g)
        from (ih.divide (smooth.continuous_iteratedDeriv n (by simp))).scale _)
  obtain ⟨b, hb⟩ := schwartz smooth rg
  exact ⟨b, by rw [hb, eq]⟩

def bell (x : ℝ) := Complex.exp (-π * (x : ℂ)^2)

lemma bellRapid : Rapid bell := by
  intro k
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg pi_pos k).bound zero_lt_one)
  refine ⟨max 1 (|R|^k), fun x => ?_⟩
  rw [bell, norm_cexp_neg_mul_sq, Complex.ofReal_re]
  by_cases hx : R ≤ |x|
  · apply le_max_of_le_left
    have h := hR |x| hx
    simp only [rpow_natCast, sq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
      abs_exp, one_mul] at h
    exact h.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)))
  · apply le_max_of_le_right
    refine le_trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)) ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _)
    · exact pow_le_pow_left₀ (abs_nonneg _) ((not_le.mp hx).le.trans (le_abs_self _)) _

lemma bellSchwartz : ∃ γ : S, ⇑γ = bell := by
  have sm : ContDiff ℝ (⊤ : ℕ∞) bell := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold bell
    fun_prop
  have ode : deriv bell = (-2*π : ℝ) • M 0 bell := by
    funext x
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using! Complex.ofRealCLM.hasDerivAt
    have d := (((h.pow 2).const_mul (-(π : ℂ))).cexp).deriv
    change deriv (fun t : ℝ => Complex.exp (-π * (t : ℂ)^2)) x = _
    convert d using 1
    simp [bell, M, Complex.real_smul]
    ring
  apply schwartz sm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using bellRapid
    | succ m =>
      rw [iteratedDeriv_succ', ode]
      have r : Rapid (iteratedDeriv m (M 0 bell)) := by
        cases m with
        | zero => simpa using bellRapid.times
        | succ j =>
          rw [leibniz sm]
          have e := (ih (j+1) (by omega)).times.sub
            ((ih j (by omega)).scale (-((j : ℝ)+1)))
          simpa only [neg_smul, sub_neg_eq_add] using e
      rw [show iteratedDeriv m ((-2*π : ℝ) • M 0 bell) =
          (-2*π : ℝ) • iteratedDeriv m (M 0 bell) from
        funext fun _ => iteratedDeriv_const_smul_field _ _]
      exact r.scale _

lemma transformedBell : 𝓕 bell = bell := by
  have h := fourier_gaussian_pi (b := 1) (by simp)
  simp only [mul_one, Complex.one_cpow, div_one, one_mul] at h
  exact h

lemma pointwise (f : S) (a : ℝ) : 𝓕⁻ (𝓕 ⇑f) a = f a := by
  have vanish (u : S) (hu : u a = 0) : T u a = 0 := by
    obtain ⟨g, hg⟩ := division u a hu
    have eq : u = X g - (a : ℂ) • g := by
      ext1 x
      change (⇑u) x = _
      rw [hg]
      simp [M, Xval, sub_smul, Complex.real_smul]
    rw [eq, map_sub, map_smul, (commute g).1]
    simp [Xval, Complex.real_smul]
  obtain ⟨γ, hγ⟩ := bellSchwartz
  have nz : γ a ≠ 0 := by rw [hγ]; exact Complex.exp_ne_zero _
  let c := T γ a / γ a
  have factor : T f a = c * f a := by
    have h := vanish (f - (f a / γ a) • γ) (by simp [div_mul_cancel₀ _ nz])
    rw [map_sub, map_smul] at h
    simp only [sub_apply, smul_apply, smul_eq_mul, sub_eq_zero] at h
    rw [h]
    unfold c
    ring
  have fixed : 𝓕 γ = γ := by
    ext1 x
    change 𝓕 ⇑γ x = γ x
    rw [hγ]
    exact congrFun transformedBell x
  have one : c = 1 := by
    have e : T γ a = γ a := by
      change 𝓕⁻ (𝓕 γ) a = γ a
      rw [fixed, SchwartzMap.fourierInv_coe, fourierInv_eq_fourier_neg,
        ← SchwartzMap.fourier_coe, fixed, hγ]
      simp [bell]
    unfold c
    rw [e, div_self nz]
  rw [one, one_mul] at factor
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
  exact factor

/-- ana.transform.inversion.proof-by-commuting. Two transforms reflect, so the third is an inverse. -/
theorem inversion :
    (∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ), f x = 𝓕⁻ (𝓕 ⇑f) x) ∧
    Function.Bijective (𝓕 : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) ∧
    ∀ f : 𝓢(ℝ, ℂ), 𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
  have reflect (f : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓕 (𝓕 f) x = f (-x) := by
    have h := pointwise f (-x)
    rw [fourierInv_eq_fourier_neg, neg_neg] at h
    exact h
  have fourth (f : 𝓢(ℝ, ℂ)) : 𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
    ext1 x
    rw [reflect, reflect, neg_neg]
  refine ⟨fun f x => (pointwise f x).symm, ⟨?_, fun f => ⟨_, fourth f⟩⟩, fourth⟩
  intro f g h
  calc
    f = 𝓕 (𝓕 (𝓕 (𝓕 f))) := (fourth f).symm
    _ = g := by rw [h, fourth]


end
end Arche.Lessons.Transform.InversionCommuting
