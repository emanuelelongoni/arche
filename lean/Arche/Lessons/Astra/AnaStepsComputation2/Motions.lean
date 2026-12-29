import Mathlib


namespace Arche.Lessons.Astra.AnaStepsComputation2.Motions

open Filter Topology Set NormedSpace MeasureTheory
noncomputable section
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

def M (A : E) (t : ℝ) := exp (t • A)
@[simp] lemma atZero (A : E) : M A 0 = 1 := by simp [M]
variable [CompleteSpace E]
lemma right (A : E) (t : ℝ) : HasDerivAt (M A) (M A t * A) t :=
  hasDerivAt_exp_smul_const A t
lemma left (A : E) (t : ℝ) : HasDerivAt (M A) (A * M A t) t :=
  hasDerivAt_exp_smul_const' A t
lemma back (A : E) (h t : ℝ) :
    HasDerivAt (fun s => M A (h-s)) (-(M A (h-t)*A)) t := by
  simpa [Function.comp_def] using
    (right A (h-t)).scomp t ((hasDerivAt_id' t).const_sub h)
lemma cont (A : E) : Continuous (M A) :=
  continuous_iff_continuousAt.mpr fun t => (right A t).continuousAt

variable [NormOneClass E]
lemma bound (A : E) {s : ℝ} (hs : 0 ≤ s) : ‖M A s‖ ≤ Real.exp (s*‖A‖) := by
  have H (X : E) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
    rw [Real.exp_eq_exp_ℝ]
    apply (expSeries_hasSum_exp (𝕂 := ℝ) X).norm_le_of_bounded
      (expSeries_hasSum_exp (𝕂 := ℝ) ‖X‖)
    intro i
    rw [expSeries_apply_eq, expSeries_apply_eq,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X i) (by positivity)
  simpa [M,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] using H (s • A)

def bracket (A B : E) := A*B-B*A

lemma comm (A B : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖bracket (M A s) B‖ ≤ s * ‖bracket A B‖ * Real.exp (s*‖A‖) := by
  let f := fun r => M A r * B * M A (s-r)
  let g := fun r => M A r * bracket A B * M A (s-r)
  have der (r : ℝ) : HasDerivAt f (g r) r := by
    have d := ((right A r).mul_const B).mul (back A s r)
    convert d using 1
    dsimp [g,bracket]
    rw [(right A (s-r)).unique (left A (s-r))]
    noncomm_ring
  have cg : Continuous g := ((cont A |>.mul continuous_const).mul
    ((cont A).comp (continuous_const.sub continuous_id)))
  have eq : bracket (M A s) B = ∫ r in (0:ℝ)..s, g r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => der r)
      (cg.intervalIntegrable _ _)]
    simp [f,bracket]
  rw [eq]
  let C := ‖bracket A B‖ * Real.exp (s*‖A‖)
  have h (r : ℝ) (hr : r ∈ Ioc 0 s) : ‖g r‖ ≤ C := by
    calc
      _ ≤ (Real.exp (r*‖A‖) * ‖bracket A B‖) * Real.exp ((s-r)*‖A‖) := by
        dsimp [g]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (bound A hr.1.le) (norm_nonneg _)))
          (bound A (sub_nonneg.mpr hr.2)) (norm_nonneg _) (by positivity))
      _ = C := by
        rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
        unfold C
        ring_nf
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => C) hs
    (Eventually.of_forall h) intervalIntegrable_const).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact le_of_eq (by unfold C;ring)

lemma localBound (A B : E) {h : ℝ} (hh : 0 ≤ h) :
    ‖M (A+B) h - M A h*M B h‖ ≤ h^2/2 * ‖bracket A B‖ * Real.exp (h*(‖A‖+‖B‖)) := by
  let f := fun s => M (A+B) (h-s) * (M A s * M B s)
  let g := fun s => M (A+B) (h-s) * bracket (M A s) B * M B s
  have der (s : ℝ) : HasDerivAt f (g s) s := by
    have d := (back (A+B) h s).mul ((left A s).mul (left B s))
    convert d using 1
    dsimp [g,bracket,Pi.mul_apply]
    noncomm_ring
  have cg : Continuous g := by
    unfold g bracket
    have ca := cont A
    have cb := cont B
    have cc := cont (A+B)
    fun_prop
  rw [norm_sub_rev,show M A h*M B h - M (A+B) h = ∫ s in (0:ℝ)..h, g s by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s) (cg.intervalIntegrable _ _)]
    simp [f]]
  let C := ‖bracket A B‖ * Real.exp (h*(‖A‖+‖B‖))
  have p (s : ℝ) (hs : s ∈ Ioc 0 h) : ‖g s‖ ≤ s*C := by
    have hs0 := hs.1.le
    have rem := sub_nonneg.mpr hs.2
    have b := (bound (A+B) rem).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (norm_add_le A B) rem))
    calc
      _ ≤ Real.exp ((h-s)*(‖A‖+‖B‖)) * (s * ‖bracket A B‖ * Real.exp (s*‖A‖)) *
          Real.exp (s*‖B‖) := by
        dsimp [g]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul b (comm A B hs0) (norm_nonneg _) (by positivity)))
          (bound B hs0) (norm_nonneg _) (by positivity))
      _ = s*C := by
        unfold C
        rw [show h*(‖A‖+‖B‖) = (h-s)*(‖A‖+‖B‖)+s*‖A‖+s*‖B‖ by ring,
          Real.exp_add,Real.exp_add]
        ring
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => s*C) hh
    (Eventually.of_forall p) ((continuous_id.mul continuous_const).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_mul_const,integral_id]
  exact le_of_eq (by unfold C;ring)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
lemma telescoping (X Y : E) (C : ℝ) (hx : ‖X‖ ≤ C) (hy : ‖Y‖ ≤ C) (n : ℕ) :
    ‖X^(n+1)-Y^(n+1)‖ ≤ (n+1:ℝ)*‖X-Y‖*C^n := by
  have hc := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show X^(n+1+1)-Y^(n+1+1) = X^(n+1)*(X-Y)+(X^(n+1)-Y^(n+1))*Y by
      rw [pow_succ X (n+1),pow_succ Y (n+1)];noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le X _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _) (by positivity)))).trans ?_)
    push_cast
    exact le_of_eq (by ring)

lemma globalBound (A B : E) (n : ℕ) (hn : 1 ≤ n) :
    ‖exp (A+B) - (M A (1/n)*M B (1/n))^n‖ ≤
      1/(2*n:ℝ) * ‖bracket A B‖ * Real.exp (‖A‖+‖B‖) := by
  let h := 1/(n:ℝ)
  let C := ‖A‖+‖B‖
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : 0 ≤ h := by unfold h;positivity
  have hx : ‖M (A+B) h‖ ≤ Real.exp (h*C) :=
    (bound _ hh).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le _ _) hh))
  have hy : ‖M A h*M B h‖ ≤ Real.exp (h*C) := by
    unfold C
    rw [mul_add,Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (bound A hh) (bound B hh)
      (norm_nonneg _) (by positivity))
  have power : M (A+B) h ^ n = exp (A+B) := by
    let _ : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
    unfold M
    rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      show (n:ℝ)*h = 1 by unfold h;field_simp,one_smul]
  rw [← power]
  have tel : ‖M (A+B) h ^ n - (M A h*M B h)^n‖ ≤
      (n:ℝ)*‖M (A+B) h - M A h*M B h‖*Real.exp (h*C)^(n-1) := by
    simpa [Nat.sub_add_cancel hn,← Nat.cast_succ] using
      telescoping _ _ _ hx hy (n-1)
  refine tel.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (localBound A B hh) hn'.le) (by positivity : 0 ≤ Real.exp (h*C)^(n-1))).trans ?_)
  change (n:ℝ)*(h^2/2 * ‖bracket A B‖ * Real.exp (h*C))*Real.exp (h*C)^(n-1)
      ≤ 1/(2*n:ℝ) * ‖bracket A B‖ * Real.exp C
  rw [← mul_assoc, mul_assoc ((n:ℝ)*_), ← pow_succ',Nat.sub_add_cancel hn,
    ← Real.exp_natCast_mul,show n*(h*C) = C by unfold h;field_simp]
  exact le_of_eq (by unfold h; field_simp)

omit [NormOneClass E] in
lemma second (A B : E) (δ : ℝ) (hd : 0 < δ)
    (eq : ∀ t ∈ Ioo 0 δ, M A t * M B t = M (A+B) t) : A*B = B*A := by
  let D := fun t => A * M A t * M B t + M A t * (B * M B t)
  let F := fun t => (A+B) * M (A+B) t
  have H (t : ℝ) (ht : t ∈ Ioo 0 δ) : D t = F t := by
    have e : M (A+B) =ᶠ[𝓝 t] M A * M B := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (eq u hu).symm
    exact (((left A t).mul (left B t)).congr_of_eventuallyEq e).unique (left (A+B) t)
  have e0 : D 0 = F 0 := by simp [D,F]
  have e : D =ᶠ[𝓝[≥] 0] F := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht hu
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl|h
    · exact e0
    exact H t ⟨h,hu⟩
  have d := (((left A 0).const_mul A).mul (left B 0)).add
    ((left A 0).mul ((left B 0).const_mul B))
  have f := (left (A+B) 0).const_mul (A+B)
  have coeff := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0)
    (d.hasDerivWithinAt) (f.hasDerivWithinAt.congr_of_eventuallyEq e e0)
  simp only [atZero,mul_one,one_mul] at coeff
  simp only [add_mul,mul_add] at coeff
  have e' : A*B - B*A = (A*A*1 + A*B + (A*B + B*B)) -
      (A*A + A*B + (B*A + B*B)) := by noncomm_ring
  apply sub_eq_zero.mp
  rw [e',mul_one]
  rw [show A*A + A*B + (A*B + B*B) = A*A + A*B + (B*A + B*B) by
    calc
      _ = _ := coeff
      _ = _ := by abel,sub_self]

omit [NormOneClass E] in
theorem algebraBound (A B : E) (h1 : ‖(1:E)‖ ≤ 1) :
    (∀ h : ℝ, 0 ≤ h → ‖M (A+B) h - M A h*M B h‖ ≤
      h^2/2 * ‖bracket A B‖ * Real.exp (h*(‖A‖+‖B‖))) ∧
    (∀ n : ℕ, 1 ≤ n → ‖exp (A+B) - (M A (1/n)*M B (1/n))^n‖ ≤
      1/(2*n:ℝ) * ‖bracket A B‖ * Real.exp (‖A‖+‖B‖)) ∧
    (∀ δ : ℝ, 0 < δ → (∀ t ∈ Ioo 0 δ, M A t * M B t = M (A+B) t) → A*B = B*A) := by
    cases subsingleton_or_nontrivial E with
    | inl hs =>
      have zz (x : E) : ‖x‖ = 0 := by rw [Subsingleton.elim x 0,norm_zero]
      refine ⟨?_,?_,second A B⟩ <;> intros <;> simp [zz]
    | inr hn =>
      have : NormOneClass E := ⟨h1.antisymm (by
        have h := norm_mul_le (1:E) 1
        rw [one_mul] at h
        nlinarith [norm_pos_iff.mpr (one_ne_zero : (1:E) ≠ 0)])⟩
      exact ⟨fun _ hh => localBound A B hh,globalBound A B,second A B⟩

end

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 800000 in
theorem certificate {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A B : Matrix (Fin d) (Fin d) 𝕜) :
    (∀ h : ℝ, 0 ≤ h → ‖exp (algebraMap ℝ 𝕜 h • (A+B)) - exp (algebraMap ℝ 𝕜 h • A)*exp (algebraMap ℝ 𝕜 h • B)‖ ≤
      h^2/2 * ‖A*B-B*A‖ * Real.exp (h*(‖A‖+‖B‖))) ∧
    (∀ n : ℕ, 1 ≤ n → ‖exp (A+B) - (exp (algebraMap ℝ 𝕜 (1/n:ℝ) • A)*exp (algebraMap ℝ 𝕜 (1/n:ℝ) • B))^n‖ ≤
      1/(2*n:ℝ) * ‖A*B-B*A‖ * Real.exp (‖A‖+‖B‖)) ∧
    (∀ δ : ℝ, 0 < δ → (∀ t ∈ Ioo 0 δ,
      exp (algebraMap ℝ 𝕜 t • A) * exp (algebraMap ℝ 𝕜 t • B) = exp (algebraMap ℝ 𝕜 t • (A+B))) → A*B = B*A) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) 𝕜) :=
    .restrictScalars ℝ 𝕜 _
  refine algebraBound A B ?_
  cases d with
  | zero =>
    rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) 𝕜) 0,norm_zero]
    norm_num
  | succ k => simp

end Arche.Lessons.Astra.AnaStepsComputation2.Motions
