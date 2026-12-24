import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
The transition from velocities to momenta (Legendre transform). Positions, velocities and momenta lie in a real inner product space `E` of
finite dimension; `ℝⁿ` is the case `E = EuclideanSpace ℝ (Fin n)`. The derivatives `L_q` and `L_v`
are partial gradients.
-/

open Set Filter Topology
open scoped RealInnerProductSpace Gradient

noncomputable section

namespace Arche.Lessons.Mechanics.Legendre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `L_q(q, v)` for a function `L` of two variables. -/
def fstGrad (L : E × E → ℝ) (q v : E) : E := gradient (fun x => L (x, v)) q

/-- `L_v(q, v)` for a function `L` of two variables. -/
def sndGrad (L : E × E → ℝ) (q v : E) : E := gradient (fun x => L (q, x)) v

/-- `wᵀ L_vv(q, v) w ≥ c|w|²` for all `q, v, w`. -/
def Convexity (L : E × E → ℝ) (c : ℝ) : Prop :=
  ∀ q v w, c * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (sndGrad L q) v w, w⟫

/-- `V(q, ·)` is the inverse of `v ↦ L_v(q, v)`. -/
def V (L : E × E → ℝ) (q p : E) : E := Function.invFun (sndGrad L q) p

/-- `H(q, p) = p · V(q, p) - L(q, V(q, p))`. -/
def H (L : E × E → ℝ) (x : E × E) : ℝ := ⟪x.2, V L x.1 x.2⟫ - L (x.1, V L x.1 x.2)

variable {L : E × E → ℝ} {c : ℝ}

/-! ### Partial derivatives -/

lemma inner_snd {q v : E} (hL : DifferentiableAt ℝ L (q, v)) (w : E) :
    ⟪sndGrad L q v, w⟫ = fderiv ℝ L (q, v) (0, w) := by
  have h : HasFDerivAt (fun x => L (q, x))
      ((fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    hL.hasFDerivAt.comp v (hasFDerivAt_prodMk_right q v)
  rw [sndGrad, gradient, InnerProductSpace.toDual_symm_apply, h.fderiv]
  simp

lemma inner_fst {q v : E} (hL : DifferentiableAt ℝ L (q, v)) (w : E) :
    ⟪fstGrad L q v, w⟫ = fderiv ℝ L (q, v) (w, 0) := by
  have h : HasFDerivAt (fun x => L (x, v))
      ((fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inl ℝ E E)) q :=
    HasFDerivAt.comp q hL.hasFDerivAt (hasFDerivAt_prodMk_left q v)
  rw [fstGrad, gradient, InnerProductSpace.toDual_symm_apply, h.fderiv]
  simp

lemma split {q v : E} (hL : DifferentiableAt ℝ L (q, v)) (a w : E) :
    fderiv ℝ L (q, v) (a, w) = ⟪fstGrad L q v, a⟫ + ⟪sndGrad L q v, w⟫ := by
  rw [inner_fst hL, inner_snd hL, ← map_add]
  simp

lemma snd_contDiff (hL : ContDiff ℝ 2 L) : ContDiff ℝ 1 (fun x : E × E => sndGrad L x.1 x.2) := by
  have h : (fun x : E × E => sndGrad L x.1 x.2) = fun x => (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ L x).comp (ContinuousLinearMap.inr ℝ E E)) := by
    funext x
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_snd (hL.differentiable two_ne_zero _), InnerProductSpace.toDual_symm_apply]
    simp
  rw [h]
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    ((hL.fderiv_right (by norm_num)).clm_comp contDiff_const)

lemma fst_contDiff (hL : ContDiff ℝ 2 L) : ContDiff ℝ 1 (fun x : E × E => fstGrad L x.1 x.2) := by
  have h : (fun x : E × E => fstGrad L x.1 x.2) = fun x => (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ L x).comp (ContinuousLinearMap.inl ℝ E E)) := by
    funext x
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_fst (hL.differentiable two_ne_zero _), InnerProductSpace.toDual_symm_apply]
    simp
  rw [h]
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    ((hL.fderiv_right (by norm_num)).clm_comp contDiff_const)

lemma snd_contDiff_right (hL : ContDiff ℝ 2 L) (q : E) : ContDiff ℝ 1 (sndGrad L q) :=
  (snd_contDiff hL).comp (contDiff_const.prodMk contDiff_id)

/-! ### Step 1: the bijection -/

/-- Taylor's formula with the lower bound for the second derivative. -/
lemma taylor (hL : ContDiff ℝ 2 L) (hc : Convexity L c) (q u v : E) :
    L (q, u) + ⟪sndGrad L q u, v - u⟫ + c / 2 * ‖v - u‖ ^ 2 ≤ L (q, v) := by
  let w := v - u
  let a : ℝ → ℝ := fun s => ⟪sndGrad L q (u + s • w), w⟫ - c * ‖w‖ ^ 2 * s
  let g : ℝ → ℝ := fun s => L (q, u + s • w) - s * ⟪sndGrad L q u, w⟫ - c / 2 * ‖w‖ ^ 2 * s ^ 2
  have line : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add u
  have da : ∀ s, HasDerivAt a
      (⟪fderiv ℝ (sndGrad L q) (u + s • w) w, w⟫ - c * ‖w‖ ^ 2) s := by
    intro s
    have h := (((snd_contDiff_right hL q).differentiable one_ne_zero _).hasFDerivAt
      (x := u + s • w)).comp_hasDerivAt s (line s)
    have h2 := (h.inner ℝ (hasDerivAt_const s w)).sub ((hasDerivAt_id s).const_mul (c * ‖w‖ ^ 2))
    exact h2.congr_deriv (by simp)
  have ma : Monotone a := monotone_of_deriv_nonneg (fun s => (da s).differentiableAt) fun s => by
    rw [(da s).deriv]
    exact sub_nonneg.mpr (hc q _ w)
  have dg : ∀ s, HasDerivAt g (a s - a 0) s := by
    intro s
    have path : HasDerivAt (fun s : ℝ => (q, u + s • w)) ((0 : E), w) s :=
      HasDerivAt.prodMk (hasDerivAt_const s q) (line s)
    have h : HasDerivAt (fun s : ℝ => L (q, u + s • w)) (fderiv ℝ L (q, u + s • w) (0, w)) s :=
      HasFDerivAt.comp_hasDerivAt s
        (hL.differentiable two_ne_zero (q, u + s • w)).hasFDerivAt path
    rw [← inner_snd (hL.differentiable two_ne_zero _)] at h
    have h2 := (h.sub ((hasDerivAt_id s).mul_const ⟪sndGrad L q u, w⟫)).sub
      ((hasDerivAt_pow 2 s).const_mul (c / 2 * ‖w‖ ^ 2))
    exact h2.congr_deriv (by simp [a]; ring)
  have mg : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (dg s).continuousAt.continuousWithinAt)
      (fun s _ => (dg s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    rw [(dg s).deriv]
    exact sub_nonneg.mpr (ma hs.1.le)
  have h := mg (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g, w, zero_smul, one_smul, add_sub_cancel, add_zero] at h
  linarith

/-- The function `g(v) = L(q, v) - p · v` tends to infinity, so it has a minimum;
there `L_v(q, v) = p`. -/
lemma exists_critical (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q p : E) :
    ∃ v, sndGrad L q v = p := by
  let g : E → ℝ := fun v => L (q, v) - ⟪p, v⟫
  have cg : Continuous g :=
    (hL.continuous.comp (continuous_const.prodMk continuous_id)).sub (continuous_const.inner continuous_id)
  have lower : ∀ v, L (q, 0) + ‖v‖ * (c / 2 * ‖v‖ - ‖sndGrad L q 0 - p‖) ≤ g v := by
    intro v
    have h1 := taylor hL hc q 0 v
    have h2 := (abs_le.mp (abs_real_inner_le_norm (sndGrad L q 0 - p) v)).1
    rw [inner_sub_left] at h2
    rw [sub_zero] at h1
    simp only [g]
    nlinarith
  have grow : Tendsto g (cocompact E) atTop := by
    refine tendsto_atTop_mono lower ?_
    have n := tendsto_norm_cocompact_atTop (E := E)
    exact tendsto_atTop_add_const_left _ _ (n.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (n.const_mul_atTop (by positivity))))
  obtain ⟨v, hv⟩ := cg.exists_forall_le grow
  refine ⟨v, ext_inner_right ℝ fun w => ?_⟩
  have hd : HasFDerivAt g ((fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inr ℝ E E) -
      innerSL ℝ p) v :=
    ((hL.differentiable two_ne_zero (q, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right q v)).sub
      (innerSL ℝ p).hasFDerivAt
  have z := (show IsLocalMin g v from Eventually.of_forall hv).hasFDerivAt_eq_zero hd
  have := DFunLike.congr_fun z w
  rw [inner_snd (hL.differentiable two_ne_zero _)]
  simpa [sub_eq_zero] using this

/-- At a critical point `u` we have `g(v) > g(u)` for `v ≠ u`. -/
lemma strict (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) {q p u v : E}
    (hu : sndGrad L q u = p) (ne : v ≠ u) : L (q, u) - ⟪p, u⟫ < L (q, v) - ⟪p, v⟫ := by
  have h := taylor hL hc q u v
  rw [hu, inner_sub_right] at h
  have : 0 < c / 2 * ‖v - u‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    positivity
  linarith

lemma bijective (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q : E) :
    Function.Bijective (sndGrad L q) := by
  refine ⟨fun u v e => ?_, exists_critical hL h0 hc q⟩
  by_contra ne
  exact lt_asymm (strict hL h0 hc rfl (Ne.symm ne)) (strict hL h0 hc e.symm ne)

lemma snd_V (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q p : E) :
    sndGrad L q (V L q p) = p := Function.rightInverse_invFun (bijective hL h0 hc q).2 p

lemma V_snd (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q v : E) :
    V L q (sndGrad L q v) = v := Function.leftInverse_invFun (bijective hL h0 hc q).1 v

/-- `V` is continuously differentiable, by the theorem on the inverse of
`(q, v) ↦ (q, L_v(q, v))`. -/
lemma V_contDiff (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) :
    ContDiff ℝ 1 (fun x : E × E => V L x.1 x.2) := by
  let F : E × E → E × E := fun x => (x.1, sndGrad L x.1 x.2)
  have cF : ContDiff ℝ 1 F := contDiff_fst.prodMk (snd_contDiff hL)
  have injF : Function.Injective F := by
    rintro ⟨q, v⟩ ⟨q', v'⟩ e
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.mp e
    exact Prod.ext rfl ((bijective hL h0 hc q).1 e2)
  have FV : ∀ x : E × E, F (x.1, V L x.1 x.2) = x := fun x =>
    Prod.ext rfl (snd_V hL h0 hc x.1 x.2)
  rw [contDiff_iff_contDiffAt]
  intro x
  let y : E × E := (x.1, V L x.1 x.2)
  let D := fderiv ℝ (fun x : E × E => sndGrad L x.1 x.2) y
  have dS : HasFDerivAt (fun x : E × E => sndGrad L x.1 x.2) D y :=
    ((snd_contDiff hL).differentiable one_ne_zero y).hasFDerivAt
  have dF : HasFDerivAt F ((ContinuousLinearMap.fst ℝ E E).prod D) y := hasFDerivAt_fst.prodMk dS
  -- the derivative is invertible, because `L_vv` is
  have partialD : ∀ w, D (0, w) = fderiv ℝ (sndGrad L y.1) y.2 w := by
    intro w
    have h : HasFDerivAt (sndGrad L y.1) (D.comp (ContinuousLinearMap.inr ℝ E E)) y.2 :=
      HasFDerivAt.comp y.2 dS (hasFDerivAt_prodMk_right y.1 y.2)
    rw [h.fderiv]
    simp
  have inj : Function.Injective ((ContinuousLinearMap.fst ℝ E E).prod D : E × E →ₗ[ℝ] E × E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, w⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    have h1' : a = 0 := h1
    subst h1'
    have h2' : D (0, w) = 0 := h2
    have := hc y.1 y.2 w
    rw [← partialD, h2', inner_zero_left] at this
    have z : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    exact Prod.ext rfl (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm z (sq_nonneg _))))
  let e : (E × E) ≃L[ℝ] (E × E) := (LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv
  have de : HasFDerivAt F (e : E × E →L[ℝ] E × E) y := by
    convert dF using 1
    ext z <;> rfl
  have smooth := cF.contDiffAt.to_localInverse de one_ne_zero
  have right := (cF.contDiffAt.hasStrictFDerivAt de one_ne_zero).eventually_right_inverse
  rw [FV x] at smooth right
  have same : (fun x : E × E => (x.1, V L x.1 x.2)) =ᶠ[𝓝 x]
      cF.contDiffAt.localInverse de one_ne_zero := by
    filter_upwards [right] with z hz
    exact injF ((FV z).trans hz.symm)
  exact contDiff_snd.contDiffAt.comp x (smooth.congr_of_eventuallyEq same)

end Arche.Lessons.Mechanics.Legendre
