import Arche.Lessons.Mechanics.Legendre
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
Hamilton's equations. The derivatives of the function `H`, the equations, and the conservation
of `H`. The first step, the inverse `V` of `v ↦ L_v(q, v)`, is in `Legendre.lean`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace Gradient

noncomputable section

namespace Arche.Lessons.Mechanics.Hamilton

open Legendre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : E × E → ℝ} {c : ℝ}

/-- `H(q, p)` is the maximum of `p · v - L(q, v)` over all `v`. -/
lemma H_isGreatest (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q p : E) :
    IsGreatest (range fun v => ⟪p, v⟫ - L (q, v)) (H L (q, p)) := by
  refine ⟨⟨V L q p, rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases e : v = V L q p
  · rw [e]
    exact le_rfl
  · have := strict hL h0 hc (snd_V hL h0 hc q p) e
    simp only [H]
    linarith

/-! ### Step 2: the derivatives of `H` -/

/-- The derivative of `H`; the terms with derivatives of `V` have the factor `p - L_v = 0`. -/
lemma H_hasFDerivAt (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (x : E × E) :
    HasFDerivAt (H L) ((innerSL ℝ (V L x.1 x.2)).comp (ContinuousLinearMap.snd ℝ E E) -
      (innerSL ℝ (fstGrad L x.1 (V L x.1 x.2))).comp (ContinuousLinearMap.fst ℝ E E)) x := by
  have dV := ((V_contDiff hL h0 hc).differentiable one_ne_zero x).hasFDerivAt
  have dL := (hL.differentiable two_ne_zero (x.1, V L x.1 x.2)).hasFDerivAt.comp x
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk dV)
  have d := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).inner ℝ dV).sub dL
  refine HasFDerivAt.congr_fderiv (f := H L) d (ContinuousLinearMap.ext fun z => ?_)
  have e := split (hL.differentiable two_ne_zero (x.1, V L x.1 x.2)) z.1
    (fderiv ℝ (fun x : E × E => V L x.1 x.2) x z)
  rw [snd_V hL h0 hc] at e
  simp [e, real_inner_comm z.2]
  ring

/-- `H_p(q, p) = V(q, p)`. -/
lemma H_snd (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q p : E) :
    sndGrad (H L) q p = V L q p := by
  have h := H_hasFDerivAt hL h0 hc (q, p)
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_snd h.differentiableAt, h.fderiv]
  simp

/-- `H_q(q, p) = -L_q(q, V(q, p))`. -/
lemma H_fst (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) (q p : E) :
    fstGrad (H L) q p = -fstGrad L q (V L q p) := by
  have h := H_hasFDerivAt hL h0 hc (q, p)
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_fst h.differentiableAt, h.fderiv]
  simp

lemma H_contDiff (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) :
    ContDiff ℝ 2 (H L) := by
  have cV := V_contDiff hL h0 hc
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun x => (innerSL ℝ (V L x.1 x.2)).comp (ContinuousLinearMap.snd ℝ E E) -
    (innerSL ℝ (fstGrad L x.1 (V L x.1 x.2))).comp (ContinuousLinearMap.fst ℝ E E), ?_,
    H_hasFDerivAt hL h0 hc⟩
  have i1 : ContDiff ℝ 1 fun x : E × E => innerSL ℝ (V L x.1 x.2) :=
    (innerSL ℝ (E := E)).contDiff.comp cV
  have i2 : ContDiff ℝ 1 fun x : E × E => innerSL ℝ (fstGrad L x.1 (V L x.1 x.2)) :=
    (innerSL ℝ (E := E)).contDiff.comp ((fst_contDiff hL).comp (contDiff_fst.prodMk cV))
  exact (i1.clm_comp contDiff_const).sub (i2.clm_comp contDiff_const)

/-! ### Step 3: the equations -/

/-- Part (b) on an interval `I` of any kind; `q'` is the derivative of `q`. -/
lemma equations (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) {I : Set ℝ}
    {q q' : ℝ → E} :
    (∀ t ∈ I, HasDerivWithinAt (fun s => sndGrad L (q s) (q' s)) (fstGrad L (q t) (q' t)) I t) ↔
    ∀ t ∈ I, q' t = sndGrad (H L) (q t) (sndGrad L (q t) (q' t)) ∧
      HasDerivWithinAt (fun s => sndGrad L (q s) (q' s))
        (-fstGrad (H L) (q t) (sndGrad L (q t) (q' t))) I t := by
  refine forall₂_congr fun t _ => ?_
  rw [H_snd hL h0 hc, H_fst hL h0 hc, V_snd hL h0 hc, neg_neg]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- Part (c): `H` is constant along the solutions of Hamilton's equations. -/
lemma conserved (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) {I : Set ℝ}
    (hI : I.OrdConnected) {q p : ℝ → E}
    (dq : ∀ t ∈ I, HasDerivWithinAt q (sndGrad (H L) (q t) (p t)) I t)
    (dp : ∀ t ∈ I, HasDerivWithinAt p (-fstGrad (H L) (q t) (p t)) I t) :
    ∀ s ∈ I, ∀ t ∈ I, H L (q s, p s) = H L (q t, p t) := by
  have d : ∀ t ∈ I, HasDerivWithinAt (fun s => H L (q s, p s)) 0 I t := by
    intro t ht
    have hd := (H_contDiff hL h0 hc).differentiable two_ne_zero (q t, p t)
    have path : HasDerivWithinAt (fun s => (q s, p s))
        (sndGrad (H L) (q t) (p t), -fstGrad (H L) (q t) (p t)) I t :=
      HasDerivWithinAt.prodMk (dq t ht) (dp t ht)
    have h := HasFDerivAt.comp_hasDerivWithinAt t hd.hasFDerivAt path
    rw [split hd, inner_neg_right, real_inner_comm, add_neg_cancel] at h
    exact h
  intro s hs t ht
  have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (by simp) ht hs
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- geo.mechanics.hamilton.proof. Parts (a), (b) and (c) for a general function `L`. -/
theorem hamilton (hL : ContDiff ℝ 2 L) (h0 : 0 < c) (hc : Convexity L c) :
    ((∀ q, Function.Bijective (sndGrad L q)) ∧
      (∀ q p v, V L q p = v ↔ sndGrad L q v = p) ∧
      (∀ q p, IsGreatest (range fun v => ⟪p, v⟫ - L (q, v)) (H L (q, p))) ∧
      ContDiff ℝ 2 (H L)) ∧
    (∀ (I : Set ℝ) (q q' : ℝ → E), I.OrdConnected → ContinuousOn q' I →
      (∀ t ∈ I, HasDerivWithinAt q (q' t) I t) →
      let p := fun s => sndGrad L (q s) (q' s)
      (∀ t ∈ I, HasDerivWithinAt p (fstGrad L (q t) (q' t)) I t) ↔
        ∀ t ∈ I, q' t = sndGrad (H L) (q t) (p t) ∧
          HasDerivWithinAt p (-fstGrad (H L) (q t) (p t)) I t) ∧
    (∀ (I : Set ℝ) (q p : ℝ → E), I.OrdConnected →
      (∀ t ∈ I, HasDerivWithinAt q (sndGrad (H L) (q t) (p t)) I t) →
      (∀ t ∈ I, HasDerivWithinAt p (-fstGrad (H L) (q t) (p t)) I t) →
      ∀ s ∈ I, ∀ t ∈ I, H L (q s, p s) = H L (q t, p t)) := by
  refine ⟨⟨bijective hL h0 hc, fun q p v => ⟨?_, ?_⟩, H_isGreatest hL h0 hc,
    H_contDiff hL h0 hc⟩, fun I q q' _ _ _ => equations hL h0 hc,
    fun I q p hI dq dp => conserved hL h0 hc hI dq dp⟩
  · rintro rfl
    exact snd_V hL h0 hc q p
  · rintro rfl
    exact V_snd hL h0 hc q v

/-- The remark in geo.mechanics.hamilton.proof: for `L = (m/2)|v|² - U(q)` the momentum is `mv`,
and `H = |p|²/(2m) + U(q)` is the energy. -/
theorem energy {m : ℝ} (hm : 0 < m) (U : E → ℝ) :
    let L : E × E → ℝ := fun x => m / 2 * ‖x.2‖ ^ 2 - U x.1
    (∀ q v, sndGrad L q v = m • v) ∧ Convexity L m ∧
      ∀ q p, H L (q, p) = ‖p‖ ^ 2 / (2 * m) + U q := by
  intro L
  have mom : ∀ q v, sndGrad L q v = m • v := by
    intro q v
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul (m / 2)).sub_const (U q)
    convert h using 1
    refine ContinuousLinearMap.ext fun w => ?_
    simp
    ring
  have mom' : ∀ q, sndGrad L q = fun v => m • v := fun q => funext (mom q)
  refine ⟨mom, fun q v w => ?_, fun q p => ?_⟩
  · have h : HasFDerivAt (fun v : E => m • v) (m • ContinuousLinearMap.id ℝ E) v :=
      (hasFDerivAt_id v).const_smul m
    rw [mom', h.fderiv]
    simp [inner_smul_left]
  · have hV : V L q p = m⁻¹ • p := by
      have inj : Function.Injective (sndGrad L q) := by
        rw [mom']
        exact smul_right_injective E hm.ne'
      have : sndGrad L q (m⁻¹ • p) = p := by rw [mom, smul_inv_smul₀ hm.ne']
      conv_lhs => rw [← this]
      exact Function.leftInverse_invFun inj _
    simp only [H, hV, L, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_inv,
      Real.norm_of_nonneg hm.le]
    field_simp
    ring

end Arche.Lessons.Mechanics.Hamilton
