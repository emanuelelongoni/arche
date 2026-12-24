import Mathlib
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Arche.Lessons.Forms.Homotopy

abbrev S := ℝ × ℝ
abbrev J := Icc (0:ℝ) 1
abbrev D := J ×ˢ J
def e : S := (1,0)
def b : S := (0,1)

def edge (A : S → ℝ) (p : ℝ → S) := ∫ t in J, A (p t)

lemma slice (A : S → ℝ) (ha : ∀ x ∈ D, ContDiffAt ℝ ∞ A x)
    (p : ℝ → S) (v : S) (hp : MapsTo p J D) (hd : ∀ t, HasDerivAt p v t) :
    (∫ t in J, fderiv ℝ A (p t) v) = A (p 1) - A (p 0) := by
  have hc : ContinuousOn (fun t => fderiv ℝ A (p t) v) J := by
    intro t ht
    exact (((ha _ (hp ht)).fderiv_right (m := 1) (by simp)).continuousAt.comp
      (hd t).continuousAt |>.clm_apply continuousAt_const).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A ∘ p)
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((ha _ (hp ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
  · exact hc.intervalIntegrable_of_Icc zero_le_one

lemma square (A B : S → ℝ)
    (ha : ∀ x ∈ D, ContDiffAt ℝ ∞ A x) (hb : ∀ x ∈ D, ContDiffAt ℝ ∞ B x) :
    (∫ s in J, ∫ t in J, fderiv ℝ B (s,t) e) -
    (∫ s in J, ∫ t in J, fderiv ℝ A (s,t) b) =
    (edge B (1,·) - edge B (0,·)) - (edge A (·,1) - edge A (·,0)) := by
  have hc : ContinuousOn (fun x : S => fderiv ℝ B x e) D := fun x hx =>
    (((hb x hx).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hi : Integrable (Function.uncurry (fun s t => fderiv ℝ B (s,t) e))
      ((volume.restrict J).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_integral_swap hi]
  have line (F : S → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ F x)
      (p : ℝ → S) (hp : MapsTo p J D) (cp : Continuous p) :
      IntegrableOn (fun t => F (p t)) J :=
    ContinuousOn.integrableOn_Icc fun t ht =>
      ((hf _ (hp ht)).continuousAt.comp cp.continuousAt).continuousWithinAt
  unfold edge
  rw [← integral_sub (line B hb (1,·) (fun _ h => ⟨right_mem_Icc.mpr zero_le_one,h⟩) (by fun_prop))
    (line B hb (0,·) (fun _ h => ⟨left_mem_Icc.mpr zero_le_one,h⟩) (by fun_prop)),
    ← integral_sub (line A ha (·,1) (fun _ h => ⟨h,right_mem_Icc.mpr zero_le_one⟩) (by fun_prop))
    (line A ha (·,0) (fun _ h => ⟨h,left_mem_Icc.mpr zero_le_one⟩) (by fun_prop))]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact slice B hb (·,t) e (fun _ h => ⟨h,ht⟩)
      (fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact slice A ha (s,·) b (fun _ h => ⟨hs,h⟩)
      (fun t => (hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def pull (W : E → E →L[ℝ] ℝ) (G : S → E) (v x : S) :=
  W (G x) (fderiv ℝ G x v)

lemma differentiation (W : E → E →L[ℝ] ℝ) (G : S → E) (x v w : S)
    (hw : ContDiffAt ℝ ∞ W (G x)) (hg : ContDiffAt ℝ ∞ G x) :
    fderiv ℝ (pull W G v) x w = W (G x) (fderiv ℝ (fderiv ℝ G) x w v) +
      fderiv ℝ W (G x) (fderiv ℝ G x w) (fderiv ℝ G x v) := by
  have h := ((hw.differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).clm_apply
      (hasFDerivAt_const v x))
  exact congrArg (fun L : S →L[ℝ] ℝ => L w) h.fderiv |>.trans (by simp)


/-- ana.forms.homotopy.proof, step 1. Closedness is symmetry of the derivative. -/
theorem invariant (W : E → E →L[ℝ] ℝ) (G : S → E)
    (hw : ∀ x ∈ D, ContDiffAt ℝ ∞ W (G x)) (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ G x)
    (closed : ∀ x ∈ D, ∀ u v, fderiv ℝ W (G x) u v = fderiv ℝ W (G x) v u)
    (loop : ∀ s ∈ J, G (s,0) = G (s,1)) :
    edge (pull W G b) (0,·) = edge (pull W G b) (1,·) := by
  have sm (v : S) (x : S) (hx : x ∈ D) : ContDiffAt ℝ ∞ (pull W G v) x :=
    ((hw x hx).comp x (hg x hx)).clm_apply
      (((hg x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have st := square _ _ (sm e) (sm b)
  have vanish : (∫ s in J, ∫ t in J, fderiv ℝ (pull W G b) (s,t) e) =
      (∫ s in J, ∫ t in J, fderiv ℝ (pull W G e) (s,t) b) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have h : (s,t) ∈ D := ⟨hs,ht⟩
    dsimp only
    rw [differentiation W G _ b e (hw _ h) (hg _ h),
      differentiation W G _ e b (hw _ h) (hg _ h),
      closed _ h, (hg _ h).isSymmSndFDerivAt (by simp) e b]
  have sides : edge (pull W G e) (·,1) = edge (pull W G e) (·,0) := by
    unfold edge J
    rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have d (r : ℝ) (hr : r ∈ J) :
        deriv (fun u => G (u,r)) s = fderiv ℝ G (s,r) e :=
      (((hg (s,r) ⟨Ioo_subset_Icc_self hs,hr⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r))).deriv
    have eq : EqOn (fun u => G (u,0)) (fun u => G (u,1)) (Ioo 0 1) :=
      fun u hu => loop u (Ioo_subset_Icc_self hu)
    dsimp only [pull]
    rw [loop s (Ioo_subset_Icc_self hs), ← d 0 (left_mem_Icc.mpr zero_le_one),
      ← d 1 (right_mem_Icc.mpr zero_le_one), eq.deriv isOpen_Ioo hs]
  rw [vanish, sub_self, sides, sub_self, sub_zero] at st
  exact (sub_eq_zero.mp st.symm).symm

def project (L : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) L).comp (ContinuousLinearMap.mul ℝ ℂ)


def dz (f : ℂ → ℂ) (G : S → ℂ) (s t : ℝ) :=
  f (G (s,t)) * fderiv ℝ G (s,t) b

set_option maxHeartbeats 600000 in
/-- ana.forms.homotopy.proof, step 2. Project complex multiplication onto both components. -/
theorem holomorphic {U : Set ℂ} (ho : IsOpen U) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (G : S → ℂ) (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ G x) (hm : MapsTo G D U)
    (loop : ∀ s ∈ J, G (s,0) = G (s,1)) :
    (∫ t in J, dz f G 0 t) = ∫ t in J, dz f G 1 t := by
  have sm (x : S) (hx : x ∈ D) : ContDiffAt ℝ ∞ f (G x) :=
    ((hf.contDiffOn (n := ∞) ho).contDiffAt (ho.mem_nhds (hm hx))).restrict_scalars ℝ
  have hi (s : ℝ) (hs : s ∈ J) : IntegrableOn (dz f G s) J := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have h : (s,t) ∈ D := ⟨hs,ht⟩
    have c : ContinuousAt (fun u => (s,u)) t := by fun_prop
    have q : ContinuousAt (fun p => f (G p) * fderiv ℝ G p b) (s,t) :=
      ((sm _ h).continuousAt.comp (hg _ h).continuousAt).mul
        (((hg _ h).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply continuousAt_const)
    exact (q.comp c).continuousWithinAt
  have component (L : ℂ →L[ℝ] ℝ) :
      L (∫ t in J, dz f G 0 t) = L (∫ t in J, dz f G 1 t) := by
    rw [← L.integral_comp_comm (hi 0 (left_mem_Icc.mpr zero_le_one)),
      ← L.integral_comp_comm (hi 1 (right_mem_Icc.mpr zero_le_one))]
    apply invariant (project L ∘ f) G (fun x hx =>
      (project L).contDiff.contDiffAt.comp _ (sm _ hx)) hg _ loop
    intro x hx u v
    have cr := ((hf.differentiableAt (ho.mem_nhds (hm hx))).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    rw [((project L).hasFDerivAt.comp _ cr).fderiv]
    change L ((u * deriv f (G x)) * v) = L ((v * deriv f (G x)) * u)
    congr 1
    ring
  exact Complex.ext (component Complex.reCLM) (component Complex.imCLM)

/-- ana.forms.homotopy.proof. Combined conclusions. -/
theorem certificate :
    (∀ (W : E → E →L[ℝ] ℝ) (G : S → E)
    (_ : ∀ x ∈ D, ContDiffAt ℝ ∞ W (G x)) (_ : ∀ x ∈ D, ContDiffAt ℝ ∞ G x)
    (_ : ∀ x ∈ D, ∀ u v, fderiv ℝ W (G x) u v = fderiv ℝ W (G x) v u)
    (_ : ∀ s ∈ J, G (s,0) = G (s,1)),
      edge (pull W G b) (0,·) = edge (pull W G b) (1,·)) ∧
    (∀ (U : Set ℂ) (_ : IsOpen U) (f : ℂ → ℂ) (_ : DifferentiableOn ℂ f U)
    (G : S → ℂ) (_ : ∀ x ∈ D, ContDiffAt ℝ ∞ G x) (_ : MapsTo G D U)
    (_ : ∀ s ∈ J, G (s,0) = G (s,1)),
      (∫ t in J, dz f G 0 t) = ∫ t in J, dz f G 1 t) :=
  ⟨invariant, fun _ => holomorphic⟩

end Arche.Lessons.Forms.Homotopy
