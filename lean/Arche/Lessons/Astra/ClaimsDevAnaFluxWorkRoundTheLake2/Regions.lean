import Arche.Lessons.Forms.FalseExact

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Regions

open Real Arche.Lessons.Forms.FalseExact

def form (p q : Plane → ℝ) (z : Plane) : Plane →L[ℝ] ℝ :=
  p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ

def exactRegion (S : Set Plane) : Prop :=
  ∀ p q : Plane → ℝ, ContDiffOn ℝ 1 p S → ContDiffOn ℝ 1 q S →
    (∀ z ∈ S, fderiv ℝ q z (1,0) = fderiv ℝ p z (0,1)) →
    ∃ f : Plane → ℝ, ∀ z ∈ S, HasFDerivAt f (form p q z) z

private lemma coords (L : Plane →L[ℝ] ℝ) (x : Plane) :
    L x = x.1 * L (1,0) + x.2 * L (0,1) := by
  calc
    _ = L (x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane)) := by
      congr 1
      ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private lemma good {S : Set Plane} (ho : IsOpen S) (hc : Convex ℝ S) : exactRegion S := by
  intro p q hp hq h
  have d (z : Plane) (hz : z ∈ S) :=
    (((hp.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (((hq.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  apply hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
  intro z hz x y
  rw [(d z hz).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.fst_apply, ContinuousLinearMap.snd_apply,
    smul_eq_mul]
  rw [coords _ x, coords (fderiv ℝ q z) x, coords _ y, coords (fderiv ℝ q z) y, h z hz]
  ring

private lemma bad : ¬exactRegion U := by
  intro h
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have hp : ContDiffOn ℝ 1 P U := smooth.1.of_le (by simp)
  have hq : ContDiffOn ℝ 1 Q U := smooth.2.of_le (by simp)
  obtain ⟨f,hf⟩ := h P Q hp hq (by
    intro z hz
    have dP := ((hp.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have dQ := ((hq.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have dx := dQ.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
    have dy := dP.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
    exact dx.deriv.symm.trans ((closed z hz).trans dy.deriv))
  have pull (t : ℝ) : HasDerivAt (f ∘ γ) (α (γ t) (velocity t)) t :=
    (hf _ (avoids t)).comp_hasDerivAt t (tangent t)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => pull t) (a := 0) (b := 1) (by simp [unitValue])
  have ends : γ 1 = γ 0 := by simp [γ]
  rw [period, Function.comp_apply, Function.comp_apply, ends, sub_self] at ft
  exact one_ne_zero ft

theorem certificate :
    exactRegion Set.univ ∧ exactRegion {z | 0 < z.1} ∧
    ¬exactRegion ({0}ᶜ : Set Plane) ∧ exactRegion {z | z.1^2 + z.2^2 < 1} := by
  refine ⟨good isOpen_univ (convex_univ), good (isOpen_lt continuous_const continuous_fst) ?_,
    bad, good (isOpen_lt (by fun_prop) continuous_const) ?_⟩
  · intro x hx y hy a b ha hb he
    change 0 < x.1 at hx
    change 0 < y.1 at hy
    change 0 < a*x.1 + b*y.1
    rcases ha.eq_or_lt with h|h
    · subst a
      have : b = 1 := by linarith
      simpa [this]
    · positivity
  · intro x hx y hy a b ha hb he
    change x.1^2 + x.2^2 < 1 at hx
    change y.1^2 + y.2^2 < 1 at hy
    change (a*x.1 + b*y.1)^2 + (a*x.2 + b*y.2)^2 < 1
    have bound (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
      have hn := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))
      linear_combination hn + (a*u^2+b*v^2)*he
    have hlt : a*(x.1^2+x.2^2)+b*(y.1^2+y.2^2) < 1 := by
      rcases ha.eq_or_lt with h|h
      · subst a
        have : b = 1 := by linarith
        simpa [this]
      · linarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]
    linarith [bound x.1 y.1, bound x.2 y.2]

end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Regions
