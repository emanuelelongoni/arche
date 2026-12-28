import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Local
open Set Metric
open scoped NNReal Topology

abbrev State := ℝ × ℝ
variable {m : ℝ} {F x y : ℝ → ℝ} {I J : Set ℝ}

def Solution (m : ℝ) (F : ℝ → ℝ) (I : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
    m * deriv (deriv x) t = F (x t)

noncomputable def field (m : ℝ) (F : ℝ → ℝ) (p : State) : State :=
  (p.2, m⁻¹ * F p.1)

lemma lip (m : ℝ) (hf : LocallyLipschitz F) : LocallyLipschitz (field m F) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).lipschitzWith.locallyLipschitz.prodMk
    ((m⁻¹ • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.locallyLipschitz.comp
      (hf.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).lipschitzWith.locallyLipschitz))

lemma motion (hm : 0 < m) (h : Solution m F I x) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun s => (x s, deriv x s)) (field m F (x t, deriv x t)) t := by
  obtain ⟨d,e,k⟩ := h t ht
  rw [field, ← k, inv_mul_cancel_left₀ hm.ne']
  exact d.hasDerivAt.prodMk e.hasDerivAt

lemma unique {V : State → State} (hv : LocallyLipschitz V) (hi : OrdConnected I)
    {p q : ℝ → State} (hp : ∀ t ∈ I, HasDerivAt p (V (p t)) t)
    (hq : ∀ t ∈ I, HasDerivAt q (V (q t)) t)
    {s : ℝ} (hs : s ∈ I) (he : p s = q s) : EqOn p q I := by
  intro t ht
  have sub := hi.uIcc_subset hs ht
  have cp : ContinuousOn p (uIcc s t) := fun r hr => (hp r (sub hr)).continuousAt.continuousWithinAt
  have cq : ContinuousOn q (uIcc s t) := fun r hr => (hq r (sub hr)).continuousAt.continuousWithinAt
  let S := p '' uIcc s t ∪ q '' uIcc s t
  have compact : IsCompact S := (isCompact_uIcc.image_of_continuousOn cp).union
    (isCompact_uIcc.image_of_continuousOn cq)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact hv.locallyLipschitzOn
  have pm : MapsTo p (uIcc s t) S := fun _ h => .inl (mem_image_of_mem _ h)
  have qm : MapsTo q (uIcc s t) S := fun _ h => .inr (mem_image_of_mem _ h)
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at cp cq sub pm qm
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => S)
      (fun _ _ => hK) cp (fun r hr => (hp r (sub (Ico_subset_Icc_self hr))).hasDerivWithinAt)
      (fun _ hr => pm (Ico_subset_Icc_self hr)) cq
      (fun r hr => (hq r (sub (Ico_subset_Icc_self hr))).hasDerivWithinAt)
      (fun _ hr => qm (Ico_subset_Icc_self hr)) he (right_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at cp cq sub pm qm
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => S)
      (fun _ _ => hK) cp (fun r hr => (hp r (sub (Ioc_subset_Icc_self hr))).hasDerivWithinAt)
      (fun _ hr => pm (Ioc_subset_Icc_self hr)) cq
      (fun r hr => (hq r (sub (Ioc_subset_Icc_self hr))).hasDerivWithinAt)
      (fun _ hr => qm (Ioc_subset_Icc_self hr)) he (left_mem_Icc.mpr h)

lemma solve {V : State → State} (hv : LocallyLipschitz V) (t : ℝ) (p : State) :
    ∃ a b : ℝ, t ∈ Ioo a b ∧ ∃ q : ℝ → State, q t = p ∧
      ∀ s ∈ Ioo a b, HasDerivAt q (V (q s)) s := by
  have compact := isCompact_closedBall p 1
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact hv.locallyLipschitzOn
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn hv.continuous.continuousOn
  let L : ℝ≥0 := C.toNNReal + 1
  have pos : 0 < (L : ℝ) := by unfold L; positivity
  let d := (L : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr pos
  have ht : t ∈ Ioo (t-d) (t+d) := ⟨by linarith, by linarith⟩
  have pl : IsPicardLindelof (fun _ => V) (⟨t, Ioo_subset_Icc_self ht⟩ : Icc (t-d) (t+d))
      p 1 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · simp only [NNReal.coe_one]
      intro x hx
      exact (hC x hx).trans ((Real.le_coe_toNNReal C).trans (by simp [L]))
    · simpa using hK
    · simp [d, mul_inv_cancel₀ pos.ne']
  obtain ⟨q,hq,dq⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨_,_,ht,q,hq,fun s hs =>
    (dq s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

lemma agreement (hm : 0 < m) (hf : LocallyLipschitz F)
    (hi : OrdConnected I) (hj : OrdConnected J)
    (hx : Solution m F I x) (hy : Solution m F J y)
    {t : ℝ} (ht : t ∈ I ∩ J) (e : x t = y t) (v : deriv x t = deriv y t) :
    EqOn x y (I ∩ J) ∧ EqOn (deriv x) (deriv y) (I ∩ J) := by
  have eq := unique (lip m hf) (hi.inter hj)
    (fun s hs => motion hm hx s hs.1) (fun s hs => motion hm hy s hs.2)
    ht (Prod.ext e v)
  exact ⟨fun _ h => congrArg Prod.fst (eq h), fun _ h => congrArg Prod.snd (eq h)⟩

/-- Solutions are unique as functions on the interval. No condition is
placed on the choice of extension outside it. -/
theorem certificate (hm : 0 < m) (hf : LocallyLipschitz F) :
    (∀ t x₀ v₀ : ℝ, ∃ a b : ℝ, t ∈ Ioo a b ∧ ∃ x : ℝ → ℝ,
      Solution m F (Ioo a b) x ∧ x t = x₀ ∧ deriv x t = v₀ ∧
      ∀ y, Solution m F (Ioo a b) y → y t = x₀ → deriv y t = v₀ → EqOn y x (Ioo a b)) ∧
    (∀ I J : Set ℝ, OrdConnected I → OrdConnected J → ∀ x y, Solution m F I x →
      Solution m F J y → ∀ t ∈ I ∩ J, x t = y t → deriv x t = deriv y t →
        EqOn x y (I ∩ J) ∧ EqOn (deriv x) (deriv y) (I ∩ J)) := by
  refine ⟨?_, fun _ _ hi hj _ _ hx hy _ ht => agreement hm hf hi hj hx hy ht⟩
  intro t x₀ v₀
  obtain ⟨a,b,ht,q,hq,dq⟩ := solve (lip m hf) t (x₀,v₀)
  let f := fun s => (q s).1
  have df (s) (hs : s ∈ Ioo a b) : HasDerivAt f (q s).2 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (dq s hs)
  have sol : Solution m F (Ioo a b) f := by
    intro s hs
    have d : HasDerivAt (fun r => (q r).2) (m⁻¹ * F (f s)) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (dq s hs)
    have dd : HasDerivAt (deriv f) (m⁻¹ * F (f s)) s :=
      d.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
        (fun r hr => (df r hr).deriv))
    exact ⟨(df s hs).differentiableAt, dd.differentiableAt,
      by rw [dd.deriv, mul_inv_cancel_left₀ hm.ne']⟩
  have fx : f t = x₀ := congrArg Prod.fst hq
  have fv : deriv f t = v₀ := (df t ht).deriv.trans (congrArg Prod.snd hq)
  refine ⟨a,b,ht,f,sol,fx,fv,?_⟩
  intro y hy ey vy s hs
  exact (agreement hm hf ordConnected_Ioo ordConnected_Ioo hy sol
    (t := t) ⟨ht,ht⟩ (ey.trans fx.symm) (vy.trans fv.symm)).1 ⟨hs,hs⟩

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Local
