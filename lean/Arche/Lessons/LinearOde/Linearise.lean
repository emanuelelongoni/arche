import Mathlib

namespace Arche.Lessons.LinearOde.Linearise
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ana.ode.linearise.proof, step 1. Estimate the nonlinear contribution for any
symmetric bilinear form, retaining its exact linear contribution. -/
theorem remainder {f : E → E} {A : E →L[ℝ] E} (hf : HasFDerivAt f A 0)
    (h0 : f 0 = 0) (P : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ x y, P x y = P y x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : ℝ → E) (t : ℝ), ‖x t‖ ≤ ε →
      HasDerivAt x (f (x t)) t →
      deriv (fun s => P (x s) (x s)) t ≤
        P (A (x t)) (x t) + P (x t) (A (x t)) + ‖x t‖ ^ 2 / 2 := by
  let k := 1 / (4 * (‖P‖ + 1))
  have hk : 0 < k := by unfold k; positivity
  have small : ∀ᶠ y in 𝓝 (0 : E), ‖f y - A y‖ ≤ k * ‖y‖ := by
    simpa [h0] using hf.isLittleO.def hk
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨ε/2, by positivity, fun x t ht hx => ?_⟩
  have hr : ‖f (x t) - A (x t)‖ ≤ k * ‖x t‖ :=
    hb (show x t ∈ Metric.ball 0 ε by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have d := ((P.hasFDerivAt.comp_hasDerivAt t hx).clm_apply hx).deriv
  simp only [Function.comp_apply] at d
  rw [d]
  let r := f (x t) - A (x t)
  have b : P (x t) r ≤ ‖x t‖ ^ 2 / 4 := by
    calc
      _ ≤ ‖P (x t) r‖ := le_abs_self _
      _ ≤ ‖P‖ * ‖x t‖ * ‖r‖ := P.le_opNorm₂ _ _
      _ ≤ (‖P‖ + 1) * ‖x t‖ * (k * ‖x t‖) := by
        unfold r
        gcongr
        linarith
      _ = _ := by unfold k; field_simp
  rw [hs (f (x t)), hs (A (x t))]
  unfold r at b
  rw [map_sub] at b
  linarith

private lemma decreasing {V : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ V t)
    (hn : ∀ t ∈ Ioo 0 T, deriv V t ≤ 0) :
    AntitoneOn V (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableWithinAt
  · rwa [interior_Icc]

/-- ana.ode.linearise.proof, step 2. A first exit forces the energy back
below its starting value, contradicting the boundary energy. -/
theorem firstExit {V R : ℝ → ℝ} {T ε : ℝ}
    (hc : ContinuousOn R (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ V t)
    (hn : ∀ t ∈ Icc 0 T, R t < ε → deriv V t ≤ 0)
    (hb : ∀ t ∈ Icc 0 T, ε ≤ R t → V 0 < V t) :
    ∀ t ∈ Icc 0 T, R t < ε := by
  intro t ht
  by_contra! h
  have compact : IsCompact (Icc 0 T ∩ R ⁻¹' Ici ε) := by
    rw [← Subtype.image_preimage_coe (Icc 0 T) (R ⁻¹' Ici ε)]
    exact (isClosed_Ici.preimage hc.domRestrict).isCompact.image continuous_subtypeVal
  obtain ⟨u,hu,hmin⟩ := compact.exists_isLeast ⟨t,ht,h⟩
  obtain ⟨⟨hu0,huT⟩,he⟩ := hu
  have sub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right huT
  have dec : AntitoneOn V (Icc 0 u) := by
    apply decreasing (fun s hs => hd s (sub hs))
    intro s hs
    apply hn s (sub (Ioo_subset_Icc_self hs))
    exact lt_of_not_ge (fun e => hs.2.not_ge (hmin ⟨sub (Ioo_subset_Icc_self hs),e⟩))
  exact (hb u ⟨hu0,huT⟩ he).not_ge (dec (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0)

/-- ana.ode.linearise.proof, step 3. Integrate the scalar energy inequality. -/
theorem speed {V : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (_hc : 0 < c)
    (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ V t)
    (hn : ∀ t ∈ Ioo 0 T, deriv V t ≤ -(1 / (2*c)) * V t) :
    V T ≤ Real.exp (-(T / (2*c))) * V 0 := by
  let W := fun t => V t * Real.exp (t / (2*c))
  have d (t) (ht : t ∈ Icc 0 T) : HasDerivAt W
      (deriv V t * Real.exp (t / (2*c)) + V t * (Real.exp (t / (2*c)) * (1 / (2*c)))) t :=
    (hd t ht).hasDerivAt.mul ((hasDerivAt_id' t).div_const (2*c)).exp
  have dec : AntitoneOn W (Icc 0 T) := by
    apply decreasing (fun t ht => (d t ht).differentiableAt)
    intro t ht
    rw [(d t (Ioo_subset_Icc_self ht)).deriv]
    linarith [mul_le_mul_of_nonneg_right (hn t ht) (Real.exp_pos (t / (2*c))).le]
  have e := dec (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
  simpa [W] using e

end Arche.Lessons.LinearOde.Linearise
