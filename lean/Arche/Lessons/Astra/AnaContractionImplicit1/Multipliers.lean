import Mathlib
open Set Filter Topology
namespace Arche.Lessons.Astra.AnaContractionImplicit1.Multipliers
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]

private lemma onto (D : ι → E →L[ℝ] ℝ) (hD : LinearIndependent ℝ D) :
    Function.Surjective (ContinuousLinearMap.pi D) := by
  classical
  let T := (ContinuousLinearMap.pi D).toLinearMap
  change Function.Surjective T
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨φ, hφ, hk⟩ := (LinearMap.range T).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  let c := fun i => φ (Pi.basisFun ℝ ι i)
  have expand (y : ι → ℝ) : φ y = ∑ i, c i * y i := by
    have h := congrArg φ ((Pi.basisFun ℝ ι).sum_repr y)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, c, mul_comm] using h.symm
  have rel : ∑ i, c i • D i = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have e : φ (T x) = 0 := hk ⟨x,rfl⟩
    rw [expand] at e
    change (ContinuousLinearMap.apply ℝ ℝ x) (∑ i, c i • D i) = (0:ℝ)
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact e
  have hc := Fintype.linearIndependent_iff.mp hD c rel
  apply hφ
  apply LinearMap.ext
  intro y
  rw [expand]
  simp [hc]

private lemma prescribe {G : E → ι → ℝ} {a : E} {U : Set E} (ha : U ∈ 𝓝 a)
    {D : E →L[ℝ] (ι → ℝ)} (hd : HasStrictFDerivAt G D a)
    (hs : Function.Surjective D) : G '' U ∈ 𝓝 (G a) := by
  obtain ⟨L,hL⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let V := L.toContinuousLinearMap
  let A := fun s => a + V s
  have h0 : A 0 = a := by simp [A]
  have hA : HasStrictFDerivAt A V 0 := V.hasStrictFDerivAt.const_add a
  have hi : D.comp V = (ContinuousLinearEquiv.refl ℝ (ι → ℝ)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro s
    exact LinearMap.congr_fun hL s
  have h := (show HasStrictFDerivAt G D (A 0) by rwa [h0]).comp 0 hA
  rw [hi] at h
  have he := h.map_nhds_eq_of_equiv
  rw [h0] at he
  rw [← he, mem_map]
  have hu : U ∈ 𝓝 (A 0) := by rwa [h0]
  exact mem_of_superset (hA.continuousAt hu) fun s hs => ⟨A s, hs, rfl⟩

theorem certificate {U : Set E} (ho : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → ℝ) (g : ι → E → ℝ) (hf : ContDiffOn ℝ 1 f U)
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) U) (hz : ∀ i, g i a = 0)
    (ind : LinearIndependent ℝ (fun i => fderiv ℝ (g i) a))
    (best : (∀ x ∈ U, (∀ i, g i x = 0) → f x ≤ f a) ∨
            (∀ x ∈ U, (∀ i, g i x = 0) → f a ≤ f x)) :
    ∃! l : ι → ℝ, fderiv ℝ f a = ∑ i, l i • fderiv ℝ (g i) a := by
  let F : Option ι → E → ℝ := fun i => i.elim f g
  let D := fun i => fderiv ℝ (F i) a
  have dep : ¬ LinearIndependent ℝ D := by
    intro hi
    let G := fun x i => F i x
    have hd : HasStrictFDerivAt G (ContinuousLinearMap.pi D) a := by
      apply hasStrictFDerivAt_pi.mpr
      intro i
      have h : ContDiffOn ℝ 1 (F i) U := by cases i with
        | none => exact hf
        | some j => exact hg j
      have hc := h.contDiffAt (ho.mem_nhds ha)
      exact hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have hU := prescribe (ho.mem_nhds ha) hd (onto D hi)
    let y := fun t : ℝ => fun i : Option ι => i.elim t (fun _ => (0:ℝ))
    have cy : Continuous y := continuous_pi fun i => by
      cases i <;> simp [y] <;> fun_prop
    have ya : y (f a) = G a := by
      funext i
      cases i <;> simp [y,G,F,hz]
    have near : ∀ᶠ t in 𝓝 (f a), ∃ x ∈ U, (∀ i, g i x = 0) ∧ f x = t := by
      rw [← ya] at hU
      filter_upwards [cy.continuousAt hU] with t ht
      obtain ⟨x,hx,e⟩ := ht
      exact ⟨x,hx,fun i => congrFun e (some i),congrFun e none⟩
    rcases best with h|h
    · obtain ⟨t,ht,x,hx,e,rfl⟩ := near.exists_gt
      exact ht.not_ge (h x hx e)
    · obtain ⟨t,ht,x,hx,e,rfl⟩ := near.exists_lt
      exact ht.not_ge (h x hx e)
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  rw [Fintype.sum_option] at hc
  have hn : c none ≠ 0 := by
    intro h
    rw [h,zero_smul,zero_add] at hc
    cases i with
    | none => exact hi h
    | some j => exact hi (Fintype.linearIndependent_iff.mp ind (fun k => c (some k)) hc j)
  have eq : fderiv ℝ f a = ∑ i, (-(c none)⁻¹ * c (some i)) • fderiv ℝ (g i) a := by
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [show (∑ i, c (some i) • fderiv ℝ (g i) a) = -(c none • fderiv ℝ f a)
        from eq_neg_of_add_eq_zero_right hc, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hn]
  exact ⟨_, eq, fun l hl => funext (Fintype.linearIndependent_iffₛ.mp ind _ _ (hl.symm.trans eq))⟩

end Arche.Lessons.Astra.AnaContractionImplicit1.Multipliers
