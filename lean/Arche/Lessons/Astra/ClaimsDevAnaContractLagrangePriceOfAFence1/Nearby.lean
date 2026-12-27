import Mathlib

open Set Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Nearby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma full {ι : Type*} [Fintype ι] (D : ι → E →L[ℝ] ℝ) (h : LinearIndependent ℝ D) :
    (ContinuousLinearMap.pi D).range = ⊤ := by
  classical
  by_contra ne
  obtain ⟨L,hL,z⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  obtain ⟨c,rfl⟩ := (LinearEquiv.piRing ℝ ℝ ι ℝ).symm.surjective L
  have sum : ∑ i, c i • D i = 0 := by
    ext x
    have hx := z (show ContinuousLinearMap.pi D x ∈ (ContinuousLinearMap.pi D).range from ⟨x,rfl⟩)
    rw [LinearMap.mem_ker] at hx
    simpa [mul_comm] using hx
  have e : c = 0 := funext (Fintype.linearIndependent_iff.mp h c sum)
  exact hL (by rw [e,map_zero])

/-- Index none records the objective, some i the ith constraint. -/
theorem certificate [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {F : Option ι → E → ℝ} {a : E} (c : ∀ i, ContDiffAt ℝ 1 (F i) a)
    (z : ∀ i, F (some i) a = 0)
    (li : LinearIndependent ℝ (fun i => fderiv ℝ (F i) a))
    (N : Set E) (hn : N ∈ 𝓝 a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, |e| < δ →
      ∃ x ∈ N, (∀ i, F (some i) x = 0) ∧ F none x = F none a + e := by
  let := FiniteDimensional.completeSpace ℝ E
  let G := fun x i => F i x
  have d : HasStrictFDerivAt G (ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) a)) a :=
    hasStrictFDerivAt_pi.mpr fun i =>
      (c i).hasStrictFDerivAt ((c i).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have openG : G '' N ∈ 𝓝 (G a) := by
    rw [← d.map_nhds_eq_of_surj (full _ li)]
    rw [Filter.mem_map]
    exact mem_of_superset hn (subset_preimage_image G N)
  let u := fun e : ℝ => fun i : Option ι => Option.elim i (F none a + e) (fun _ => (0:ℝ))
  have cu : Continuous u := by
    apply continuous_pi
    rintro (_|i) <;> simp [u] <;> fun_prop
  have eq : u 0 = G a := by funext i; cases i <;> simp [u,G,z]
  have h : u ⁻¹' (G '' N) ∈ 𝓝 (0 : ℝ) := cu.continuousAt (by rwa [eq])
  obtain ⟨δ,hδ,t⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun e he => ?_⟩
  obtain ⟨x,hx,ex⟩ := t (show e ∈ Metric.ball (0:ℝ) δ by simpa [Metric.mem_ball] using he)
  exact ⟨x,hx,fun i => congrFun ex (some i),congrFun ex none⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Nearby
