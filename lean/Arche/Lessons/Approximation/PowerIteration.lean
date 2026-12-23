import Mathlib

namespace Arche.Lessons.Approximation.PowerIteration

open Module Module.End Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- ana.approx.power-iteration.proof. The one-dimensional obstruction. -/
theorem obstruction :
    let A : End ℂ ℂ := 0
    A.charpoly.rootMultiplicity 0 = 1 ∧ A.HasEigenvector 0 1 ∧
    (∀ μ, A.HasEigenvalue μ → μ ≠ 0 → ‖μ‖ < ‖(0:ℂ)‖) ∧
    (1:ℂ) ∉ LinearMap.range (A - (0:ℂ) • 1) ∧
    ¬ ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun k : ℕ => (0:ℂ)⁻¹ ^ k • (A^k) 1) atTop (𝓝 (c • (1:ℂ))) := by
  intro A
  refine ⟨?_,⟨by simp [A],one_ne_zero⟩,?_,by simp [A],?_⟩
  · simpa [A,LinearMap.charpoly_zero] using
      (Polynomial.rootMultiplicity_X_sub_C (x := (0:ℂ)) (y := 0))
  · intro μ hm hn
    obtain ⟨x,hx⟩ := hm.exists_hasEigenvector
    exact False.elim ((smul_ne_zero hn hx.2) ((mem_eigenspace_iff.mp hx.1).symm.trans rfl))
  · rintro ⟨c,hc,ht⟩
    have hz : Tendsto (fun k : ℕ => (0:ℂ)⁻¹ ^ k • (A^k) 1) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp [hk.ne']
    exact hc (by simpa using tendsto_nhds_unique ht hz)

-- The cited powers-vanish criterion, via the spectral radius on the invariant space.
private lemma vanish (B : E →L[ℂ] E)
    (small : ∀ μ, HasEigenvalue (B : End ℂ E) μ → ‖μ‖ < 1) (w : E) :
    Tendsto (fun k : ℕ => (B^k) w) atTop (𝓝 0) := by
  cases subsingleton_or_nontrivial E with
  | inl h => exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => h.elim _ _)
  | inr h =>
    let := FiniteDimensional.completeSpace ℂ E
    obtain ⟨z,hz,eq⟩ := spectrum.exists_eNorm_eq_spectralRadius B
    rw [ContinuousLinearMap.spectrum_eq] at hz
    obtain ⟨r,hr,hr1⟩ := exists_between (small z (hasEigenvalue_iff_mem_spectrum.mpr hz))
    have rp := (norm_nonneg _).trans hr.le
    have lim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B
    have lt : spectralRadius ℂ B < ENNReal.ofReal r := by
      rw [← eq, ← ofReal_norm]
      exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hr) |>.mpr hr
    have decay : Tendsto (fun k : ℕ => B^k) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_pow_atTop_nhds_zero_of_lt_one rp hr1)
      filter_upwards [lim.eventually (gt_mem_nhds lt), eventually_gt_atTop 0] with k hk kp
      have root := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hr)).mp hk
      rw [one_div] at root
      simpa only [Real.rpow_inv_natCast_pow (norm_nonneg _) kp.ne'] using
        pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) root.le k
    apply squeeze_zero_norm (fun k => (B^k).le_opNorm w)
    simpa using decay.norm.mul_const ‖w‖

variable (A : End ℂ E) (l : ℂ) (v : E)

/-- ana.approx.power-iteration.proof, step 1. A two-vector chain would force multiplicity two. -/
theorem splitRange (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v) :
    IsCompl (ℂ ∙ v) (LinearMap.range (A - l • 1)) ∧
    (∀ w ∈ LinearMap.range (A - l • 1), A w ∈ LinearMap.range (A - l • 1)) := by
  let D := A - l • 1
  have inv : ∀ w ∈ LinearMap.range D, A w ∈ LinearMap.range D := by
    rintro _ ⟨u,rfl⟩
    exact ⟨A u, by simp [D]⟩
  have dv : D v = 0 := by simp [D,mem_eigenspace_iff.mp hv.1]
  have dim : finrank ℂ (LinearMap.ker D) ≤ 1 := by
    rw [show LinearMap.ker D = A.eigenspace l by ext; simp [D,sub_eq_zero]]
    exact (LinearMap.finrank_eigenspace_le A l).trans simple.le
  have rank := D.finrank_range_add_finrank_ker
  have dis : Disjoint (LinearMap.range D) (ℂ ∙ v) := by
    rw [Submodule.disjoint_span_singleton]
    rintro ⟨u,hu⟩
    have eq : ℂ ∙ v = A.genEigenspace l (↑(2:ℕ)) := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [Submodule.span_singleton_le_iff_mem,mem_genEigenspace_nat,LinearMap.mem_ker]
        change (D^2) v = 0
        rw [sq,mul_apply_eq_comp,dv,map_zero]
      · rw [finrank_span_singleton hv.2]
        exact (LinearMap.finrank_genEigenspace_le A l 2).trans simple.le
    have um : u ∈ ℂ ∙ v := by
      rw [eq,mem_genEigenspace_nat,LinearMap.mem_ker]
      change (D^2) u = 0
      rw [sq,mul_apply_eq_comp,hu,dv]
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp um
    rw [← hu,map_smul,dv,smul_zero]
  refine ⟨(Submodule.isCompl_iff_disjoint (LinearMap.range D) (ℂ ∙ v) ?_ |>.mpr dis).symm,inv⟩
  rw [finrank_span_singleton hv.2]
  omega
/-- ana.approx.power-iteration.proof, step 2, corrected to exclude zero.
Line convergence is expressed by converging nonzero scalar representatives. -/
theorem limits (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v)
    (dom : ∀ μ, A.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖) (hl : l ≠ 0)
    (x : E) (hx : x ∉ LinearMap.range (A - l • 1)) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun k : ℕ => l⁻¹ ^ k • (A^k) x) atTop (𝓝 (c • v)) ∧
    (∀ k : ℕ, (A^k) x ≠ 0) ∧
    Tendsto (fun k : ℕ => inner ℂ ((A^k) x) (A ((A^k) x)) /
      inner ℂ ((A^k) x) ((A^k) x)) atTop (𝓝 l) := by
  let W := LinearMap.range (A - l • 1)
  obtain ⟨spl,inv⟩ := splitRange A l v simple hv
  have xs : x ∈ (ℂ ∙ v) ⊔ W := by rw [spl.sup_eq_top]; trivial
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp xs
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hc : c ≠ 0 := by rintro rfl; exact hx (by simpa only [zero_smul,zero_add] using hw)
  have cv := smul_ne_zero hc hv.2
  let B : W →L[ℂ] W := (l⁻¹ • A.restrict (p := W) inv).toContinuousLinearMap
  have small : ∀ μ, HasEigenvalue (B : End ℂ W) μ → ‖μ‖ < 1 := by
    intro μ hm
    obtain ⟨z,hz⟩ := hm.exists_hasEigenvector
    have nz : (z:E) ≠ 0 := fun e => hz.2 (Subtype.ext e)
    have ez : l⁻¹ • A (z:E) = μ • (z:E) :=
      congrArg Subtype.val (mem_eigenspace_iff.mp hz.1)
    have az : A (z:E) = (l*μ) • (z:E) := by
      rw [mul_smul,← ez,smul_inv_smul₀ hl]
    have ne : l*μ ≠ l := by
      intro eq
      rw [eq] at az
      have ker : (z:E) ∈ A.eigenspace l := mem_eigenspace_iff.mpr az
      have line : ℂ ∙ v = A.eigenspace l := Submodule.eq_of_le_of_finrank_le
        (by rw [Submodule.span_singleton_le_iff_mem]; exact hv.1) (by
          rw [finrank_span_singleton hv.2]
          exact (LinearMap.finrank_eigenspace_le A l).trans simple.le)
      exact nz (Submodule.disjoint_def.mp spl.disjoint (z:E) (by rw [line]; exact ker) z.property)
    have eig : A.HasEigenvalue (l*μ) := by
      intro e
      have m := mem_eigenspace_iff.mpr az
      change A.eigenspace (l*μ) = ⊥ at e
      rw [e] at m
      exact nz m
    have bound := dom _ eig ne
    rw [norm_mul] at bound
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hl)).mp (by simpa)
  let d : W := ⟨w,hw⟩
  have dec : Tendsto (fun k : ℕ => ((B^k) d : E)) atTop (𝓝 0) :=
    (continuous_subtypeVal.tendsto (0 : W)).comp (vanish B small d)
  have p (k : ℕ) : ((B^k) d : E) = l⁻¹^k • (A^k) w := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change l⁻¹ • A ((B^k) d : E) = _
      rw [ih,map_smul,pow_succ',pow_succ' A,mul_apply_eq_comp,mul_smul]
  let X (k : ℕ) := (A^k) (c • v + w)
  have rep (k : ℕ) : l⁻¹^k • X k = c • v + ((B^k) d : E) := by
    unfold X
    rw [map_add,map_smul,hv.pow_apply,smul_add,smul_comm _ c,inv_pow,
      inv_smul_smul₀ (pow_ne_zero k hl),p,inv_pow]
  have conv : Tendsto (fun k => l⁻¹^k • X k) atTop (𝓝 (c • v)) := by
    simp_rw [rep]
    simpa using dec.const_add (c • v)
  refine ⟨c,hc,conv,?_,?_⟩
  · intro k e
    have r := rep k
    unfold X at r
    rw [e,smul_zero] at r
    exact cv (Submodule.disjoint_def.mp spl.disjoint (c • v) hu (by
        rw [show c • v = -((B^k) d : E) from eq_neg_of_add_eq_zero_left r.symm]
        exact W.neg_mem (Subtype.property _)))
  · have ac := ((LinearMap.toContinuousLinearMap A).continuous.tendsto _).comp conv
    have q := (conv.inner (𝕜 := ℂ) ac).div (conv.inner (𝕜 := ℂ) conv) (inner_self_ne_zero.mpr cv)
    change Tendsto (fun k => inner ℂ (l⁻¹^k • X k) (A (l⁻¹^k • X k)) /
      inner ℂ (l⁻¹^k • X k) (l⁻¹^k • X k)) atTop
      (𝓝 (inner ℂ (c • v) (A (c • v)) / inner ℂ (c • v) (c • v))) at q
    have lim : A (c • v) = l • c • v := by rw [map_smul,mem_eigenspace_iff.mp hv.1,smul_comm]
    rw [lim,inner_smul_right,mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr cv)] at q
    apply q.congr'
    filter_upwards with k
    rw [map_smul,inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
      mul_div_mul_left _ _ (by simp [hl]),mul_div_mul_left _ _ (by simp [hl])]

end Arche.Lessons.Approximation.PowerIteration
