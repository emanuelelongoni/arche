import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.Orthonormal

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

open InnerProductSpace
variable {ι : Type*} {e : ι → H}

private theorem finiteIdentity (he : Orthonormal 𝕜 e) (x : H) (s : Finset ι) :
    ‖x‖^2 = ‖x - ∑ i ∈ s, ⟪e i,x⟫_𝕜 • e i‖^2 + ∑ i ∈ s, ‖⟪e i,x⟫_𝕜‖^2 := by
  let a := fun i => ⟪e i,x⟫_𝕜
  let p := ∑ i ∈ s, a i • e i
  have perp : ⟪p,x-p⟫_𝕜 = 0 := by
    unfold p
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i hi => by
      rw [inner_smul_left,inner_sub_right,he.inner_right_sum a hi]
      simp [a]
  have np : ‖p‖^2 = ∑ i ∈ s, ‖a i‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜),he.inner_sum]
    simp only [map_sum,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ perp
  rw [add_sub_cancel,← sq,← sq,← sq,np,add_comm] at h
  exact h

private theorem squares (he : Orthonormal 𝕜 e) (x : H) :
    Summable (fun i => ‖⟪e i,x⟫_𝕜‖^2) :=
  summable_of_sum_le (c := ‖x‖^2) (fun _ => sq_nonneg _) fun s =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (finiteIdentity he x s).symm

variable [CompleteSpace H]

private theorem synthesize (he : Orthonormal 𝕜 e) (a : ι → 𝕜)
    (ha : Summable fun i => ‖a i‖^2) :
    ∃ z : H, HasSum (fun i => a i • e i) z ∧ ∀ i, ⟪e i,z⟫_𝕜 = a i := by
  have h : Summable fun i => a i • e i :=
    (he.orthogonalFamily.summable_iff_norm_sq_summable a).mpr ha
  refine ⟨_,h.hasSum,fun i => ?_⟩
  have t := (tendsto_const_nhds (x := e i)).inner (𝕜 := 𝕜) h.hasSum
  apply tendsto_nhds_unique t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  exact (he.inner_right_sum a (hs (Finset.mem_singleton_self i))).symm

omit [CompleteSpace H] in
private theorem perp_iff (e : ι → H) (x : H) :
    x ∈ (span 𝕜 (Set.range e)).topologicalClosureᗮ ↔ ∀ i, ⟪e i,x⟫_𝕜 = 0 := by
  rw [orthogonal_closure,mem_orthogonal]
  refine ⟨fun h i => h _ (subset_span (Set.mem_range_self i)),fun h y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul r x _ hx => rw [inner_smul_left,hx,mul_zero]

/-- ana.hilbert.orthonormal.proof, part (a), including the limiting identity. -/
theorem projection (he : Orthonormal 𝕜 e) (x : H) :
    let M := (span 𝕜 (Set.range e)).topologicalClosure
    (∑' i, ‖⟪e i,x⟫_𝕜‖^2) ≤ ‖x‖^2 ∧
    (Function.support fun i => ⟪e i,x⟫_𝕜).Countable ∧
    HasSum (fun i => ⟪e i,x⟫_𝕜 • e i) (M.starProjection x) ∧
    ‖x‖^2 = ‖x - M.starProjection x‖^2 + ∑' i, ‖⟪e i,x⟫_𝕜‖^2 := by
  intro M
  have h := squares he x
  have b := h.tsum_le_of_sum_le fun s =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (finiteIdentity he x s).symm
  have cnt := h.countable_support
  obtain ⟨z,hz,eq⟩ := synthesize he _ h
  have mem : z ∈ M := by
    apply (isClosed_topologicalClosure _).mem_of_tendsto hz
    exact Eventually.of_forall fun s => M.sum_mem fun i _ =>
      M.smul_mem _ (le_topologicalClosure _ (subset_span (Set.mem_range_self i)))
  have ep : M.starProjection x = z := eq_starProjection_of_mem_orthogonal mem
    ((perp_iff e _).mpr fun i => by rw [inner_sub_right,eq,sub_self])
  rw [ep]
  refine ⟨b,cnt.mono (by intro i; simp [Function.mem_support]),hz,?_⟩
  have lim := (((tendsto_const_nhds (x := x)).sub hz).norm.pow 2).add h.hasSum
  exact tendsto_nhds_unique (tendsto_const_nhds.congr
    (fun s => finiteIdentity he x s)) lim

/-- ana.hilbert.orthonormal.proof, part (b). -/
theorem bases (he : Orthonormal 𝕜 e) :
    let M := (span 𝕜 (Set.range e)).topologicalClosure
    (M = ⊤ ↔ ∀ x : H, (∀ i, ⟪e i,x⟫_𝕜 = 0) → x = 0) ∧
    (M = ⊤ ↔ ∀ x : H, (∑' i, ‖⟪e i,x⟫_𝕜‖^2) = ‖x‖^2) := by
  intro M
  constructor
  · rw [← orthogonal_eq_bot_iff,eq_bot_iff]
    exact ⟨fun h x hx => h ((perp_iff e x).mpr hx),
      fun h x hx => h x ((perp_iff e x).mp hx)⟩
  · have key (x : H) := (projection he x).2.2.2
    constructor
    · intro h x
      have p := M.starProjection_eq_self_iff.mpr (show x ∈ M by rw [h]; trivial)
      have k := key x
      change ‖x‖^2 = ‖x-M.starProjection x‖^2 + _ at k
      simpa [p] using k.symm
    · intro h
      apply top_unique
      intro x _
      apply M.starProjection_eq_self_iff.mp
      have k := key x
      rw [h] at k
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (add_right_cancel (k.symm.trans (zero_add _).symm))))).symm

private theorem coords (he : Orthonormal 𝕜 e) (hd : (span 𝕜 (Set.range e)).topologicalClosure = ⊤) :
    ∃ U : H ≃ₗᵢ[𝕜] lp (fun _ : ι => 𝕜) 2, ∀ x i, U x i = ⟪e i,x⟫_𝕜 := by
  let L : H →ₗ[𝕜] lp (fun _ : ι => 𝕜) 2 :=
    { toFun := fun x => ⟨fun i => ⟪e i,x⟫_𝕜,by
        apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
        simpa using squares he x⟩
      map_add' := fun x y => lp.ext (funext fun i => inner_add_right _ _ _)
      map_smul' := fun r x => lp.ext (funext fun i => inner_smul_right _ _ _) }
  have iso (x : H) : ‖L x‖ = ‖x‖ := by
    have t : ‖L x‖^2 = ∑' i, ‖L x i‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (L x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (t.trans ((bases he).2.mp hd x))
  let I : H →ₗᵢ[𝕜] lp (fun _ : ι => 𝕜) 2 := ⟨L,iso⟩
  have sur : Function.Surjective I := by
    intro a
    have ha : Summable fun i => ‖a i‖^2 := by
      simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp a)
    obtain ⟨x,_,hx⟩ := synthesize he a ha
    exact ⟨x,lp.ext (funext hx)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective I sur,fun _ _ => rfl⟩

/-- ana.hilbert.orthonormal.proof, part (c). Remove the zero Gram–Schmidt outputs. -/
theorem countableBasis [TopologicalSpace.SeparableSpace H] (hi : ¬ FiniteDimensional 𝕜 H) :
    ∃ e : ℕ → H, Orthonormal 𝕜 e ∧ (span 𝕜 (Set.range e)).topologicalClosure = ⊤ ∧
      ∃ U : H ≃ₗᵢ[𝕜] lp (fun _ : ℕ => 𝕜) 2, (∀ x i, U x i = ⟪e i,x⟫_𝕜) ∧
        ∀ x y, ⟪U x,U y⟫_𝕜 = ⟪x,y⟫_𝕜 := by
  let d := TopologicalSpace.denseSeq H
  let g := gramSchmidtNormed 𝕜 d
  let J := {i : ℕ // g i ≠ 0}
  let v : J → H := fun i => g i
  have hv : Orthonormal 𝕜 v := gramSchmidtNormed_orthonormal' d
  have inc : span 𝕜 (Set.range d) ≤ span 𝕜 (Set.range v) := by
    rw [← span_gramSchmidt 𝕜 d,← span_gramSchmidtNormed_range (𝕜 := 𝕜) d]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : g i = 0
    · change g i ∈ span 𝕜 (Set.range v)
      rw [h]; exact zero_mem _
    exact subset_span ⟨⟨i,h⟩,rfl⟩
  have dense : Dense (span 𝕜 (Set.range v) : Set H) :=
    fun x => closure_mono (show Set.range d ⊆ (span 𝕜 (Set.range v) : Set H) from
      fun _ hy => inc (subset_span hy)) (TopologicalSpace.denseRange_denseSeq H x)
  have inf : Infinite J := by
    by_contra! h
    let W := span 𝕜 (Set.range v)
    let : FiniteDimensional 𝕜 W := Module.Finite.span_of_finite _ (Set.finite_range v)
    apply hi
    apply FiniteDimensional.of_surjective W.subtype
    exact fun y => ⟨⟨y, (W.isClosed_of_finiteDimensional.closure_eq ▸ dense y : y ∈ (W : Set H))⟩,rfl⟩
  obtain ⟨p⟩ := nonempty_equiv_of_countable (α := ℕ) (β := J)
  have he := hv.comp p p.injective
  have hd : (span 𝕜 (Set.range (v ∘ p))).topologicalClosure = ⊤ := by
    rw [Set.range_comp,p.surjective.range_eq,Set.image_univ]
    exact top_unique fun x _ => dense x
  obtain ⟨U,hu⟩ := coords he hd
  exact ⟨_,he,hd,U,hu,U.inner_map_map⟩

/-- ana.hilbert.orthonormal.proof, the final isomorphism. -/
theorem isomorphic [TopologicalSpace.SeparableSpace H] (hi : ¬ FiniteDimensional 𝕜 H)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (hj : ¬ FiniteDimensional 𝕜 G) :
    Nonempty (H ≃ₗᵢ[𝕜] G) := by
  obtain ⟨_,_,_,U,_⟩ := countableBasis hi
  obtain ⟨_,_,_,V,_⟩ := countableBasis hj
  exact ⟨U.trans V.symm⟩

end Arche.Lessons.HilbertSpaces.Orthonormal
