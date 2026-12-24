import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.FalseWeak

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- ana.hilbert.false-weak.witness. Mathlib takes the linear argument second. -/
theorem witness {e : ℕ → H} (he : Orthonormal 𝕜 e) :
    (∀ y : H, Tendsto (fun n => ⟪y, e n⟫_𝕜) atTop (𝓝 ⟪y, (0 : H)⟫_𝕜)) ∧
    ¬ Tendsto (fun n => ‖e n - 0‖) atTop (𝓝 0) := by
  constructor
  · intro y
    have h := (he.inner_products_summable y).tendsto_atTop_zero
    rw [inner_zero_right, tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq, norm_nonneg, norm_inner_symm (e _) y] using h.sqrt
  · simp [he.1, tendsto_const_nhds_iff]

/-- ana.hilbert.false-weak.witness, norm criterion. -/
theorem criterion {u : ℕ → H} {x : H}
    (hw : ∀ y : H, Tendsto (fun n => ⟪y, u n⟫_𝕜) atTop (𝓝 ⟪y, x⟫_𝕜))
    (hn : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖)) :
    Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0) := by
  have hr := (RCLike.continuous_re (K := 𝕜)).continuousAt.tendsto.comp (hw x)
  have hs : Tendsto (fun n => ‖u n - x‖ ^ 2) atTop (𝓝 0) := by
    have h := ((hn.pow 2).sub (hr.const_mul 2)).add (tendsto_const_nhds (x := ‖x‖ ^ 2))
    simp only [Function.comp_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_re,
      ← RCLike.ofReal_pow] at h
    convert h using 2
    · simp [norm_sub_sq (𝕜 := 𝕜), inner_re_symm]
    · ring
  simpa [Real.sqrt_sq, norm_nonneg] using hs.sqrt

/-- ana.hilbert.false-weak.witness, compact operators preserve limits from weak to norm. -/
theorem compact_limit [CompleteSpace H] (T : H →L[𝕜] H)
    (hc : ∀ (v : ℕ → H) (C : ℝ), (∀ n, ‖v n‖ ≤ C) →
      ∃ z : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => T (v (φ n))) atTop (𝓝 z))
    {u : ℕ → H} {x : H}
    (hw : ∀ y : H, Tendsto (fun n => ⟪y, u n⟫_𝕜) atTop (𝓝 ⟪y, x⟫_𝕜)) :
    Tendsto (fun n => T (u n)) atTop (𝓝 (T x)) := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun n => InnerProductSpace.toDual 𝕜 H (u n))
    (by
      intro y
      obtain ⟨B,hB⟩ := (hw y).norm.bddAbove_range
      refine ⟨B, fun n => ?_⟩
      change ‖⟪u n,y⟫_𝕜‖ ≤ B
      rw [norm_inner_symm]
      exact hB (Set.mem_range_self n))
  simp only [LinearIsometryEquiv.norm_map] at hC
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra h
  obtain ⟨φ,hφ,hbad⟩ := extraction_forall_of_frequently
    (P := fun _ n => ¬ dist (T (u n)) (T x) < ε) (fun _ => not_eventually.mp h)
  obtain ⟨z,ψ,hψ,hz⟩ := hc (u ∘ φ) C (fun n => hC _)
  have he : z = T x := by
    apply ext_inner_left 𝕜
    intro y
    have hl := (hw (T.adjoint y)).comp (hφ.comp hψ).tendsto_atTop
    simp only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left] at hl
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hz) hl
  subst z
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
  exact hbad (ψ n) hn



/-- ana.hilbert.false-weak.witness instantiated on complex square-summable sequences. -/
theorem counterexample :
    ∃ e : ℕ → lp (fun _ : ℕ => ℂ) 2, Orthonormal ℂ e ∧
    (∀ y, Tendsto (fun n => ⟪y,e n⟫_ℂ) atTop (𝓝 0)) ∧
    ¬ Tendsto (fun n => ‖e n - 0‖) atTop (𝓝 0) := by
  let e : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun n => lp.single 2 n 1
  have he : Orthonormal ℂ e := by
    refine ⟨fun i => ?_,fun i j h => ?_⟩
    · simp [e,lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    · simp [e,lp.inner_single_left,h]
  exact ⟨e,he,by simpa using (witness he).1,(witness he).2⟩

/-- ana.hilbert.false-weak.witness, the pairwise distance in the gist. -/
theorem separation {e : ℕ → H} (he : Orthonormal 𝕜 e) {i j : ℕ} (h : i ≠ j) :
    dist (e i) (e j) = Real.sqrt 2 := by
  rw [dist_eq_norm_sub,← Real.sqrt_sq (norm_nonneg (e i - e j)),
    norm_sub_sq (𝕜 := 𝕜),he.2 h,he.1,he.1]
  norm_num

end Arche.Lessons.HilbertSpaces.FalseWeak
