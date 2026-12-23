import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.Riesz
private theorem minimum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (C : Set E) (ne : C.Nonempty) (cl : IsClosed C) (F : E → ℝ)
    (ct : Continuous F) (bd : BddBelow (F '' C))
    (mid : ∀ x ∈ C, ∀ y ∈ C, ∃ z ∈ C, ‖x-y‖^2 ≤ 4*(F x + F y - 2*F z)) :
    ∃ u ∈ C, ∀ y ∈ C, F u ≤ F y := by
  let I := sInf (F '' C)
  have lower (x) (hx : x ∈ C) : I ≤ F x := csInf_le bd (mem_image_of_mem _ hx)
  let δ (n : ℕ) := 1 / ((n : ℝ)+1)
  have approx (n : ℕ) : ∃ x ∈ C, F x < I + δ n := by
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt (ne.image F)
      (show I < I + δ n by unfold δ; exact lt_add_of_pos_right _ (by positivity))
    exact ⟨x,hx,h⟩
  choose x hx ha using approx
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cauchy : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds
      (show 0 < ε^2/8 by positivity)))
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨z,hz,b⟩ := mid _ (hx i) _ (hx j)
    rw [dist_eq_norm]
    have sq : ‖x i - x j‖^2 < ε^2 := by
      linarith [lower z hz,ha i,ha j,hN i hi,hN j hj]
    nlinarith [norm_nonneg (x i - x j)]
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete cauchy
  have le : F u ≤ I + 0 :=
    le_of_tendsto_of_tendsto ((ct.tendsto _).comp hu) (tendsto_const_nhds.add lim)
      (Eventually.of_forall fun i => (ha i).le)
  exact ⟨u,cl.mem_of_tendsto hu (Eventually.of_forall hx),fun y hy => by linarith [lower y hy]⟩

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
open scoped InnerProductSpace ComplexConjugate
open RCLike

omit [CompleteSpace H] in
private theorem unique (f : H →L[𝕜] 𝕜) (u v : H)
    (hu : ∀ x, f x = ⟪u,x⟫_𝕜) (hv : ∀ x, f x = ⟪v,x⟫_𝕜) : v = u := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
  rw [inner_sub_left, ← hv, ← hu,sub_self]

/-- ana.measure.riesz.proof-by-projection. Project off the kernel and scale the residual. -/
theorem byProjection (f : H →L[𝕜] 𝕜) : ∃! u, ∀ x, f x = ⟪u,x⟫_𝕜 := by
  suffices ∃ u, ∀ x, f x = ⟪u,x⟫_𝕜 by
    obtain ⟨u,h⟩ := this
    exact ⟨u,h,fun v => unique f u v h⟩
  by_cases h : f = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! a
    exact h (ContinuousLinearMap.ext a)
  let M := f.ker
  let : CompleteSpace M := f.isClosed_ker.completeSpace_coe
  obtain ⟨m,hm,n,hn,e⟩ := M.exists_add_mem_mem_orthogonal y
  have fm : f m = 0 := hm
  have fn : f n ≠ 0 := by
    intro a
    apply hy
    rw [e,map_add,fm,a,zero_add]
  have nn : n ≠ 0 := fun a => fn (by simp [a])
  refine ⟨(conj (f n) / (‖n‖ : 𝕜)^2) • n, fun x => ?_⟩
  have mem : x - (f x / f n) • n ∈ M := by
    change f _ = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ fn,sub_self]
  have ort := hn _ mem
  rw [← inner_conj_symm, starRingEnd_apply] at ort
  have b : ⟪n,x - (f x / f n) • n⟫_𝕜 = 0 := star_eq_zero.mp ort
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,sub_eq_zero] at b
  rw [inner_smul_left,b,map_div₀,map_pow,conj_ofReal,conj_conj]
  have nz : (‖n‖ : 𝕜) ≠ 0 := by simp [nn]
  field_simp

/-- ana.measure.riesz.proof-by-minimising. Minimize the real energy and test all directions. -/
theorem byMinimising (f : H →L[𝕜] 𝕜) : ∃! u, ∀ x, f x = ⟪u,x⟫_𝕜 := by
  let F (x : H) := ‖x‖^2 / 2 - re (f x)
  have bd : BddBelow (F '' univ) := by
    refine ⟨-(‖f‖^2)/2,?_⟩
    rintro _ ⟨x,_,rfl⟩
    unfold F
    nlinarith [re_le_norm (f x), f.le_opNorm x, sq_nonneg (‖x‖-‖f‖)]
  have ct : Continuous F := by unfold F; fun_prop
  obtain ⟨u,_,b⟩ := minimum univ univ_nonempty isClosed_univ F ct bd (by
    intro x _ y _
    let t : 𝕜 := ((1/2 : ℝ) : 𝕜)
    refine ⟨t • (x+y), trivial, ?_⟩
    unfold F t
    rw [norm_smul,norm_ofReal,abs_of_pos (by norm_num : (0:ℝ)<1/2),
      map_smul,map_add,smul_eq_mul,re_ofReal_mul,map_add]
    linarith [parallelogram_law_with_norm 𝕜 x y])
  have realPart (x : H) : re (f x) = re ⟪u,x⟫_𝕜 := by
    have quad (t : ℝ) : 0 ≤ (‖x‖^2/2)*(t*t) + (re ⟪u,x⟫_𝕜 - re (f x))*t + 0 := by
      have a := b (u + (t : 𝕜) • x) trivial
      unfold F at a
      rw [@norm_add_sq 𝕜 H _ _ _ u _,inner_smul_right,re_ofReal_mul,norm_smul,
        norm_ofReal,mul_pow, sq_abs,map_add,map_smul,smul_eq_mul,
        map_add,re_ofReal_mul] at a
      linarith
    have a := discrim_le_zero quad
    unfold discrim at a
    nlinarith
  have rep (x : H) : f x = ⟪u,x⟫_𝕜 := by
    apply RCLike.ext (realPart x)
    have a := realPart ((RCLike.I : 𝕜) • x)
    rwa [map_smul,smul_eq_mul,inner_smul_right,I_mul_re,I_mul_re,neg_inj] at a
  exact ⟨u,rep,fun v => unique f u v rep⟩

end Arche.Lessons.MeasureTheory.Riesz
