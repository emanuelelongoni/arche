import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.Projection
private theorem minimum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (C : Set E) (ne : C.Nonempty) (cl : IsClosed C) (F : E → ℝ)
    (ct : Continuous F) (bd : BddBelow (F '' C))
    (mid : ∀ x ∈ C, ∀ y ∈ C, ∃ z ∈ C, ‖x-y‖^2 ≤ 2*(F x + F y - 2*F z)) :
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
      (show 0 < ε^2/4 by positivity)))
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

section ConvexCase
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem midpointBound (C : Set E) (cv : Convex ℝ C) (x : E)
    (y : E) (hy : y ∈ C) (z : E) (hz : z ∈ C) :
    ∃ w ∈ C, ‖y-z‖^2 = 2*‖x-y‖^2 + 2*‖x-z‖^2 - 4*‖x-w‖^2 := by
  let w := (1/2 : ℝ) • y + (1/2 : ℝ) • z
  refine ⟨w,cv hy hz (by norm_num) (by norm_num) (by norm_num),?_⟩
  have a := parallelogram_law_with_norm ℝ (x-y) (x-z)
  rw [show x-y+(x-z) = (2 : ℝ) • (x-w) by unfold w; module,
    show x-y-(x-z) = -(y-z) by abel,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  linarith

/-- ana.measure.projection.proof (a). Minimize squared distance by midpoint control. -/
theorem nearest (C : Set E) (ne : C.Nonempty) (cl : IsClosed C) (cv : Convex ℝ C) (x : E) :
    ∃! c, c ∈ C ∧ ∀ y ∈ C, ‖x-c‖ ≤ ‖x-y‖ := by
  let F (z : E) := ‖x-z‖^2
  have bd : BddBelow (F '' C) := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact sq_nonneg _
  obtain ⟨c,hc,b⟩ := minimum C ne cl F (by unfold F; fun_prop) bd (by
    intro y hy z hz
    obtain ⟨w,hw,h⟩ := midpointBound C cv x y hy z hz
    refine ⟨w,hw,?_⟩
    unfold F
    linarith)
  unfold F at b
  refine ⟨c,⟨hc,fun y hy => by nlinarith [b y hy,norm_nonneg (x-y)]⟩,?_⟩
  rintro y ⟨hy,h⟩
  obtain ⟨w,hw,a⟩ := midpointBound C cv x y hy c hc
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [b w hw,h w hw,norm_nonneg (x-y)]
end ConvexCase

/-- ana.measure.projection.proof (b). Test the nearest point in each unit direction. -/
theorem decomposition (M : Submodule 𝕜 H) (cl : IsClosed (M : Set H)) (x : H) :
    ∃! p : H × H, p.1 ∈ M ∧ p.2 ∈ Mᗮ ∧ x = p.1 + p.2 := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  obtain ⟨m,⟨hm,b⟩,_⟩ := nearest (M : Set H) ⟨0,M.zero_mem⟩ cl
    (M.restrictScalars ℝ).convex x
  let n := x-m
  have unit (u : H) (hu : u ∈ M) (h : ‖u‖ = 1) : ⟪u,n⟫_𝕜 = 0 := by
    let a := ⟪u,n⟫_𝕜
    have le : ‖n‖ ≤ ‖n - a • u‖ := by
      unfold n
      rw [sub_sub]
      exact b _ (M.add_mem hm (M.smul_mem a hu))
    have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [@norm_sub_sq 𝕜 H _ _ _ n (a • u),inner_smul_right, ← inner_conj_symm, norm_smul,h,mul_one] at sq
    change ‖n‖^2 ≤ ‖n‖^2 - 2*re (a*conj a) + ‖a‖^2 at sq
    rw [mul_conj, ← ofReal_pow,ofReal_re] at sq
    exact norm_eq_zero.mp (by nlinarith : ‖a‖ = 0)
  have hn : n ∈ Mᗮ := by
    intro u hu
    by_cases h : u = 0
    · simp [h]
    have a := unit ((‖u‖ : 𝕜)⁻¹ • u) (M.smul_mem _ hu)
      (by simp [norm_smul,h])
    simpa [inner_smul_left,h] using a
  refine ⟨(m,n),⟨hm,hn,by change x = m + (x-m); abel⟩,?_⟩
  rintro ⟨y,z⟩ ⟨hy,hz,e⟩
  change x = y+z at e
  have eq : y-m = n-z := by unfold n; rw [e]; abel
  have perp : y-m ∈ Mᗮ := eq.symm ▸ Mᗮ.sub_mem hn hz
  have same := sub_eq_zero.mp (inner_self_eq_zero.mp (perp _ (M.sub_mem hy hm)))
  exact Prod.ext same (by change z = x-m; rw [e,same]; abel)

end Arche.Lessons.MeasureTheory.Projection
