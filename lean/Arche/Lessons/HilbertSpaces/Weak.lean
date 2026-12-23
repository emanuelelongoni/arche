import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.Weak

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem diagonal {E : Type*} [MetricSpace E] (a : ℕ → ℕ → E)
    (h : ∀ i (f : ℕ → ℕ), ∃ g : ℕ → ℕ, StrictMono g ∧ CauchySeq (a i ∘ f ∘ g)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ i, CauchySeq (a i ∘ d) := by
  choose g hg hc using h
  let f : ℕ → ℕ → ℕ := Nat.rec id (fun i r => r ∘ g i r)
  have mono : ∀ i, StrictMono (f i) := by
    intro i
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hg i _)
  have tail : ∀ i j, i ≤ j → ∀ k, ∃ l ≥ k, f j k = f i l := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun k => ⟨k,le_rfl,rfl⟩
    | succ j _ ih =>
      intro k
      obtain ⟨l,hl,e⟩ := ih (g j (f j) k)
      exact ⟨l, ((hg j _).id_le k).trans hl, e⟩
  refine ⟨fun n => f n n, ?_, fun i => Metric.cauchySeq_iff.mpr ?_⟩
  · intro i j hij
    obtain ⟨l,hl,e⟩ := tail i j hij.le j
    exact ((mono i) (hij.trans_le hl)).trans_eq e.symm
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc i (f i)) ε hε
    refine ⟨max (i+1) N, fun m hm n hn => ?_⟩
    obtain ⟨p,hp,ep⟩ := tail (i+1) m (le_of_max_le_left hm) m
    obtain ⟨q,hq,eq⟩ := tail (i+1) n (le_of_max_le_left hn) n
    change dist (a i (f m m)) (a i (f n n)) < ε
    rw [ep,eq]
    exact hN p ((le_of_max_le_right hm).trans hp) q ((le_of_max_le_right hn).trans hq)

private theorem approxCauchy {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (h : ∀ δ : ℝ, 0 < δ → ∃ v : ℕ → E, CauchySeq v ∧ ∀ n, ‖u n - v n‖ ≤ δ) :
    CauchySeq u := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨v,hv,b⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv (ε/4) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have t := dist_triangle (u m) (v m) (u n)
  have s := dist_triangle (v m) (v n) (u n)
  rw [dist_comm (v n),dist_eq_norm_sub (u n)] at s
  rw [dist_eq_norm_sub (u m) (v m)] at t
  linarith [b m,b n,hN m hm n hn]

/-- ana.hilbert.weak.proof. Diagonal extraction, closed span, Riesz representation. -/
theorem weak [CompleteSpace H] (u : ℕ → H) (c : ℝ) (b : ∀ n, ‖u n‖ ≤ c) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ x : H,
      ∀ y : H, Tendsto (fun n => ⟪y,u (d n)⟫_𝕜) atTop (𝓝 ⟪y,x⟫_𝕜) := by
  have c0 := (norm_nonneg _).trans (b 0)
  obtain ⟨d,hd,h⟩ := diagonal (fun i n => ⟪u n,u i⟫_𝕜) (by
    intro i f
    obtain ⟨z,_,g,hg,hz⟩ := (isCompact_closedBall (0 : 𝕜) (c*‖u i‖)).tendsto_subseq
      (x := fun n => ⟪u (f n),u i⟫_𝕜) (fun n => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)))
    exact ⟨g,hg,hz.cauchySeq⟩)
  let L := span 𝕜 (Set.range u)
  let M := L.topologicalClosure
  let a := fun (y : H) (n : ℕ) => ⟪u (d n),y⟫_𝕜
  have hs : ∀ y ∈ L, CauchySeq (a y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
    | zero => simp [a, cauchySeq_const]
    | add x y _ _ hx hy => simpa [a,inner_add_right] using (cauchySeq_tendsto_of_complete hx).choose_spec.add (cauchySeq_tendsto_of_complete hy).choose_spec |>.cauchySeq
    | smul r x _ hx => simpa [a,inner_smul_right] using ((cauchySeq_tendsto_of_complete hx).choose_spec.const_mul r).cauchySeq
  have hm : ∀ y ∈ M, CauchySeq (a y) := by
    intro y hy
    apply approxCauchy
    intro δ hδ
    obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp (show y ∈ closure (L : Set H) from hy)
      (δ/(c+1)) (by positivity)
    rw [dist_eq_norm_sub,lt_div_iff₀ (by positivity)] at hz'
    refine ⟨a z,hs z hz,fun n => ?_⟩
    simp only [a,← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans
    nlinarith [mul_le_mul_of_nonneg_right (b (d n)) (norm_nonneg (y-z)), norm_nonneg (y-z)]
  have allY (y : H) : CauchySeq (a y) := by
    have e : a y = a (M.starProjection y) := by
      funext n
      apply sub_eq_zero.mp
      simp only [a,← inner_sub_right]
      exact (M.mem_orthogonal _).mp (M.sub_starProjection_mem_orthogonal y) _
        (L.le_topologicalClosure (subset_span (Set.mem_range_self _)))
    rw [e]
    exact hm _ (M.orthogonalProjectionOnto y).property
  choose l hl using fun y => cauchySeq_tendsto_of_complete (allY y)
  let F : H →ₗ[𝕜] 𝕜 :=
    { toFun := l
      map_add' := fun x y => tendsto_nhds_unique (hl _) (by
        simpa [a,inner_add_right] using (hl x).add (hl y))
      map_smul' := fun r x => tendsto_nhds_unique (hl _) (by
        simpa [a,inner_smul_right] using (hl x).const_mul r) }
  have bound (y : H) : ‖F y‖ ≤ c * ‖y‖ :=
    le_of_tendsto (hl y).norm (Eventually.of_forall fun n =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)))
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual 𝕜 H).surjective (F.mkContinuous c bound)
  refine ⟨d,hd,x,fun y => ?_⟩
  have e : ⟪x,y⟫_𝕜 = l y := DFunLike.congr_fun hx y
  have t := (continuous_star.tendsto _).comp (hl y)
  simpa [Function.comp_def,a,← e,← starRingEnd_apply] using t

end Arche.Lessons.HilbertSpaces.Weak
