import Mathlib

open Set Filter Topology
namespace Arche.Lessons.ContinuousFunctions.Uniform

variable {a b : ℝ} {f : ℝ → ℝ}

/-- ana.cont.uniform.proof-by-sequences -/
theorem sequences (_hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := by
  rw [Metric.uniformContinuousOn_iff]
  by_contra! h
  obtain ⟨ε,he,H⟩ := h
  -- Step 1. The pairs are indexed from 1.
  choose x hx y hy near far using fun n : ℕ =>
    H (1 / ((n : ℝ)+1)) (by positivity)
  -- Step 2. Both subsequences approach the same point.
  obtain ⟨p,hp,k,hk,L⟩ := isCompact_Icc.tendsto_subseq hx
  have D : Tendsto (fun n => dist (y (k n)) (x (k n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop)
      (fun _ => dist_nonneg) (fun n => ?_)
    rw [dist_comm]
    exact (near (k n)).le
  have R : Tendsto (y ∘ k) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have bound := D.add (tendsto_iff_dist_tendsto_zero.mp L)
    rw [zero_add] at bound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
      (fun _ => dist_nonneg) (fun n => dist_triangle _ (x (k n)) _)
  have A := (hf p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨L,Eventually.of_forall fun n => hx (k n)⟩)
  have B := (hf p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨R,Eventually.of_forall fun n => hy (k n)⟩)
  have lim := A.dist B
  rw [dist_self] at lim
  exact he.not_ge (ge_of_tendsto lim (Eventually.of_forall fun n => far (k n)))

/-- ana.cont.uniform.proof-by-coverings -/
theorem coverings (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  -- Step 1. Halve the radii obtained from continuity.
  have localBound (x : Icc a b) : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc a b,
      dist y x.val < 2*d → dist (f y) (f x.val) < ε/2 := by
    obtain ⟨r,hr,H⟩ := Metric.continuousWithinAt_iff.mp
      (hf x x.property) (ε/2) (by positivity)
    exact ⟨r/2,by positivity,fun _ hy h => H hy (by linarith)⟩
  choose d hd H using localBound
  -- Step 2. Use the smallest radius of a finite subcover.
  let U := fun x : Icc a b => Metric.ball x.val (d x)
  have cover : Icc a b ⊆ ⋃ x, U x := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hd _)⟩
  obtain ⟨t,ht⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (ht (left_mem_Icc.mpr hab))
  obtain ⟨j,_,hj⟩ := t.exists_min_image d ⟨i,hi⟩
  refine ⟨d j,hd j,?_⟩
  intro y hy z hz h
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (ht hy)
  change dist y x.val < d x at hxy
  have hzx : dist z x.val < 2*d x := by
    rw [dist_comm] at h
    linarith [dist_triangle z y x.val,hj x hx]
  have A := H x y hy (by linarith [hd x])
  have B := H x z hz hzx
  rw [dist_comm] at B
  linarith [dist_triangle (f y) (f x.val) (f z)]

/-- ana.cont.false-uniform-open.witness, the explicit pairs. -/
theorem pairs (n : ℕ) (hn : 1 ≤ n) :
    let x := 1 / (n : ℝ)
    let y := 1 / ((n : ℝ)+1)
    x ∈ Ioc (0 : ℝ) 1 ∧ y ∈ Ioc (0 : ℝ) 1 ∧
    |x-y| = 1 / ((n : ℝ)*(n+1)) ∧ |x-y| < 1 / (n : ℝ) ∧ |1/x-1/y| = 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith
  dsimp
  have eq : 1 / (n : ℝ) - 1 / ((n : ℝ)+1) = 1 / ((n : ℝ)*(n+1)) := by
    field_simp
    ring
  rw [eq,abs_of_pos (by positivity : 0 < 1 / ((n : ℝ)*(n+1)))]
  refine ⟨⟨by positivity, (div_le_iff₀ pos).mpr (by linarith)⟩,
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩,rfl,
    one_div_lt_one_div_of_lt pos (by nlinarith),?_⟩
  simp

/-- ana.cont.false-uniform-open.witness -/
theorem reciprocal : ContinuousOn (fun x : ℝ => 1/x) (Ioc 0 1) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1/x) (Ioc 0 1) := by
  refine ⟨continuousOn_const.div continuousOn_id (fun _ h => h.1.ne'),?_⟩
  intro hu
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp hu 1 one_pos
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hd))).exists
  obtain ⟨hx,hy,_,h,e⟩ := pairs n hn
  simp only [Real.dist_eq] at H
  exact (H _ hx _ hy (h.trans lt)).ne e

/-- ana.cont.false-uniform-open.witness, the closing remark for continuous functions. -/
theorem endpoint (hf : ContinuousOn f (Ioc 0 1)) :
    UniformContinuousOn f (Ioc 0 1) ↔ ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  constructor
  · intro hu
    apply cauchy_iff_exists_le_nhds.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε he
    obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
    refine ⟨f '' Ioc 0 (min 1 (d/2)), image_mem_map (Ioc_mem_nhdsGT (by positivity)),?_⟩
    rintro _ ⟨x,⟨hx,h⟩,rfl⟩ _ ⟨y,⟨hy,k⟩,rfl⟩
    simp only [le_min_iff] at h k
    apply H x ⟨hx,h.1⟩ y ⟨hy,k.1⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · rintro ⟨L,hL⟩
    let g := fun x : ℝ => if x = 0 then L else f x
    have eq : EqOn g f (Ioc 0 1) := fun _ h => ite_eq_right h.1.ne'
    have cg : ContinuousOn g (Icc 0 1) := by
      intro x hx
      rcases hx.1.eq_or_lt with e|h
      · subst x
        rw [← insert_left_Ioc one_pos.le]
        apply ContinuousWithinAt.insert
        change Tendsto g _ (𝓝 (g 0))
        rw [nhdsWithin_Ioc_eq_nhdsGT one_pos,show g 0 = L from ite_eq_left rfl]
        exact hL.congr' (eventually_mem_nhdsWithin.mono fun y hy =>
          (ite_eq_right (show y ≠ 0 from ne_of_gt hy)).symm)
      · apply ((hf x ⟨h,hx.2⟩).congr eq (eq ⟨h,hx.2⟩)).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (lt_mem_nhds h)] with y hy hpos using ⟨hpos,hy.2⟩
    exact ((coverings one_pos.le cg).mono Ioc_subset_Icc_self).congr eq

/-- ana.cont.false-uniform-open.witness, including the continuous case of the remark. -/
theorem witness :
    (ContinuousOn (fun x : ℝ => 1/x) (Ioc 0 1) ∧
      ¬ UniformContinuousOn (fun x : ℝ => 1/x) (Ioc 0 1)) ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Ioc 0 1) →
      (UniformContinuousOn g (Ioc 0 1) ↔ ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L)) :=
  ⟨reciprocal,fun _ hg => endpoint hg⟩

end Arche.Lessons.ContinuousFunctions.Uniform
