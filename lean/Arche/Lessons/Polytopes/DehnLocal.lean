import Arche.Lessons.Polytopes.DehnAngle

/-! The angle that a polytope fills at a point: `2π` times its part of all small balls around the
point. At an inner point of an edge this is the angle between the two faces, by the file DehnAngle.
At an inner point of a face it is `π`, and at an inner point of the polytope `2π`. -/

open Set Module MeasureTheory Real Filter Topology Pointwise
namespace Arche.Lessons.Polytopes.DehnLocal
open Shared TwoDescriptions Walls Faces DehnAngle

/-- The polytope `P` fills the part `α / 2π` of each small ball around `x`. -/
def HasAngle (P : Set Space) (x : Space) (α : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), volume.real (P ∩ Metric.ball x r) = α / (2 * π) * volume.real (Metric.ball x r)

/-- The angle that `P` fills at `x`. -/
noncomputable def angle (P : Set Space) (x : Space) : ℝ :=
  2 * π * limUnder (𝓝[>] (0:ℝ)) fun r =>
    volume.real (P ∩ Metric.ball x r) / volume.real (Metric.ball x r)

lemma ball_pos (x : Space) {r : ℝ} (hr : 0 < r) : 0 < volume.real (Metric.ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

lemma angle_eq {P : Set Space} {x : Space} {α : ℝ} (h : HasAngle P x α) : angle P x = α := by
  have : Tendsto (fun r => volume.real (P ∩ Metric.ball x r) / volume.real (Metric.ball x r))
      (𝓝[>] (0:ℝ)) (𝓝 (α / (2 * π))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with r hr pos
    rw [hr, mul_div_cancel_right₀ _ (ball_pos x pos).ne']
  rw [angle, this.limUnder_eq]
  have := pi_pos
  field_simp

section Cone
variable {ι : Type*} {a : ι → Space →ₗ[ℝ] ℝ}

/-- The directions allowed by the inequalities in `I`. -/
def cone (a : ι → Space →ₗ[ℝ] ℝ) (I : Set ι) : Set Space := {v | ∀ i ∈ I, a i v ≤ 0}

lemma cone_closed (I : Set ι) : IsClosed (cone a I) := by
  have : cone a I = ⋂ i ∈ I, {v | a i v ≤ 0} := by ext; simp [cone]
  rw [this]
  exact isClosed_biInter fun i _ =>
    isClosed_le (a i).continuous_of_finiteDimensional continuous_const

/-- Near `x` a polyhedron is the set of the directions allowed at `x`, moved to `x`. -/
lemma local_angle [Finite ι] {b : ι → ℝ} {x : Space} (hx : x ∈ poly a b) :
    HasAngle (poly a b) x (2 * π * frac (cone a (tight a b x))) := by
  have near : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∉ tight a b x, ∀ y ∈ Metric.ball x r, a i y < b i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ tight a b x
    · exact .of_forall fun _ n => (n hi).elim
    · have lt : a i x < b i := lt_of_le_of_ne (hx i) hi
      have op : IsOpen {y | a i y < b i} :=
        isOpen_lt (a i).continuous_of_finiteDimensional continuous_const
      obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.mp op x lt
      filter_upwards [Ioo_mem_nhdsGT pos] with r hr _ y hy
      exact sub (Metric.ball_subset_ball hr.2.le hy)
  filter_upwards [near, self_mem_nhdsWithin] with r hr pos
  have pos : 0 < r := pos
  have scale (K : Set Space) : volume.real (x +ᵥ r • K) = r ^ 3 * volume.real K := by
    rw [Measure.real, measure_vadd, Measure.addHaar_smul_of_nonneg _ pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  have mem (K : Set Space) (y : Space) : y ∈ x +ᵥ r • K ↔ r⁻¹ • (y - x) ∈ K := by
    rw [mem_vadd_set_iff_neg_vadd_mem, mem_smul_set_iff_inv_smul_mem₀ pos.ne', vadd_eq_add,
      neg_add_eq_sub]
  have ball (y : Space) : r⁻¹ • (y - x) ∈ Metric.ball (0 : Space) 1 ↔ y ∈ Metric.ball x r := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_of_nonneg pos.le, mem_ball_iff_norm,
      inv_mul_lt_iff₀ pos, mul_one]
  have e1 : Metric.ball x r = x +ᵥ r • Metric.ball (0 : Space) 1 := by
    ext y
    rw [mem, ball]
  have e2 : poly a b ∩ Metric.ball x r =
      x +ᵥ r • (cone a (tight a b x) ∩ Metric.ball (0 : Space) 1) := by
    ext y
    rw [mem, mem_inter_iff, mem_inter_iff, ball]
    refine and_congr_left fun hy => ?_
    have val (i) (hi : i ∈ tight a b x) : a i (r⁻¹ • (y - x)) ≤ 0 ↔ a i y ≤ b i := by
      rw [map_smul, smul_eq_mul, ← mul_zero r⁻¹, mul_le_mul_iff_right₀ (inv_pos.mpr pos), map_sub,
        show a i x = b i from hi, sub_nonpos]
    constructor
    · exact fun h i hi => (val i hi).mpr (h i)
    · intro h i
      by_cases hi : i ∈ tight a b x
      · exact (val i hi).mp (h i hi)
      · exact (hr i hi y hy).le
  rw [e2, e1, scale, scale, frac]
  have := ball_pos 0 one_pos
  have := pi_pos
  field_simp

lemma frac_univ : frac univ = 1 := by
  rw [frac, univ_inter, div_self (ball_pos 0 one_pos).ne']

lemma plane_null {u : Space →ₗ[ℝ] ℝ} (hu : u ≠ 0) : volume {v | u v = 0} = 0 := by
  have := Measure.addHaar_submodule (volume : Measure Space) (LinearMap.ker u)
    fun e => hu (LinearMap.ker_eq_top.mp e)
  exact this

/-- A half space takes half of the ball, because `v ↦ -v` changes it with the other half. -/
lemma frac_half {u : Space →ₗ[ℝ] ℝ} (hu : u ≠ 0) : frac {v | u v ≤ 0} = 1 / 2 := by
  let B := Metric.ball (0 : Space) 1
  let H : Set Space := {v | u v ≤ 0}
  have mH : MeasurableSet (H ∩ B) :=
    (isClosed_le u.continuous_of_finiteDimensional continuous_const).measurableSet.inter
      measurableSet_ball
  have neg : -(H ∩ B) = {v | 0 ≤ u v} ∩ B := by
    ext v
    simp [H, B]
  have fin (S : Set Space) : volume (S ∩ B) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have sum := measureReal_union_add_inter (μ := volume) (s := H ∩ B) (t := -(H ∩ B)) mH.neg
    (fin H) (by rw [neg]; exact fin _)
  have e1 : H ∩ B ∪ -(H ∩ B) = B := by
    rw [neg, ← union_inter_distrib_right]
    refine inter_eq_right.mpr fun v _ => le_total (u v) 0
  have e2 : volume.real (H ∩ B ∩ -(H ∩ B)) = 0 := by
    rw [neg, Measure.real, measure_mono_null (fun v hv => ?_) (plane_null hu), ENNReal.toReal_zero]
    exact le_antisymm hv.1.1 hv.2.1
  have e3 : volume.real (-(H ∩ B)) = volume.real (H ∩ B) := by
    rw [Measure.real, Measure.measure_neg, Measure.real]
  rw [e1, e2, e3, add_zero] at sum
  have := ball_pos 0 one_pos
  change volume.real (H ∩ B) / volume.real B = 1 / 2
  rw [sum] at this ⊢
  rw [div_eq_div_iff this.ne' two_ne_zero]
  ring

/-- If the walls at a point contain a common plane, then the polyhedron fills there nothing, a half
or the whole of a small ball. So an additive function that is `0` at `π` is `0` at the angle. -/
lemma frac_flat (I : Set ι) (two : 2 ≤ finrank ℝ (dirs a I)) (f : ℝ →ₗ[ℚ] ℚ) (zero : f π = 0) :
    f (2 * π * frac (cone a I)) = 0 := by
  have full : f (2 * π * 1) = 0 := by rw [mul_one, two_mul, map_add, zero, add_zero]
  by_cases top : dirs a I = ⊤
  · have : cone a I = univ := by
      refine eq_univ_of_forall fun v i hi => ?_
      have hv : v ∈ dirs a I := top ▸ Submodule.mem_top
      exact (hv i hi).le
    rw [this, frac_univ, full]
  obtain ⟨u, hu, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr top)
  have eq : dirs a I = LinearMap.ker u := by
    refine Submodule.eq_of_le_of_finrank_le le ?_
    have r := LinearMap.finrank_range_add_finrank_ker u
    have s : 0 < finrank ℝ (LinearMap.range u) := by
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hu), finrank_top, finrank_self]
      exact one_pos
    rw [finrank_euclideanSpace_fin] at r
    omega
  obtain ⟨e, he⟩ := LinearMap.surjective hu 1
  have val (i) (hi : i ∈ I) (v : Space) : a i v = a i e * u v := by
    have : v - u v • e ∈ dirs a I := by
      rw [eq, LinearMap.mem_ker, map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
    have := this i hi
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this, mul_comm]
  have half : f (2 * π * (1 / 2)) = 0 := by
    rw [show 2 * π * (1 / 2) = π by ring, zero]
  by_cases p : ∃ i ∈ I, 0 < a i e <;> by_cases n : ∃ i ∈ I, a i e < 0
  · obtain ⟨i, hi, p⟩ := p
    obtain ⟨j, hj, n⟩ := n
    have sub : cone a I ∩ Metric.ball 0 1 ⊆ {v | u v = 0} := fun v hv => by
      have h1 := hv.1 i hi
      have h2 := hv.1 j hj
      rw [val i hi] at h1
      rw [val j hj] at h2
      exact le_antisymm (by nlinarith) (by nlinarith)
    rw [frac, Measure.real, measure_mono_null sub (plane_null hu), ENNReal.toReal_zero, zero_div,
      mul_zero, map_zero]
  · push Not at n
    obtain ⟨i, hi, p⟩ := p
    have : cone a I = {v | u v ≤ 0} := by
      ext v
      constructor
      · intro h
        have h := h i hi
        rw [val i hi] at h
        exact nonpos_of_mul_nonpos_right h p
      · intro h j hj
        rw [val j hj]
        exact mul_nonpos_of_nonneg_of_nonpos (n j hj) h
    rw [this, frac_half hu, half]
  · push Not at p
    obtain ⟨i, hi, n⟩ := n
    have : cone a I = {v | (-u) v ≤ 0} := by
      ext v
      constructor
      · intro h
        have h := h i hi
        rw [val i hi] at h
        exact neg_nonpos.mpr (nonneg_of_mul_nonpos_right h n)
      · intro h j hj
        rw [val j hj]
        exact mul_nonpos_of_nonpos_of_nonneg (p j hj) (neg_nonpos.mp h)
    rw [this, frac_half (neg_ne_zero.mpr hu), half]
  · push Not at p n
    have : cone a I = univ := by
      refine eq_univ_of_forall fun v i hi => ?_
      rw [val i hi, le_antisymm (p i hi) (n i hi), zero_mul]
    rw [this, frac_univ, full]

end Cone

variable {P : Set Space}

lemma closed (h : IsPolytope P) : IsClosed P := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  exact isClosed_poly a b

lemma outside (h : IsPolytope P) {x : Space} (hx : x ∉ P) : HasAngle P x 0 := by
  obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.mp (closed h).isOpen_compl x hx
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr
  have : P ∩ Metric.ball x r = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    exact sub (Metric.ball_subset_ball hr.2.le hy.2) hy.1
  rw [this, measureReal_empty, zero_div, zero_mul]

lemma hasAngle (h : IsPolytope P) (x : Space) : HasAngle P x (angle P x) := by
  have : ∃ α, HasAngle P x α := by
    by_cases hx : x ∈ P
    · obtain ⟨m, a, b, rfl⟩ := walls h
      exact ⟨_, local_angle hx⟩
    · exact ⟨0, outside h hx⟩
  obtain ⟨α, k⟩ := this
  rwa [angle_eq k]

/-- Congruent polytopes have the same angles. -/
lemma angle_image (g : Space ≃ᵢ Space) (P : Set Space) (x : Space) :
    angle (g '' P) (g x) = angle P x := by
  have vol (S : Set Space) : volume.real (g '' S) = volume.real S := by
    rw [Measure.real, Measure.real, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      g.isometry.euclideanHausdorffMeasure_image]
  rw [angle, angle]
  congr 2
  ext r
  rw [← g.image_ball, ← image_inter g.injective, vol, vol]

/-- If polytopes without common inner points form a polytope, then the angles at each point have as
their sum the angle of the whole. -/
lemma angle_sum {k : ℕ} {Q : Fin k → Set Space} (hQ : ∀ i, IsPolytope (Q i))
    (dis : ∀ i j, i ≠ j → interior (Q i) ∩ interior (Q j) = ∅) (x : Space) :
    angle (⋃ i, Q i) x = ∑ i, angle (Q i) x := by
  refine angle_eq ?_
  have all := eventually_all.mpr fun i => hasAngle (hQ i) x
  filter_upwards [all] with r hr
  have cv (i) : Convex ℝ (Q i) := by
    obtain ⟨S, -, e⟩ := hQ i
    rw [e]
    exact convex_convexHull ℝ S
  have null : Pairwise (Function.onFun (AEDisjoint volume) fun i => Q i ∩ Metric.ball x r) := by
    intro i j ne
    refine measure_mono_null (t := frontier (Q i) ∪ frontier (Q j)) (fun y hy => ?_)
      (measure_union_null ((cv i).addHaar_frontier volume) ((cv j).addHaar_frontier volume))
    by_contra no
    have h1 : y ∈ interior (Q i) := by
      by_contra n
      exact no (.inl ⟨subset_closure hy.1.1, n⟩)
    have h2 : y ∈ interior (Q j) := by
      by_contra n
      exact no (.inr ⟨subset_closure hy.2.1, n⟩)
    exact (dis i j ne).subset ⟨h1, h2⟩
  rw [iUnion_inter, Measure.real, measure_iUnion₀ null fun i =>
    ((closed (hQ i)).measurableSet.inter measurableSet_ball).nullMeasurableSet, tsum_fintype,
    ENNReal.toReal_sum fun i _ => ((measure_mono inter_subset_right).trans_lt
      measure_ball_lt_top).ne, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hr i

end Arche.Lessons.Polytopes.DehnLocal
