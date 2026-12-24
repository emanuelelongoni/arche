import Arche.Lessons.Polytopes.DehnLocal
import Arche.Lessons.Polytopes.Shared2

/-! Step 3 of geo.polytopes.dehn.proof. The sum of length times `f(angle)` over the edges of `P` is
an integral over the points of all edges. At each point the angles of the parts are added. -/

open Set Module MeasureTheory Measure Real
namespace Arche.Lessons.Polytopes.DehnInvariant
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 DehnAngle DehnLocal

variable {P : Set Space}

/-- The angle between the faces of `P` at the edge `e`: the angle that `P` fills at the inner points
of `e`. It is the same at all of them. -/
noncomputable def edgeAngle (P e : Set Space) : ℝ :=
  angle P (Classical.epsilon fun x => x ∈ innerPart P e)

open Classical in
/-- The edges of `P`. -/
noncomputable def edges (P : Set Space) : Finset (Set Space) := (faceSet P).filter fun e => dim e = 1

/-- The sum `D(P)` of length times `f(angle)` over the edges. -/
noncomputable def D (f : ℝ →ₗ[ℚ] ℚ) (P : Set Space) : ℝ :=
  ∑ e ∈ edges P, Metric.diam e * (f (edgeAngle P e) : ℝ)

lemma mem_edges (h : IsPolytope P) {e : Set Space} : e ∈ edges P ↔ IsFace P e ∧ dim e = 1 := by
  rw [edges, Finset.mem_filter, mem_faceSet h]

/-- The angle is the same at all points of the inner part of a face. -/
lemma angle_const (h : IsPolytope P) {F : Set Space} (hF : IsFace P F) {x y : Space}
    (hx : x ∈ innerPart P F) (hy : y ∈ innerPart P F) : angle P x = angle P y := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  have xP := hF.subset hx.1
  have yP := hF.subset hy.1
  have e1 := (mem_innerPart_iff hF xP).mp hx
  have e2 := (mem_innerPart_iff hF yP).mp hy
  have : tight a b x = tight a b y := Subset.antisymm (e1 ▸ hy.1 : y ∈ wall a b _).2
    (e2 ▸ hx.1 : x ∈ wall a b _).2
  rw [angle_eq (local_angle xP), angle_eq (local_angle yP), this]

lemma edgeAngle_eq (h : IsPolytope P) {e : Set Space} (he : IsFace P e) {x : Space}
    (hx : x ∈ innerPart P e) : edgeAngle P e = angle P x :=
  angle_const h he (Classical.epsilon_spec (p := fun x => x ∈ innerPart P e) ⟨x, hx⟩) hx

/-- At an inner point of a face of dimension at least `2` the angle contributes `0`. -/
lemma flat (h : IsPolytope P) {F : Set Space} (hF : IsFace P F) (two : 2 ≤ dim F) {x : Space}
    (hx : x ∈ innerPart P F) {f : ℝ →ₗ[ℚ] ℚ} (zero : f π = 0) : f (angle P x) = 0 := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  have xP := hF.subset hx.1
  rw [(mem_innerPart_iff hF xP).mp hx, dim, span_wall xP] at two
  rw [angle_eq (local_angle xP)]
  exact frac_flat _ two f zero

lemma eq_of_dim (h : IsPolytope P) {F K : Set Space} (hF : IsFace P F) (hK : IsFace P K)
    (sub : F ⊆ K) (d : dim F = dim K) : F = K := by
  obtain ⟨v, hv⟩ := hF.1
  refine Subset.antisymm sub fun y hy => mem_of_span h hF hv (hK.subset hy) ?_
  rw [Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ sub) d]
  exact vsub_mem_vectorSpan ℝ hy (sub hv)

lemma edge_segment (h : IsPolytope P) {e : Set Space} (he : IsFace P e) (one : dim e = 1) :
    ∃ v ∈ P.extremePoints ℝ, ∃ w ∈ P.extremePoints ℝ, w ≠ v ∧ e = segment ℝ v w := by
  obtain ⟨v, hv, -⟩ := highest (face_polytope h he) he.1 0
  rw [face_vertices he] at hv
  exact ⟨v, hv.1, edge_ends h hv.1 ⟨he, one, hv.2⟩⟩

lemma length (v w : Space) : μH[1] (segment ℝ v w) = ENNReal.ofReal (Metric.diam (segment ℝ v w)) := by
  have : Metric.diam (segment ℝ v w) = dist v w := by
    rw [← convexHull_pair, convexHull_diam, Metric.diam_pair]
  rw [hausdorffMeasure_segment, this, edist_dist]

/-- Step 3. The sum over the edges as an integral over their points. All but the finitely many
vertices are inner points of a face of dimension at least `1`. -/
lemma integral (h : IsPolytope P) {f : ℝ →ₗ[ℚ] ℚ} (zero : f π = 0) :
    Integrable (fun x => (f (angle P x) : ℝ)) (μH[1] : Measure Space) ∧
      ∫ x, (f (angle P x) : ℝ) ∂(μH[1] : Measure Space) = D f P := by
  classical
  let J : Space → ℝ := fun x => ∑ e ∈ edges P, e.indicator (fun _ => (f (edgeAngle P e) : ℝ)) x
  have fin (e) (he : e ∈ edges P) : (μH[1] : Measure Space) e ≠ ⊤ ∧
      (μH[1] : Measure Space).real e = Metric.diam e := by
    obtain ⟨hF, one⟩ := (mem_edges h).mp he
    obtain ⟨v, -, w, -, -, rfl⟩ := edge_segment h hF one
    rw [Measure.real, length]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal Metric.diam_nonneg⟩
  have meas (e) (he : e ∈ edges P) : MeasurableSet e :=
    (closed (face_polytope h ((mem_edges h).mp he).1)).measurableSet
  have int (e) (he : e ∈ edges P) : Integrable (e.indicator fun _ => (f (edgeAngle P e) : ℝ))
      (μH[1] : Measure Space) :=
    (integrable_indicator_iff (meas e he)).mpr (integrableOn_const (fin e he).1)
  have ae : J =ᵐ[(μH[1] : Measure Space)] fun x => (f (angle P x) : ℝ) := by
    have := nullSingletonClass_hausdorff Space one_pos
    have null : (μH[1] : Measure Space) (P.extremePoints ℝ) = 0 :=
      ((twoDescriptions P).2 h).1.measure_zero _
    filter_upwards [compl_mem_ae_iff.mpr null] with x hx
    by_cases xP : x ∈ P
    · obtain ⟨m, a, b, eq⟩ := walls h
      obtain ⟨F, ⟨hF, hi⟩, -⟩ := (faces h a b eq).2.2.1 x xP
      rcases Nat.lt_or_ge (dim F) 2 with small | two
      · have one : dim F = 1 := by
          by_contra n
          obtain ⟨v, hv, e⟩ := (face_dim_zero h F).mp ⟨hF, by omega⟩
          have m := hi.1
          rw [e] at m
          exact hx ((show x = v from m) ▸ hv)
        -- `x` is an inner point of the edge `F` and lies on no other edge
        have mF : F ∈ edges P := (mem_edges h).mpr ⟨hF, one⟩
        simp only [J]
        rw [Finset.sum_eq_single_of_mem F mF fun e he ne => indicator_of_notMem (fun xe => ne ?_) _,
          indicator_of_mem hi.1, edgeAngle_eq h hF hi]
        obtain ⟨he, d⟩ := (mem_edges h).mp he
        exact (eq_of_dim h hF he (sub_of_inner h hF he hi xe) (one.trans d.symm)).symm
      · rw [flat h hF two hi zero, Rat.cast_zero]
        refine Finset.sum_eq_zero fun e he => indicator_of_notMem (fun xe => ?_) _
        obtain ⟨he, d⟩ := (mem_edges h).mp he
        have := dim_mono (sub_of_inner h hF he hi xe)
        omega
    · rw [angle_eq (outside h xP), map_zero, Rat.cast_zero]
      exact Finset.sum_eq_zero fun e he =>
        indicator_of_notMem (fun xe => xP (((mem_edges h).mp he).1.subset xe)) _
  refine ⟨(integrable_finsetSum _ int).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_finsetSum _ int]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [integral_indicator_const _ (meas e he), (fin e he).2, smul_eq_mul]

/-- Step 3. If a polytope is the union of polytopes without common inner points, then `D` is the sum
of the values of `D`. -/
theorem additive (h : IsPolytope P) {k : ℕ} {Q : Fin k → Set Space} (hQ : ∀ i, IsPolytope (Q i))
    (union : P = ⋃ i, Q i) (dis : ∀ i j, i ≠ j → interior (Q i) ∩ interior (Q j) = ∅)
    {f : ℝ →ₗ[ℚ] ℚ} (zero : f π = 0) : D f P = ∑ i, D f (Q i) := by
  rw [← (integral h zero).2, Finset.sum_congr rfl fun i _ => (integral (hQ i) zero).2.symm,
    ← integral_finsetSum _ fun i _ => (integral (hQ i) zero).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (f (angle P x) : ℝ) = ∑ i, (f (angle (Q i) x) : ℝ)
  rw [union, angle_sum hQ dis x, _root_.map_sum, Rat.cast_sum]

/-- Step 4. Congruent polytopes have the same `D`. -/
lemma congruent (h : IsPolytope P) (g : Space ≃ᵢ Space) (h' : IsPolytope (g '' P))
    {f : ℝ →ₗ[ℚ] ℚ} (zero : f π = 0) : D f (g '' P) = D f P := by
  rw [← (integral h' zero).2, ← (integral h zero).2,
    ← (g.measurePreserving_hausdorffMeasure 1).integral_comp g.toHomeomorph.measurableEmbedding]
  simp only [angle_image]

end Arche.Lessons.Polytopes.DehnInvariant
