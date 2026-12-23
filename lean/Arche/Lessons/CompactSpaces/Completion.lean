import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.Completion
noncomputable section
universe u
variable (X : Type u) [MetricSpace X]

def HasCompletion : Prop :=
  ∃ (Y : Type u) (_ : MetricSpace Y), CompleteSpace Y ∧ ∃ i : X → Y, Isometry i ∧ DenseRange i

structure Row where
  seq : ℕ → X
  cauchy : CauchySeq seq

variable {X}
private theorem realLimit (a b : Row X) :
    ∃ r, Tendsto (fun n => dist (a.seq n) (b.seq n)) atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp a.cauchy _ (half_pos he)
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp b.cauchy _ (half_pos he)
  refine ⟨max N M, fun m hm n hn => (dist_dist_dist_le _ _ _ _).trans_lt ?_⟩
  rw [← add_halves ε]
  exact add_lt_add (hN m (by omega) n (by omega)) (hM m (by omega) n (by omega))

private def d (a b : Row X) := (realLimit a b).choose

private theorem limD (a b : Row X) :
    Tendsto (fun n => dist (a.seq n) (b.seq n)) atTop (𝓝 (d a b)) :=
  (realLimit a b).choose_spec

instance : PseudoMetricSpace (Row X) where
  dist := d
  dist_self a := tendsto_nhds_unique (limD a a) (by simp)
  dist_comm a b := tendsto_nhds_unique (limD a b) (by simpa only [dist_comm] using limD b a)
  dist_triangle a b c := le_of_tendsto_of_tendsto (limD a c) ((limD a b).add (limD b c))
    (Eventually.of_forall fun _ => dist_triangle _ _ _)

open SeparationQuotient
private theorem eqClass (a b : Row X) : mk a = mk b ↔
    Tendsto (fun n => dist (a.seq n) (b.seq n)) atTop (𝓝 0) := by
  rw [← dist_eq_zero, dist_mk]
  exact ⟨fun h => by rw [← h]; exact limD a b, tendsto_nhds_unique (limD a b)⟩

private def point (x : X) : SeparationQuotient (Row X) :=
  mk ⟨fun _ => x, cauchySeq_const _⟩

private theorem iso : Isometry (point (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  unfold point
  rw [dist_mk]
  exact tendsto_nhds_unique (limD ⟨fun _ => x,cauchySeq_const _⟩
    ⟨fun _ => y,cauchySeq_const _⟩) tendsto_const_nhds

private theorem approx (a : Row X) : Tendsto (point ∘ a.seq) atTop (𝓝 (mk a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp a.cauchy _ (half_pos he)
  filter_upwards [eventually_ge_atTop N] with m hm
  simp only [Function.comp_apply, point, dist_mk]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply le_of_tendsto (limD ⟨fun _ => a.seq m,cauchySeq_const _⟩ a)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN m hm n hn).le

/-- top.compact.completion.proof-by-cauchy-sequences. Separate the limit pseudometric. -/
theorem bySequences (X : Type u) [MetricSpace X] : HasCompletion X := by
  have dense : DenseRange (point (X := X)) := by
    intro y
    obtain ⟨a,rfl⟩ := surjective_mk y
    exact mem_closure_of_tendsto (approx a) (Eventually.of_forall fun n => ⟨a.seq n,rfl⟩)
  refine ⟨SeparationQuotient (Row X),inferInstance,?_,point,iso,dense⟩
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose x hx using fun n => Metric.denseRange_iff.mp dense (u n)
    (1 / ((n : ℝ) + 1)) (by positivity)
  have near : Tendsto (fun n => dist (u n) (point (x n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hx n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have ep : 0 < ε / 3 := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu _ ep
    obtain ⟨M,hM⟩ := eventually_atTop.1 (near.eventually (gt_mem_nhds ep))
    refine ⟨max N M, fun m hm n hn => ?_⟩
    rw [← iso.dist_eq]
    apply lt_of_le_of_lt (dist_triangle4 _ (u m) (u n) _)
    rw [dist_comm _ (u m)]
    linarith [hM m (by omega), hM n (by omega), hN m (by omega) n (by omega)]
  refine ⟨mk (⟨x,hc⟩ : Row X), tendsto_of_tendsto_of_dist (approx ⟨x,hc⟩) ?_⟩
  simpa only [Function.comp_apply,dist_comm] using near

open BoundedContinuousFunction

-- The domain is discrete so that every bounded function is admitted.
private theorem boundedComplete (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    CompleteSpace (A →ᵇ ℝ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have coord (y : A) : CauchySeq (fun n => u n y) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    exact ⟨N,fun m hm n hn => (dist_coe_le_dist y).trans_lt (hN m hm n hn)⟩
  choose f hf using fun y => cauchySeq_tendsto_of_complete (coord y)
  have uniform (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ y, dist (u n y) (f y) ≤ ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N,fun n hn y => ?_⟩
    apply le_of_tendsto ((tendsto_const_nhds (x := u n y)).dist (hf y))
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (dist_coe_le_dist y).trans (hN n hn m hm).le
  obtain ⟨N,hN⟩ := uniform 1 one_pos
  obtain ⟨C,hC⟩ := (u N).bounded
  have bound (y z : A) : dist (f y) (f z) ≤ C + 2 := by
    apply le_trans (dist_triangle4 _ (u N y) (u N z) _)
    rw [dist_comm (f y)]
    linarith [hN N le_rfl y,hN N le_rfl z,hC y z]
  refine ⟨mkOfDiscrete f _ bound,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨M,hM⟩ := uniform _ (half_pos he)
  filter_upwards [eventually_ge_atTop M] with n hn
  exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos he).le).mpr (hM n hn))
    (half_lt_self he)

private def discreteCopy (X : Type u) := X
instance : TopologicalSpace (discreteCopy X) := ⊥
instance : DiscreteTopology (discreteCopy X) := ⟨rfl⟩

/-- top.compact.completion.proof-by-distance-functions. Close the normalized distance image. -/
theorem byFunctions (X : Type u) [MetricSpace X] : HasCompletion X := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨X,inferInstance,inferInstance,id,isometry_id,denseRange_id⟩
  | inr h =>
    obtain ⟨a⟩ := h
    let B := discreteCopy X
    let _ : CompleteSpace (B →ᵇ ℝ) := boundedComplete B
    let f := fun (x : X) (y : B) => dist x (show X from y) - dist a (show X from y)
    have bound (x : X) (y z : B) : dist (f x y) (f x z) ≤ dist x a + dist x a := by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (abs_dist_sub_le x a y) (abs_dist_sub_le x a z))
    let i := fun x => mkOfDiscrete (f x) _ (bound x)
    have hi : Isometry i := by
      apply Isometry.of_dist_eq
      intro x z
      have diff (y : B) : dist (i x y) (i z y) = |dist x (show X from y) - dist z y| := by
        change dist (f x y) (f z y) = _
        rw [Real.dist_eq]
        simp only [f,sub_sub_sub_cancel_right]
      apply le_antisymm
      · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
        intro y
        rw [diff]
        exact abs_dist_sub_le _ _ _
      · have hz := dist_coe_le_dist (f := i x) (g := i z) (show B from z)
        rw [diff] at hz
        simpa using hz
    let j : X → closure (range i) := fun x => ⟨i x,subset_closure ⟨x,rfl⟩⟩
    refine ⟨_,inferInstance,isClosed_closure.completeSpace_coe,j,
      Isometry.of_dist_eq (fun x z => hi.dist_eq x z),Metric.denseRange_iff.mpr ?_⟩
    intro y ε he
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp y.property ε he
    exact ⟨x,hx⟩
end
end Arche.Lessons.CompactSpaces.Completion
