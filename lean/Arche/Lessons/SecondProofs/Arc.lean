import Arche.Lessons.CompactSpaces.Tietze
import Arche.Lessons.Loops.NoRetraction
import Arche.Lessons.SecondProofs.Curves

namespace Arche.Lessons.SecondProofs.Arc
open Set Filter Topology Bornology Curves

variable {φ : unitInterval → ℂ}

/-- Step 1. If the complement is not connected, it has a bounded component, whose boundary is
contained in the arc. -/
lemma step1 (cφ : Continuous φ) (h : ¬ IsPreconnected (range φ)ᶜ) :
    ∃ U ∈ components (range φ)ᶜ, IsBounded U ∧ frontier U ⊆ range φ := by
  have hA := isCompact_range cφ
  obtain ⟨U, hU, bU⟩ := exists_bounded hA h
  exact ⟨U, hU, bU, frontier_subset hA.isClosed hU⟩

/-- Step 2. The disc, and even the whole plane, can be mapped continuously onto the arc so that
the points of the arc stay fixed: extend the inverse of `φ` by Tietze's theorem. -/
lemma step2 (cφ : Continuous φ) (inj : Function.Injective φ) :
    ∃ r : ℂ → ℂ, Continuous r ∧ (∀ z, r z ∈ range φ) ∧ ∀ z ∈ range φ, r z = z := by
  let e : unitInterval ≃ₜ range φ := (cφ.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let f : C(range φ, ℝ) := ⟨fun z => (e.symm z : ℝ), by fun_prop⟩
  have hf (z) : |f z| ≤ 1 := by
    have := (e.symm z).2
    change |((e.symm z : unitInterval) : ℝ)| ≤ 1
    rw [abs_of_nonneg this.1]; exact this.2
  obtain ⟨g, g1, g2⟩ := (CompactSpaces.Tietze.extensions (isCompact_range cφ).isClosed).1 f hf
  refine ⟨fun z => φ ⟨max (g z) 0, le_max_right _ _, max_le (abs_le.1 (g1 z)).2 zero_le_one⟩,
    cφ.comp (by fun_prop), fun z => mem_range_self _, fun z hz => ?_⟩
  have h : (⟨max (g z) 0, le_max_right _ _, max_le (abs_le.1 (g1 z)).2 zero_le_one⟩ :
      unitInterval) = e.symm ⟨z, hz⟩ := by
    apply Subtype.ext
    change max (g z) 0 = (e.symm ⟨z, hz⟩ : ℝ)
    rw [g2 ⟨z, hz⟩]
    exact max_eq_left (e.symm ⟨z, hz⟩).2.1
  simp only [h]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)

/-- Step 3. A closed disc with the centre `o` in a bounded component can be mapped to itself
without the value `o` so that the points of its boundary circle stay fixed. -/
lemma step3 (cφ : Continuous φ) (inj : Function.Injective φ) {U : Set ℂ}
    (hU : U ∈ components (range φ)ᶜ) (bU : IsBounded U) {o : ℂ} (ho : o ∈ U) :
    ∃ R > 0, ∃ q : ℂ → ℂ, ContinuousOn q (Metric.closedBall o R) ∧
      (∀ z ∈ Metric.closedBall o R, q z ∈ Metric.closedBall o R \ {o}) ∧
      ∀ z ∈ Metric.sphere o R, q z = z := by
  classical
  have hA := isCompact_range cφ
  obtain ⟨r, cr, r1, r2⟩ := step2 cφ inj
  obtain ⟨R, R0, hR⟩ := (hA.isBounded.union bU.closure).subset_ball_lt 0 o
  let q : ℂ → ℂ := U.piecewise r id
  have cq : Continuous q := cr.piecewise
    (fun z hz => r2 z (frontier_subset hA.isClosed hU hz)) continuous_id
  refine ⟨R, R0, q, cq.continuousOn, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases h : z ∈ U
    · have e : q z = r z := piecewise_eq_of_mem _ _ _ h
      rw [e]
      refine ⟨Metric.ball_subset_closedBall (hR (.inl (r1 z))), fun e => ?_⟩
      have e : r z = o := e
      exact component_subset hU ho (e ▸ r1 z)
    · have e : q z = z := piecewise_eq_of_notMem _ _ _ h
      rw [e]
      exact ⟨hz, by rintro rfl; exact h ho⟩
  · refine piecewise_eq_of_notMem _ _ _ fun h => ?_
    have := Metric.mem_ball.1 (hR (.inr (subset_closure h)))
    rw [Metric.mem_sphere.1 hz] at this
    exact lt_irrefl _ this

/-- top.second-proofs.arc.proof. An arc, the image of an injective continuous map from `[0,1]` to
the plane, does not divide the plane. -/
theorem arc (φ : unitInterval → ℂ) (cφ : Continuous φ) (inj : Function.Injective φ) :
    IsConnected (range φ)ᶜ := by
  -- Step 4
  have hA := isCompact_range cφ
  obtain ⟨V, hV, -⟩ := exists_unbounded hA
  refine ⟨(component_nonempty hV).mono (component_subset hV), ?_⟩
  by_contra no
  obtain ⟨U, hU, bU, -⟩ := step1 cφ no
  obtain ⟨o, ho⟩ := component_nonempty hU
  obtain ⟨R, R0, q, cq, q1, q2⟩ := step3 cφ inj hU bU ho
  have R0' : (R : ℂ) ≠ 0 := by exact_mod_cast R0.ne'
  have norm_mul_R (z : ℂ) : ‖(R : ℂ) * z‖ = R * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg R0.le]
  -- `m` moves and scales the unit disc to `E`, and `p` is the radial projection from `o`
  let m : Loops.Degree.Disc → ℂ := fun z => o + R * z.1
  have hm (z) : m z ∈ Metric.closedBall o R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul_R]
    nlinarith [z.2]
  have cqm : Continuous fun z => q (m z) :=
    cq.comp_continuous (by unfold m; fun_prop) hm
  have ne (z) : q (m z) - o ≠ 0 := sub_ne_zero.2 (q1 _ (hm z)).2
  let p : C(Loops.Degree.Disc, Circle) := ⟨fun z => ⟨(q (m z) - o) / ‖q (m z) - o‖, by
    apply mem_sphere_zero_iff_norm.2
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ne z))]⟩, by
    refine Continuous.subtype_mk ((cqm.sub continuous_const).div
      (Complex.continuous_ofReal.comp (cqm.sub continuous_const).norm) fun z => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne z))⟩
  refine Loops.NoRetraction.byFixed p fun z => ?_
  apply Subtype.ext
  change (q (m (Loops.Degree.boundary z)) - o) / ‖q (m (Loops.Degree.boundary z)) - o‖ = (z : ℂ)
  have e : m (Loops.Degree.boundary z) = o + R * (z : ℂ) := rfl
  rw [q2, e, add_sub_cancel_left, norm_mul_R, Circle.norm_coe, mul_one,
    mul_div_cancel_left₀ _ R0']
  rw [e, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul_R, Circle.norm_coe, mul_one]

/-- Step 2 of both proofs of the Jordan curve theorem: if the complement of a simple closed curve
is not connected, the curve is the boundary of every component. Otherwise the boundary would lie in
an arc that is a part of the curve; the component would be open and closed in the connected
complement of the arc, and so all of it, but it contains no point of the curve. The argument does
not use that the complement is not connected, so this hypothesis is left out. -/
theorem frontier_eq {g : ℝ → ℂ} {J : Set ℂ} (hg : Loop g J) {U : Set ℂ}
    (hU : U ∈ components Jᶜ) : frontier U = J := by
  have hJ := hg.compact.isClosed
  have sub := frontier_subset hJ hU
  refine sub.antisymm fun x hx => ?_
  by_contra hxF
  obtain ⟨φ, cφ, inj, h1, h2, h3⟩ := hg.arc_around isClosed_frontier sub hx hxF
  have hA := arc φ cφ inj
  -- `U` is all of the complement of the arc
  have all : (range φ)ᶜ ⊆ U := by
    refine hA.isPreconnected.subset_of_closure_inter_subset (component_open hJ hU) ?_ ?_
    · obtain ⟨y, hy⟩ := component_nonempty hU
      exact ⟨y, fun h => component_subset hU hy (h2 h), hy⟩
    · rintro y ⟨y1, y2⟩
      by_contra hy
      exact y2 (h1 ⟨y1, by rwa [(component_open hJ hU).interior_eq]⟩)
  exact component_subset hU (all h3) hx

end Arche.Lessons.SecondProofs.Arc
