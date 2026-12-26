import Arche.Lessons.Next.N10Roads.SharedA
import Arche.Lessons.Curves.Nested

namespace Arche.Lessons.Next.N10Roads.Spiral
open Set SharedA Filter Topology
open Arche.Lessons.Curves.Curvature (U unit)
open Arche.Lessons.Curves.Nested (center nested)

variable {γ : ℝ → ℂ} {θ κ κ' : ℝ → ℝ} {a : ℝ}

/-- The point `γ s` lies on the circle of curvature at `s`. -/
lemma on_circle {s : ℝ} (hs : 0 < κ s) : ‖γ s - center γ θ κ s‖ = (κ s)⁻¹ := by
  have e : γ s - center γ θ κ s = -((κ s)⁻¹ • N (θ s)) := by
    change γ s - (γ s + (κ s)⁻¹ • N (θ s)) = _
    abel
  rw [e, norm_neg, norm_smul, N_norm, mul_one, Real.norm_of_nonneg (inv_pos.2 hs).le]

/-- Step 1, by `geo.curves.nested`: a later point lies in the open disc of the circle at `s`. -/
lemma inside (h : Road (Ici a) γ θ κ)
    (hd : ∀ s ∈ Ici a, HasDerivWithinAt κ (κ' s) (Ici a) s) (hc : ContinuousOn κ' (Ici a))
    (h0 : ∀ s ∈ Ici a, 0 < κ s) (h1 : ∀ s ∈ Ici a, 0 < κ' s) {s t : ℝ} (hs : a ≤ s)
    (hst : s < t) : ‖γ t - center γ θ κ s‖ < (κ s)⁻¹ := by
  have sub : Icc s t ⊆ Ici a := fun u hu => hs.trans hu.1
  exact (nested γ θ κ κ' hst (fun u hu => (h.vel u (sub hu)).mono sub)
    (fun u hu => (h.ang u (sub hu)).mono sub) (fun u hu => (hd u (sub hu)).mono sub)
    (hc.mono sub) (fun u hu => h0 u (sub hu)) fun u hu => h1 u (sub hu)).2 _
      (on_circle (h0 t (hs.trans hst.le))).le

/-- Parts (a) and (b). -/
lemma main (h : Road (Ici a) γ θ κ)
    (hd : ∀ s ∈ Ici a, HasDerivWithinAt κ (κ' s) (Ici a) s) (hc : ContinuousOn κ' (Ici a))
    (h0 : ∀ s ∈ Ici a, 0 < κ s) (h1 : ∀ s ∈ Ici a, 0 < κ' s) :
    (∀ s ∈ Ici a, ∀ t ∈ Ici a, s ≠ t → γ s ≠ γ t) ∧
    (Tendsto κ atTop atTop → ∃ p, Tendsto γ atTop (𝓝 p)) := by
  constructor
  · have key : ∀ s ∈ Ici a, ∀ t, s < t → γ s ≠ γ t := fun s hs t hst e => by
      have := inside h hd hc h0 h1 hs hst
      rw [← e, on_circle (h0 s hs)] at this
      exact this.false
    intro s hs t ht hst
    rcases hst.lt_or_gt with l | l
    · exact key s hs t l
    · exact (key t ht s l).symm
  · intro hk
    -- all later points lie in a closed disc with the radius `1/κ(s)`, which tends to `0`
    have disc : ∀ s ∈ Ici a, ∀ t, s ≤ t → ‖γ t - center γ θ κ s‖ ≤ (κ s)⁻¹ := by
      intro s hs t hst
      rcases hst.eq_or_lt with rfl | l
      · exact (on_circle (h0 s hs)).le
      · exact (inside h hd hc h0 h1 hs l).le
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨s, hs, hsa⟩ := ((hk.inv_tendsto_atTop.eventually
      (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop a)).exists
    refine ⟨s, fun t ht => ?_⟩
    have e1 := disc s hsa t ht
    have e2 := disc s hsa s le_rfl
    simp only [Pi.inv_apply] at hs
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right (γ t) (γ s) (center γ θ κ s)]
    exact (norm_sub_le _ _).trans_lt (by linarith)

/-- geo.roads.spiral.proof. A road on `[a,∞)` whose curvature `κ > 0` has a continuous derivative
`κ' > 0`: parts (a) and (b), and the two remarks: the road is infinitely long, and there is a road
with the curvature `s` for `s ≥ 1`, which tends to a point. -/
theorem spiral :
    (∀ (a : ℝ) (γ : ℝ → ℂ) (θ κ κ' : ℝ → ℝ), Road (Ici a) γ θ κ →
      (∀ s ∈ Ici a, HasDerivWithinAt κ (κ' s) (Ici a) s) → ContinuousOn κ' (Ici a) →
      (∀ s ∈ Ici a, 0 < κ s) → (∀ s ∈ Ici a, 0 < κ' s) →
      -- (a)
      (∀ s ∈ Ici a, ∀ t ∈ Ici a, s ≠ t → γ s ≠ γ t) ∧
      -- (b)
      (Tendsto κ atTop atTop → ∃ p, Tendsto γ atTop (𝓝 p)) ∧
      Tendsto (fun t => length γ a t) atTop atTop) ∧
    ∃ γ θ, Road (Ici 1) γ θ (fun s => s) ∧ ∃ p, Tendsto γ atTop (𝓝 p) := by
  refine ⟨fun a γ θ κ κ' h hd hc h0 h1 => ?_, ?_⟩
  · obtain ⟨p, q⟩ := main h hd hc h0 h1
    refine ⟨p, q, (tendsto_atTop_add_const_right atTop (-a) tendsto_id).congr' ?_⟩
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [length_eq ht (f := fun _ => 1) (fun s hs => (h.vel s hs.1).mono fun u hu => hu.1)
      fun s _ => unit _]
    simp [sub_eq_add_neg]
  · obtain ⟨γ, θ, h, -⟩ := exists_road (κ := fun s => s) continuous_id 0 0
    have h' := h.mono (subset_univ (Ici (1 : ℝ)))
    exact ⟨γ, θ, h', (main (κ' := fun _ => 1) h' (fun s _ => (hasDerivAt_id' s).hasDerivWithinAt)
      continuousOn_const (fun s hs => one_pos.trans_le hs) fun _ _ => one_pos).2 tendsto_id⟩

end Arche.Lessons.Next.N10Roads.Spiral
