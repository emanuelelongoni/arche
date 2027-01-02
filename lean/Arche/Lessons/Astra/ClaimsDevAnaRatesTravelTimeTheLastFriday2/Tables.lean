import Mathlib

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Tables

private lemma increasing {s : Set ℝ} (hs : Convex ℝ s) {x d : ℝ → ℝ}
    (hd : ∀ t ∈ s, HasDerivWithinAt x (d t) s t) (hn : ∀ t ∈ s, 0 ≤ d t) :
    MonotoneOn x s := by
  have ha (t) (ht : t ∈ interior s) :=
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  exact monotoneOn_of_deriv_nonneg hs (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (ha t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(ha t ht).deriv]; exact hn t (interior_subset ht))

private lemma decreasing {s : Set ℝ} (hs : Convex ℝ s) {x d : ℝ → ℝ}
    (hd : ∀ t ∈ s, HasDerivWithinAt x (d t) s t) (hn : ∀ t ∈ s, d t ≤ 0) :
    AntitoneOn x s := by
  have ha (t) (ht : t ∈ interior s) :=
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  exact antitoneOn_of_deriv_nonpos hs (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (ha t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(ha t ht).deriv]; exact hn t (interior_subset ht))

/-- The extension is defined on the entire maximal interval containing zero. -/
def motion (t : ℝ) : ℝ := 60 / (5-t)

theorem three_tables :
    (∀ (s : Set ℝ), Convex ℝ s → 0 ∈ s → 1 ∈ s → ∀ (x : ℝ → ℝ) (k : ℝ),
      (∀ t ∈ s, HasDerivWithinAt x (k * x t ^ 2) s t) → x 0 = 12 → x 1 = 15 →
      k = 1/60 ∧ s ⊆ Iio 5 ∧ EqOn x motion s ∧
        (∀ t ∈ s, 1 / x t = (5-t)/60) ∧ (2 ∈ s → x 2 = 20)) ∧
    (∀ t < 5, HasDerivAt motion ((1/60) * motion t ^ 2) t) ∧
    motion 0 = 12 ∧ motion 1 = 15 ∧ motion 2 = 20 ∧
    Tendsto motion (𝓝[<] 5) atTop ∧
    (∀ t : ℝ, (5-t)/60 = 0 ↔ t = 5) := by
  have m₂ : motion 2 = 20 := by norm_num [motion]
  refine ⟨?_, ?_, by norm_num [motion], by norm_num [motion], m₂, ?_, fun t => by constructor <;> intro h <;> linarith⟩
  · intro s hs s₀ s₁ x k hd a b
    have hk : 0 < k := by
      by_contra! h
      have hanti := decreasing hs hd (fun t _ => mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
      have := hanti s₀ s₁ zero_le_one
      linarith
    have hm := increasing hs hd (fun t _ => mul_nonneg hk.le (sq_nonneg _))
    -- To justify taking reciprocals even before time zero, compare x² with
    -- an exponential on the part where x ≤ 12.
    have nz (t : ℝ) (ht : t ∈ s) : x t ≠ 0 := by
      rcases le_total 0 t with hp | hn
      · linarith [hm s₀ ht hp]
      let A := s ∩ Iic 0
      let F := fun r => x r ^ 2 * Real.exp (-24 * k * r)
      have df (r : ℝ) (hr : r ∈ A) :
          HasDerivWithinAt F (2*k*x r^2*(x r-12)*Real.exp (-24*k*r)) A r := by
        convert! (((hd r hr.1).mono (show A ⊆ s from inter_subset_left)).pow 2).mul
          (((hasDerivAt_id' r).const_mul (-24*k)).exp.hasDerivWithinAt) using 1
        rw [Pi.pow_apply]
        ring
      have hf := decreasing (hs.inter (convex_Iic (0:ℝ))) df (fun r hr =>
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (sub_nonpos.mpr ((hm hr.1 s₀ hr.2).trans_eq a))) (Real.exp_pos _).le)
      intro h
      have := hf (show t ∈ A from ⟨ht, hn⟩) (show (0:ℝ) ∈ A from ⟨s₀, self_mem_Iic⟩) hn
      norm_num [F, a, h] at this
    let f := fun t => (x t)⁻¹ + k*t
    have df (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt f 0 s t := by
      convert! ((hd t ht).inv (nz t ht)).add
        (((hasDerivAt_id' t).const_mul k).hasDerivWithinAt) using 1
      have := nz t ht
      field_simp
      ring
    have inc := increasing hs (d := fun _ => 0) df (fun _ _ => le_rfl)
    have dec := decreasing hs (d := fun _ => 0) df (fun _ _ => le_rfl)
    have line (t : ℝ) (ht : t ∈ s) : 1 / x t + k*t = 1/12 := by
      have e : f t = f 0 := by
        rcases le_total t 0 with h | h
        · exact le_antisymm (inc ht s₀ h) (dec ht s₀ h)
        · exact le_antisymm (dec s₀ ht h) (inc s₀ ht h)
      simpa [f, a, one_div] using e
    have rate : k = 1/60 := by
      have := line 1 s₁
      rw [b] at this
      linarith
    have reci (t : ℝ) (ht : t ∈ s) : 1 / x t = (5-t)/60 := by
      rw [rate] at line
      linarith [line t ht]
    have dom : s ⊆ Iio 5 := by
      intro t ht
      change t < 5
      by_contra! h
      have xp : 0 < x t := by linarith [hm s₀ ht (by linarith)]
      linarith [reci t ht, one_div_pos.mpr xp]
    have ex : EqOn x motion s := by
      intro t ht
      have eq := congrArg (fun z : ℝ => z⁻¹) (reci t ht)
      simpa [motion] using eq
    exact ⟨rate, dom, ex, reci, fun ht => (ex ht).trans m₂⟩
  · intro t ht
    have ne : 5 - t ≠ 0 := by linarith
    unfold motion
    convert! (((hasDerivAt_id' t).const_sub 5).inv ne).const_mul 60 using 1
    field_simp
  · have h : Tendsto (fun t : ℝ => 5-t) (𝓝[<] 5) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hh : Tendsto (fun t : ℝ => t) (𝓝[<] 5) (𝓝 5) := continuousWithinAt_id
        simpa using (tendsto_const_nhds (x := (5:ℝ))).sub hh
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 5 from ht)
    unfold motion
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop (show (0:ℝ) < 60 by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Tables
