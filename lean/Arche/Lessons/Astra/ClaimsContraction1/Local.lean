import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsContraction1.Local
noncomputable section

open Filter Topology Function Metric

/-- Only the derivative at the fixed point is needed. -/
theorem stability (T : ℝ → ℝ) (p d : ℝ) (hp : T p = p) (hd : HasDerivAt T d p) :
    (|d| < 1 → ∃ r > 0, ∀ x, dist x p < r →
      Tendsto (fun n => T^[n] x) atTop (𝓝 p)) ∧
    (1 < |d| → ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p) →
      ∃ n, T^[n] x = p) := by
  have ratio (x : ℝ) : |slope T p x| = dist (T x) p / dist x p := by
    rw [slope_def_field,hp,abs_div,Real.dist_eq,Real.dist_eq]
  constructor
  · intro h
    obtain ⟨q,hq,h1⟩ := exists_between h
    have h0 := (abs_nonneg d).trans hq.le
    obtain ⟨r,hr,bound⟩ := Metric.mem_nhdsWithin_iff.mp
      (hd.tendsto_slope.abs (gt_mem_nhds hq))
    refine ⟨r,hr,fun x hx => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have est (n : ℕ) : dist (T^[n] x) p ≤ q^n * dist x p := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',pow_succ',mul_assoc]
        apply le_trans _ (mul_le_mul_of_nonneg_left ih h0)
        by_cases e : T^[n] x = p
        · simp [e,hp]
        have inside := ih.trans_lt ((mul_le_of_le_one_left dist_nonneg
          (pow_le_one₀ h0 h1.le)).trans_lt hx)
        have a : |slope T p (T^[n] x)| < q := bound ⟨inside,e⟩
        rw [ratio,div_lt_iff₀ (dist_pos.mpr e)] at a
        exact a.le
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (dist x p)
    rw [zero_mul] at lim
    exact squeeze_zero (fun _ => dist_nonneg) est lim
  · intro h x lim
    by_contra! miss
    have l : Tendsto (fun n => T^[n] x) atTop (𝓝[≠] p) :=
      tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall miss⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((hd.tendsto_slope.abs.comp l).eventually (lt_mem_nhds h))
    have low (n : ℕ) (hn : N ≤ n) : dist (T^[N] x) p ≤ dist (T^[n] x) p := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have a : 1 < |slope T p (T^[n] x)| := hN n hn
        rw [ratio,lt_div_iff₀ (dist_pos.mpr (miss n)),one_mul] at a
        rw [iterate_succ_apply']
        exact ih.trans a.le
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop N).and
      (Metric.tendsto_nhds.mp lim _ (dist_pos.mpr (miss N)))).exists
    exact lt.not_ge (low n hn)

end
end Arche.Lessons.Astra.ClaimsContraction1.Local
