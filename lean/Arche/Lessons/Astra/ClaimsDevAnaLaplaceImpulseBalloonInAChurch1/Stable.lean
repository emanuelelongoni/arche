import Arche.Lessons.LinearOde.ConstantCoefficients
open Arche.Lessons.LinearOde.ConstantCoefficients
open MeasureTheory Polynomial Filter Set Topology
open scoped ContDiff
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Stable
noncomputable section

private lemma diff (u : smooth) : Differentiable ℝ u.val :=
  (show ContDiff ℝ ∞ u.val from u.property).differentiable (by simp)

private lemma decay (P : ℂ[X]) (hm : P.Monic)
    (hs : ∀ z : ℂ, P.eval z = 0 → z.re < 0)
    (k : smooth) (he : aeval D P k = 0) :
    IntegrableOn k.val (Ioi 0) ∧ Tendsto k.val atTop (𝓝 0) := by
  classical
  let e := (P.roots.toFinset.equivFin).symm
  let z := fun i => (e i).val
  let m := fun i => P.roots.count (z i)
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  have hP : P = poly z m := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm,
      Finset.prod_multiset_map_count, ← Finset.prod_attach]
    exact (Equiv.prod_comp e _).symm
  have hk := LinearMap.mem_ker.mpr he
  rw [hP, ← (functions z hz m).2] at hk
  induction hk using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hy
    have hr : (z i).re < 0 := hs _ ((mem_roots hm.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property))
    have eq (x : ℝ) (hx : 0 ≤ x) :
        ‖(weight (z i) (mon j.val)).val x‖ = x ^ j.val * Real.exp ((z i).re * x) := by
      change ‖Complex.exp (z i * x) * (x:ℂ)^j.val‖ = _
      simp [norm_mul, Complex.norm_exp, abs_of_nonneg hx, mul_comm]
    constructor
    · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := j.val)
        (by linarith [(Nat.cast_nonneg (α := ℝ) j.val)]) zero_lt_one (neg_pos.mpr hr)
      simp only [Real.rpow_natCast, Real.rpow_one, neg_neg] at h
      exact Integrable.mono' h (diff _).continuous.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (eq x hx.out.le).le)
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j.val : ℝ) _ (neg_pos.mpr hr)
      simp only [Real.rpow_natCast, neg_neg] at h
      exact h.congr' ((eventually_ge_atTop 0).mono fun x hx => (eq x hx).symm)
  | zero => exact ⟨integrable_zero _ _ _, tendsto_const_nhds⟩
  | add a b _ _ ha hb =>
    exact ⟨ha.1.add hb.1, by simpa using ha.2.add hb.2⟩
  | smul c a _ ha =>
    exact ⟨ha.1.smul c, by simpa using ha.2.const_smul c⟩
#check Polynomial.aeval_eq_sum_range
#check Polynomial.natDegree_divX
#check integral_Ioi_of_hasDerivAt_of_tendsto'
#check Module.End.sum_apply
#check Polynomial.coeff_zero_eq_eval_zero

