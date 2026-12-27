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
  clear he
  induction hk using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hy
    have hr : (z i).re < 0 := hs _ ((mem_roots hm.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property))
    have eq (x : ℝ) (hx : 0 ≤ x) :
        ‖(weight (z i) (mon j.val)).val x‖ = x ^ j.val * Real.exp ((z i).re * x) := by
      change ‖Complex.exp (z i * x) * (x:ℂ)^j.val‖ = _
      simp [Complex.norm_exp, abs_of_nonneg hx, mul_comm]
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
    exact ⟨ha.1.add hb.1, by simpa using! ha.2.add hb.2⟩
  | smul c a _ ha =>
    exact ⟨ha.1.smul c, by simpa using! ha.2.const_smul c⟩

theorem certificate (P : ℂ[X]) (hm : P.Monic) (hn : 1 ≤ P.natDegree)
    (hs : ∀ z : ℂ, P.eval z = 0 → z.re < 0)
    (k : smooth) (he : aeval D P k = 0)
    (h0 : ∀ j < P.natDegree - 1, ((D^j) k).val 0 = 0)
    (h1 : ((D^(P.natDegree - 1)) k).val 0 = 1) :
    IntegrableOn (fun t => ‖k.val t‖) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), k.val t) = 1 / P.eval 0 := by
  let w := aeval D P.divX k
  have hw : aeval D P w = 0 := by
    change (aeval D P * aeval D P.divX) k = 0
    rw [← map_mul, mul_comm, map_mul, mul_apply_eq_comp, he, map_zero]
  have dw : D w = -(P.eval 0) • k := by
    have h := congrArg (fun Q : ℂ[X] => aeval D Q k) (X_mul_divX_add P)
    simp only [map_add,map_mul,aeval_X,aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, coeff_zero_eq_eval_zero, he] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (_root_.neg_smul (P.eval 0) k).symm
  let L : Module.End ℂ smooth →ₗ[ℂ] ℂ :=
    { toFun := fun A => (A k).val 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hw0 : w.val 0 = 1 := by
    change L (aeval D P.divX) = 1
    rw [aeval_eq_sum_range, map_sum, natDegree_divX_eq_natDegree_tsub_one,
      Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, map_smul, coeff_divX,
      Nat.sub_add_cancel hn, hm.coeff_natDegree, one_smul]
    · exact h1
    · intro j hj
      rw [map_smul, show L (D^j) = 0 from h0 j (Finset.mem_range.mp hj), smul_zero]
  have hi := (decay P hm hs k he).1
  refine ⟨hi.norm,?_⟩
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) :
      HasDerivAt w.val (-(P.eval 0) * k.val t) t := by
    have e : deriv w.val t = -(P.eval 0) * k.val t :=
      congrArg (fun a : smooth => a.val t) dw
    rw [← e]
    exact (diff w t).hasDerivAt
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (hi.const_mul (-(P.eval 0))) (decay P hm hs w hw).2
  rw [integral_const_mul, hw0, zero_sub, neg_mul, neg_inj] at eq
  have nz : P.eval 0 ≠ 0 := fun h => (lt_irrefl (0:ℝ)) (hs 0 h)
  exact (eq_div_iff nz).mpr (by rw [mul_comm]; exact eq)

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Stable
