import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Listing
noncomputable section

open Set Filter Topology

theorem enumerate (S : Set ℝ) (hp : ∀ t ∈ S, 0 < t) (hi : S.Infinite)
    {c : ℝ} (hs : HasSum (fun t : S => (1:ℝ) / t.val) c) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ (∀ n, 0 < f n) ∧ Set.range f = S ∧
      HasSum (fun n => 1/f n) c := by
  have fin (x : S) : (Iic x).Finite := by
    have h := hs.summable.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (one_div_pos.mpr (hp _ x.property)))
    apply (eventually_cofinite.mp h).subset
    exact fun y hy => not_lt.mpr (one_div_le_one_div_of_le (hp _ y.property) hy)
  let r (x : S) := (Iic x).ncard
  have m : StrictMono r := fun _ y h =>
    ncard_lt_ncard (Iic_ssubset_Iic.mpr h) (fin y)
  let : Infinite S := infinite_coe_iff.mpr hi
  let : Infinite (Set.range r) := infinite_coe_iff.mpr (infinite_range_of_injective m.injective)
  let a := Nat.Subtype.orderIsoOfNat (Set.range r)
  let b := Equiv.ofInjective r m.injective
  let e := a.toEquiv.trans b.symm
  have eq (n : ℕ) : r (e n) = (a n).val := congrArg Subtype.val (b.apply_symm_apply (a n))
  refine ⟨fun n => (e n).val, ?_, fun n => hp _ (e n).property, ?_, e.hasSum_iff.mpr hs⟩
  · intro i j h
    change e i < e j
    rw [← m.lt_iff_lt,eq,eq]
    exact a.strictMono h
  · ext t
    constructor
    · rintro ⟨n,rfl⟩
      exact (e n).property
    · intro ht
      exact ⟨e.symm ⟨t,ht⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem productSum (S : Set ℝ) (_hp : ∀ t ∈ S, 0 < t) (f : ℂ → ℂ)
    (_df : Differentiable ℂ f) (c : ℝ) (der : deriv f 0 = -(c:ℂ))
    (prod : ∀ r : ℝ, HasProdUniformlyOn (fun (t : S) (z : ℂ) => 1 - z / (t.val:ℂ))
      f (Metric.closedBall 0 r)) : HasSum (fun t : S => (1:ℝ) / t.val) c := by
  let A (t : S) (z : ℂ) := 1 - z / (t.val:ℂ)
  have f0 : f 0 = 1 := by
    have h := (prod 1).hasProd (Metric.mem_closedBall_self zero_le_one)
    exact h.unique (by simp)
  have d (t : S) (z : ℂ) : HasDerivAt (A t) (-(1/(t.val:ℂ))) z :=
    ((hasDerivAt_id' z).div_const _).const_sub _
  have sum : HasSum (fun t : S => logDeriv (A t) 0) (logDeriv f 0) := by
    have h := (prod 1).mono Metric.ball_subset_closedBall |>.hasProdLocallyUniformlyOn
    refine (Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
      h (.of_forall fun s => by fun_prop (disch := exact fun t => by exact_mod_cast (_hp _ t.property).ne'))
      (by simp [f0])).congr fun s => ?_
    exact logDeriv_fun_prod (f := A) (fun i _ => by simp [A])
      (fun i _ => (d i 0).differentiableAt)
  have eq (t : S) : logDeriv (A t) 0 = -(1/(t.val:ℂ)) := by
    rw [logDeriv_apply,(d t 0).deriv]
    simp [A]
  simp_rw [eq, logDeriv_apply, der, f0, div_one] at sum
  apply Complex.hasSum_ofReal.mp
  simpa using sum.neg

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Listing
