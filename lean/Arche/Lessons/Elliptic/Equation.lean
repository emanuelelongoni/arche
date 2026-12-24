/-
Taylor coefficient computations adapted from Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean.
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib

open PeriodPair Filter
open scoped Topology Nat
noncomputable section
namespace Arche.Lessons.Elliptic.Equation
variable (L : PeriodPair)

-- The geometric expansion of the summands gives (n+1)G_(n+2).
lemma oddSum (n : ℕ) (hn : Odd n) : L.G n = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  unfold G
  rw [← tsum_neg, ← (Equiv.neg L.lattice).tsum_eq]
  simp only [Equiv.neg_apply, Submodule.coe_neg, hn.neg_pow, inv_neg]

lemma coefficients (n : ℕ) :
    iteratedDeriv n ℘[L - (0 : ℂ)] 0 =
      if n = 0 then 0 else (n+1)! * L.G (n+2) := by
  rw [L.iteratedDeriv_weierstrassPExcept_self, L.sumInvPow_zero]
  simp [weierstrassPExcept]

-- Clear the pole by multiplying the discrepancy by z^6. Its Taylor
-- coefficients through degree six encode all principal terms and the constant.
private def discrepancy (z : ℂ) : ℂ :=
  letI := Classical.propDecidable
  if z ∈ L.lattice then 0 else ℘'[L] z ^ 2 - 4 * ℘[L] z ^ 3 + L.g₂ * ℘[L] z + L.g₃

set_option maxHeartbeats 800000
@[local fun_prop]
private lemma meromorphic_relation : Meromorphic (discrepancy L) := by
  have : Meromorphic fun z ↦ ℘'[L] z ^ 2 - 4 * ℘[L] z ^ 3 + L.g₂ * ℘[L] z + L.g₃ := by
    intro x
    have hp := L.meromorphic_weierstrassP x
    have hq := L.meromorphic_derivWeierstrassP x
    exact (((hq.pow 2).sub (analyticAt_const.meromorphicAt.mul (hp.pow 3))).add (analyticAt_const.meromorphicAt.mul hp)).add analyticAt_const.meromorphicAt
  refine fun z ↦ (this _).congr ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds _)] with w hw hw'
  rw [discrepancy, ite_eq_right (by simp_all)]

private lemma relation_mul_id_pow_six_eventuallyEq :
    ((discrepancy L) * id ^ 6) =ᶠ[nhds 0] fun z ↦
      (℘'[L - (0 : ℂ)] z * z ^ 3 - 2) ^ 2 - 4 *
      (℘[L - (0 : ℂ)] z * z ^ 2 + 1) ^ 3 + L.g₂ *
      (℘[L - (0 : ℂ)] z * z ^ 6 + z ^ 4) + L.g₃ * z ^ 6 := by
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds _] with z hz
  by_cases hz0 : z = 0
  · simp [hz0, discrepancy]; norm_num
  replace hz : z ∉ L.lattice := by simp_all
  simp only [Pi.mul_apply, Pi.pow_apply, discrepancy, ↓reduceIte, hz,
    ← ZeroMemClass.coe_zero L.lattice, L.derivWeierstrassPExcept_def, L.weierstrassPExcept_def]
  simp
  field

@[local fun_prop]
private lemma analyticAt_relation_mul_id_pow_six :
    AnalyticAt ℂ ((discrepancy L) * id ^ 6) 0 := by
  refine .congr ?_ (relation_mul_id_pow_six_eventuallyEq L).symm
  fun_prop

@[local simp]
private lemma relation_neg (x) : (discrepancy L) (-x) = (discrepancy L) x := by
  classical simp [discrepancy]

attribute [local fun_prop] AnalyticAt.contDiffAt in
private lemma iteratedDeriv_six_relation_mul_id_pow_six :
    iteratedDeriv 6 ((discrepancy L) * id ^ 6) 0 = 0 := by
  rw [(relation_mul_id_pow_six_eventuallyEq L).iteratedDeriv_eq]
  simp_rw [pow_succ (_ + _), pow_succ (_ - _), pow_zero, one_mul]
  simp (discharger := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_fun_sub,
    iteratedDeriv_fun_mul, iteratedDeriv_const, iteratedDeriv_fun_pow_zero,
    iteratedDeriv_derivWeierstrassPExcept_self, coefficients]
  simp [Finset.sum_range_succ, oddSum L 3 (by decide), PeriodPair.g₃,
    show Nat.choose 6 4 = 15 by rfl, show Nat.choose 6 3 = 20 by rfl]
  ring

attribute [local fun_prop] AnalyticAt.contDiffAt in
private lemma analyticAt_relation_zero : AnalyticAt ℂ (discrepancy L) 0 := by
  refine .of_meromorphicOrderAt_pos (one_pos.trans_le ?_) (by simp [discrepancy])
  suffices 7 ≤ meromorphicOrderAt ((discrepancy L) * id ^ 6) 0 by
    rw [meromorphicOrderAt_mul (by fun_prop) (by fun_prop),
      meromorphicOrderAt_pow (by fun_prop)] at this
    rw [← WithTop.add_le_add_iff_right (z := 6) (by simp)]
    simpa [-add_le_add_iff_left_of_ne_top] using! this
  rw [AnalyticAt.meromorphicOrderAt_eq (by fun_prop)]
  refine ENat.monotone_map_iff.mpr Nat.mono_cast
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (by fun_prop)).mpr fun i hi₁ ↦ ?_)
  by_cases hi₂ : Odd i
  · simpa [← CharZero.eq_neg_self_iff, hi₂, (show Even 6 by decide).neg_pow] using!
      (iteratedDeriv_comp_neg i ((discrepancy L) * id ^ 6) 0 :)
  by_cases hi₃ : i = 0
  · simp [hi₃]
  by_cases hi₄ : i = 6
  · exact hi₄ ▸ (iteratedDeriv_six_relation_mul_id_pow_six L)
  rw [(relation_mul_id_pow_six_eventuallyEq L).iteratedDeriv_eq]
  simp_rw [pow_succ (_ + _), pow_succ (_ - _), pow_zero, one_mul]
  simp (discharger := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_fun_sub,
    iteratedDeriv_fun_mul, iteratedDeriv_const, iteratedDeriv_fun_pow_zero,
    iteratedDeriv_derivWeierstrassPExcept_self, coefficients]
  obtain rfl | rfl : i = 2 ∨ i = 4 := by grind
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ, show Nat.choose 4 2 = 6 by rfl, PeriodPair.g₂]; ring

@[local simp]
private lemma relation_add_coe (x : ℂ) (l : L.lattice) :
    (discrepancy L) (x + l) = (discrepancy L) x := by
  simp only [discrepancy, derivWeierstrassP_add_coe, weierstrassP_add_coe]
  congr 1
  simpa using (L.lattice.toAddSubgroup.add_mem_cancel_right (y := x) l.property)

@[local simp]
private lemma relation_sub_coe (x : ℂ) (l : L.lattice) :
    (discrepancy L) (x - l) = (discrepancy L) x := by
  rw [← (relation_add_coe L) _ l, sub_add_cancel]

private lemma analyticAt_relation (x : ℂ) : AnalyticAt ℂ (discrepancy L) x := by
  by_cases hx : x ∈ L.lattice
  · lift x to L.lattice using hx
    have := (analyticAt_relation_zero L)
    rw [← sub_self x.val] at this
    convert this.comp (f := (· - x.val)) (by fun_prop)
    ext a
    simp
  · have : AnalyticAt ℂ (fun z ↦ ℘'[L] z ^ 2 - 4 * ℘[L] z ^ 3 + L.g₂ * ℘[L] z + L.g₃) x := by
      have := L.analyticOnNhd_derivWeierstrassP _ hx
      have := L.analyticOnNhd_weierstrassP _ hx
      fun_prop
    apply this.congr
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with x hx
    simp_all [discrepancy]


/-- ana.elliptic.equation.proof, steps 1–2. The cleared Taylor coefficients
vanish through degree six, so the elliptic discrepancy extends by zero. -/
theorem cubic (z : ℂ) (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * ℘[L] z ^ 3 - L.g₂ * ℘[L] z - L.g₃ := by
  have hd : Differentiable ℂ (discrepancy L) := fun x => (analyticAt_relation L x).differentiableAt
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
    (fun x w hw => relation_add_coe L x ⟨w, hw⟩)
  have he := hd.apply_eq_apply_of_bounded hc.isBounded z 0
  simp only [discrepancy, ite_eq_right hz, ite_eq_left (zero_mem L.lattice)] at he
  linear_combination he

/-- ana.elliptic.equation.proof, step 3 up to distinctness. -/
theorem halfRoot (η : ℂ) (h : η ∉ L.lattice) (h₂ : η + η ∈ L.lattice) :
    ℘'[L] η = 0 ∧ 4 * ℘[L] η ^ 3 - L.g₂ * ℘[L] η - L.g₃ = 0 := by
  have hp := L.derivWeierstrassP_add_coe (-η) ⟨_, h₂⟩
  change ℘'[L] (-η + (η + η)) = ℘'[L] (-η) at hp
  rw [neg_add_cancel_left, L.derivWeierstrassP_neg] at hp
  have hv := CharZero.eq_neg_self_iff.mp hp
  exact ⟨hv, by rw [← cubic L η h, hv]; norm_num⟩

end Arche.Lessons.Elliptic.Equation
