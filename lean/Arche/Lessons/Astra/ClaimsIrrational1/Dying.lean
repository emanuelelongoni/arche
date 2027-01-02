import Mathlib
namespace Arche.Lessons.Astra.ClaimsIrrational1.Dying
open MeasureTheory Set Real Filter Topology
noncomputable section

open Polynomial

lemma tiny {m : ℤ} (h : |(m:ℝ)| < 1) : m = 0 := by
  have hm : |m| < 1 := by exact_mod_cast h
  rw [abs_lt] at hm
  omega

lemma small {s : Multiset ℂ} (ne : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have hz := h z (by simp)
    have e : ‖s.prod‖ ≤ 1 := by
      by_cases t : s = 0
      · simp [t]
      exact (ih t (fun x hx => h x (by simp [hx]))).le
    exact (mul_le_of_le_one_right (norm_nonneg z) e).trans_lt hz

lemma power (d : ℕ) (p : ℤ[X]) (hm : p.Monic) (hd : p.natDegree = d)
    (h : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1) : p = X^d := by
  induction d generalizing p with
  | zero => rw [pow_zero]; exact hm.natDegree_eq_zero.mp hd
  | succ d ih =>
    let q := p.map (Int.castRingHom ℂ)
    have qm : q.Monic := hm.map _
    have hs := IsAlgClosed.splits q
    have qd : q.natDegree = d+1 := by
      unfold q
      rw [natDegree_map_of_leadingCoeff_ne_zero _ (by simp [hm.leadingCoeff]), hd]
    have bound := small (hs.roots_ne_zero (by omega))
      (fun z hz => h z ((mem_roots qm.ne_zero).mp hz))
    have hz : p.coeff 0 = 0 := by
      apply tiny
      have hq : ‖q.coeff 0‖ < 1 := by
        rw [hs.coeff_zero_eq_prod_roots_of_monic qm, norm_mul, norm_pow]
        simpa using bound
      simpa [q, coeff_map, Complex.norm_intCast] using hq
    have fact : p.divX * X = p := by simpa [hz] using p.divX_mul_X_add
    have pd : p.divX.natDegree = d := by rw [natDegree_divX_eq_natDegree_tsub_one, hd]; rfl
    have pm : p.divX.Monic := by
      change p.divX.coeff p.divX.natDegree = _
      rw [pd, coeff_divX, ← hd]
      exact hm
    have hh : ∀ z : ℂ, (p.divX.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1 := by
      intro z e
      apply h
      rw [← fact, Polynomial.map_mul, IsRoot.def, eval_mul, e, zero_mul]
    exact fact.symm.trans (by rw [ih p.divX pm pd hh, pow_succ])

theorem certificate :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ),
      (∀ i j, Tendsto (fun k : ℕ => ((M^k) i j : ℝ)) atTop (𝓝 0)) →
      ∃ k : ℕ, 0 < k ∧ M^k = 0) ∧
    (∀ p : ℤ[X], p.Monic →
      (∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1) →
      p = X^p.natDegree) := by
  refine ⟨?_, fun p hm => power _ p hm rfl⟩
  intro ι _ _ M h
  have ev : ∀ᶠ k : ℕ in atTop, ∀ i j, (M^k) i j = 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [(Metric.tendsto_nhds.mp (h i j) 1 one_pos)] with k hk
    exact tiny (by simpa [Real.dist_eq] using hk)
  obtain ⟨k, hk, e⟩ := ((eventually_gt_atTop 0).and ev).exists
  exact ⟨k,hk,Matrix.ext fun i j => e i j⟩

end
end Arche.Lessons.Astra.ClaimsIrrational1.Dying
