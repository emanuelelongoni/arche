import Mathlib
open Polynomial Real
open Polynomial.Chebyshev
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Roots

/-- The integral monic factor for the interior cosine values. -/
lemma degreeS (n : ℕ) : (S ℤ n).Monic ∧ (S ℤ n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n a b =>
    rw [Nat.cast_add, Nat.cast_ofNat,S_add_two,← Nat.cast_succ]
    have d := natDegree_X_mul b.1.ne_zero
    have lt : (S ℤ n).natDegree < (X * S ℤ ↑(n+1)).natDegree := by
      rw [a.2,d,b.2]; omega
    exact ⟨(monic_X.mul b.1).sub_of_left (by rw [degree_eq_natDegree a.1.ne_zero,degree_eq_natDegree (monic_X.mul b.1).ne_zero]; exact_mod_cast lt),
      (natDegree_sub_eq_left_of_natDegree_lt lt).trans (by rw [d,b.2])⟩

/-- Use m = 2(n+1). The n interior values 2 cos(2πk/m), 1 ≤ k ≤ n,
are distinct and exhaust the degree of the Chebyshev polynomial Sₙ. -/
theorem certificate (N : ℕ) : ∃ p : ℤ[X], p.Monic ∧ N < p.natDegree ∧
    (p.map (algebraMap ℤ ℂ)).roots.Nodup ∧
    ∀ z : ℂ, (p.map (algebraMap ℤ ℂ)).IsRoot z → ∃ x : ℝ, x ∈ Set.Icc (-2) 2 ∧ z = x := by
  let n := N + 1
  let p := S ℤ n
  let q := p.map (algebraMap ℤ ℂ)
  have mp : p.Monic := (degreeS n).1
  have dp : p.natDegree = n := (degreeS n).2
  have mq : q.Monic := mp.map _
  have dq : q.natDegree = n := (mp.natDegree_map _).trans dp
  let θ := fun k : ℕ => ((k:ℝ) + 1) * π / ((n:ℝ) + 1)
  let r := fun k : ℕ => ((2 * cos (θ k) : ℝ) : ℂ)
  have bound (k : ℕ) (hk : k ∈ Finset.range n) : θ k ∈ Set.Ioo 0 π := by
    have h : (k:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
    refine ⟨by unfold θ; positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [mul_lt_mul_of_pos_right h pi_pos]
  have nd : ((Finset.range n).val.map r).Nodup := by
    apply (Finset.range n).nodup_map_iff_injOn.mpr
    intro i hi j hj e
    have e' : cos (θ i) = cos (θ j) := by
      have := Complex.ofReal_injective e
      exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) this
    have ij := strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (bound i hi))
      (Set.Ioo_subset_Icc_self (bound j hj)) e'
    unfold θ at ij
    have eq := mul_right_cancel₀ pi_pos.ne'
      ((div_left_inj₀ (show (n:ℝ)+1 ≠ 0 by positivity)).mp ij)
    exact_mod_cast add_right_cancel eq
  have all : (Finset.range n).val.map r = q.roots := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset nd).mpr ?_)
      ((card_roots' q).trans (by simp [dq]))
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hz
    have hb := bound k hk
    rw [mem_roots mq.ne_zero,IsRoot.def]
    unfold q p r
    rw [Chebyshev.map_S,← complex_ofReal_eval_S,Complex.ofReal_eq_zero]
    apply (mul_eq_zero.mp (show (S ℝ n).eval (2*cos (θ k)) * sin (θ k) = 0 by
      rw [S_two_mul_real_cos]
      push_cast
      rw [show ((n:ℝ)+1)*θ k = ((k:ℝ)+1)*π by unfold θ; field_simp]
      rw [show ((k:ℝ)+1)*π = ((k+1:ℕ):ℝ)*π by push_cast; rfl,sin_nat_mul_pi])).resolve_right
    exact (sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  refine ⟨p,mp,by rw [dp]; exact Nat.lt_succ_self _,all ▸ nd,fun z hz => ?_⟩
  have hm := (mem_roots mq.ne_zero).mpr hz
  rw [← all] at hm
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hm
  exact ⟨2 * cos (θ k),⟨by linarith [neg_one_le_cos (θ k)],by linarith [cos_le_one (θ k)]⟩,rfl⟩

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Roots
