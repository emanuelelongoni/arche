import Mathlib

namespace Arche.Lessons.PolynomialRoots.SumSquares
open Polynomial Filter Topology ComplexConjugate

private lemma evenReal (f : ℝ[X]) (nz : f ≠ 0) (nn : ∀ x, 0 ≤ f.eval x) (a : ℝ) :
    Even (rootMultiplicity a f) := by
  by_contra bad
  have odd := Nat.not_even_iff_odd.mp bad
  obtain ⟨q,e,nd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz a
  have sign (x : ℝ) : 0 ≤ (x-a)^rootMultiplicity a f * q.eval x := by
    have h := nn x
    rwa [e, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
  have pos : 0 ≤ q.eval a := by
    apply ge_of_tendsto (q.continuous.continuousWithinAt (s := Set.Ioi a) (x := a))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonneg_of_mul_nonneg_right (sign x) (pow_pos (sub_pos.mpr hx) _)
  have neg : q.eval a ≤ 0 := by
    apply le_of_tendsto (q.continuous.continuousWithinAt (s := Set.Iio a) (x := a))
    filter_upwards [self_mem_nhdsWithin] with x hx
    by_contra! h
    exact (sign x).not_gt (mul_neg_of_neg_of_pos (odd.pow_neg (sub_neg.mpr hx)) h)
  exact nd (dvd_iff_isRoot.mpr (le_antisymm neg pos))

private lemma pairs (s : Multiset ℂ)
    (sym : ∀ z, s.count (conj z) = s.count z)
    (ev : ∀ z, conj z = z → Even (s.count z)) :
    ∃ t : Multiset ℂ, s = t + t.map conj := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = 0
    · exact ⟨0, by simp [empty]⟩
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero empty
    obtain ⟨u,eu⟩ := Multiset.exists_cons_of_mem ha
    have mem : conj a ∈ u := by
      have h := Multiset.count_pos.mpr ha
      have c := sym a
      rw [eu, Multiset.count_cons] at c h
      apply Multiset.count_pos.mp
      by_cases fix : conj a = a
      · obtain ⟨n,en⟩ := ev a fix
        rw [eu, Multiset.count_cons] at en
        rw [fix]
        simp at en
        omega
      simp [fix] at c
      omega
    obtain ⟨v,et⟩ := Multiset.exists_cons_of_mem mem
    rw [et] at eu
    have lt : v < s := by
      rw [eu]
      exact lt_trans (Multiset.lt_cons_self _ _) (Multiset.lt_cons_self _ _)
    have symv (z : ℂ) : v.count (conj z) = v.count z := by
      have h := sym z
      rw [eu] at h
      have iff1 : conj z = a ↔ z = conj a := by
        constructor <;> intro e <;> simpa using congrArg (⇑(conj : ℂ →+* ℂ)) e
      simp only [Multiset.count_cons, iff1, (starRingEnd ℂ).injective.eq_iff] at h
      omega
    have evv (z : ℂ) (fix : conj z = z) : Even (v.count z) := by
      have h := ev z fix
      have iff1 : z = conj a ↔ z = a := by
        rw [← fix, (starRingEnd ℂ).injective.eq_iff, fix]
      rw [eu] at h
      simp only [Multiset.count_cons, iff1] at h
      split_ifs at h <;> simp_all only [Nat.even_add_one, not_not, Nat.add_zero]
    obtain ⟨t,ht⟩ := ih v lt symv evv
    exact ⟨a ::ₘ t, by simp [eu, ht, Multiset.cons_swap]⟩

private lemma realMap (f : ℝ[X]) :
    (f.map Complex.ofRealHom).map (starRingEnd ℂ) = f.map Complex.ofRealHom := by
  rw [Polynomial.map_map]
  congr 1

private lemma splitParts (g : ℂ[X]) : ∃ u v : ℝ[X],
    g = u.map Complex.ofRealHom + C Complex.I * v.map Complex.ofRealHom := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,v,rfl⟩ := hp
    obtain ⟨w,t,rfl⟩ := hq
    exact ⟨u+w,v+t, by simp only [Polynomial.map_add]; ring⟩
  | monomial n a =>
    refine ⟨C a.re * X^n, C a.im * X^n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Complex.ofRealHom_eq_coe]
    conv_lhs => rw [← Complex.re_add_im a]
    rw [map_add, map_mul]
    ring

/-- ring.roots.sum-squares.proof, conjugate pairs and real and imaginary parts. -/
theorem sumSquares (f : ℝ[X]) (nn : ∀ x, 0 ≤ f.eval x) :
    ∃ u v : ℝ[X], f = u^2 + v^2 := by
  by_cases nz : f = 0
  · exact ⟨0,0,by simp [nz]⟩
  let i := Complex.ofRealHom
  let F := f.map i
  have sp := IsAlgClosed.splits F
  have sy (z : ℂ) : F.roots.count (conj z) = F.roots.count z := by
    have h := eq_rootMultiplicity_map (p := F) (starRingEnd ℂ).injective z
    rw [realMap f] at h
    rw [count_roots, count_roots]
    exact h.symm
  have ev (z : ℂ) (fix : conj z = z) : Even (F.roots.count z) := by
    obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp fix
    rw [count_roots]
    exact (eq_rootMultiplicity_map (p := f) i.injective r) ▸ evenReal f nz nn r
  obtain ⟨t,ht⟩ := pairs F.roots sy ev
  have lc : 0 ≤ f.leadingCoeff := by
    apply ge_of_tendsto f.tendsTo_atTop_div_nhds_leadingCoeff
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (nn x) (by positivity)
  let A := (t.map fun a => X - C a).prod
  let g := C (i (Real.sqrt f.leadingCoeff)) * A
  have fac : F = g * g.map (starRingEnd ℂ) := by
    have e := sp.eq_prod_roots
    rw [ht, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at e
    unfold F at e
    rw [leadingCoeff_map_of_injective i.injective] at e
    refine e.trans ?_
    have sqr : i f.leadingCoeff = i (Real.sqrt f.leadingCoeff)^2 := by
      rw [← map_pow, Real.sq_sqrt lc]
    rw [sqr, map_pow]
    simp only [g, A, Polynomial.map_mul, map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Function.comp_def, Polynomial.map_sub, map_X, i, Complex.ofRealHom_eq_coe,
      Complex.conj_ofReal]
    ring
  obtain ⟨u,v,h⟩ := splitParts g
  refine ⟨u,v, Polynomial.map_injective i i.injective ?_⟩
  change F = _
  rw [fac,h,Polynomial.map_add, realMap, Polynomial.map_mul, map_C, realMap,
    Complex.conj_I, map_neg, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_pow]
  have hi : C Complex.I ^ 2 = (-1 : ℂ[X]) := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  unfold i
  linear_combination -(v.map Complex.ofRealHom)^2 * hi

end Arche.Lessons.PolynomialRoots.SumSquares
