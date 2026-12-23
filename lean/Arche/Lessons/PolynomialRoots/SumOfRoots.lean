import Mathlib

namespace Arche.Lessons.PolynomialRoots.SumOfRoots
open Polynomial
variable {K L : Type*} [Field K] [Field L]

noncomputable def shift (g : K[X]) : K[X][X] :=
  (g.map C).comp (C X - X)

noncomputable def answer (f g : K[X]) : K[X] :=
  resultant (f.map C) (shift g) f.natDegree (shift g).natDegree

set_option maxHeartbeats 800000 in
private lemma product (f g : K[X]) (hf : f.Monic) (i : K →+* L)
    (hs : (f.map i).Splits) :
    (answer f g).map i =
      ((f.map i).roots.map fun a => (g.map i).comp (X - C a)).prod := by
  let j := Polynomial.mapRingHom i
  have e : (f.map C).map j = (f.map i).map C := by
    rw [map_map, map_map]
    congr 1
    ext x
    simp [j]
  have sub (a : L) : eval (C a) ((shift g).map j) = (g.map i).comp (X - C a) := by
    unfold shift
    rw [map_comp, eval_comp, map_map]
    simp only [Polynomial.map_sub, map_C, map_X, eval_sub, eval_C, eval_X]
    have eq : j.comp (C : K →+* K[X]) = (C : L →+* L[X]).comp i := by
      ext x
      simp [j]
    rw [eq, ← map_map, eval_map]
    rw [show j X = X by simp [j]]
    rfl
  unfold answer
  change j _ = _
  rw [← resultant_map_map, e]
  have deg : ((f.map i).map C).natDegree = f.natDegree := by
    rw [(hf.map i).natDegree_map, hf.natDegree_map]
  have splitC : ((f.map i).map (C : L →+* L[X])).Splits := hs.map (C : L →+* L[X])
  have h := resultant_eq_prod_eval ((f.map i).map (C : L →+* L[X])) ((shift g).map j)
    (shift g).natDegree (natDegree_map_le (p := shift g) (f := j)) splitC
  rw [deg, ((hf.map i).map C).leadingCoeff, one_pow, one_mul,
    hs.roots_map_of_injective C_injective, Multiset.map_map] at h
  simpa only [Function.comp_def, sub] using h

/-- x.ring.roots.sum-of-roots.solution, determinant and the selected pair of roots. -/
theorem sumRoot (f g : K[X]) (hf : f.Monic) (hg : g.Monic) (i : K →+* L)
    (a b : L) (ha : eval a (f.map i) = 0) (hb : eval b (g.map i) = 0) :
    (answer f g).Monic ∧ eval (a+b) ((answer f g).map i) = 0 := by
  let j := algebraMap L (AlgebraicClosure L)
  have e := product f g hf (j.comp i) (IsAlgClosed.splits _)
  rw [← map_map, ← map_map, ← map_map] at e
  constructor
  · rw [← monic_map_iff (f := i), ← monic_map_iff (f := j), e]
    exact monic_multiset_prod_of_monic _ _ fun x _ => ((hg.map i).map j).comp_X_sub_C x
  apply j.injective
  rw [← eval_map_apply, e, eval_multiset_prod, Multiset.map_map, map_zero]
  apply Multiset.prod_eq_zero
  refine Multiset.mem_map.mpr ⟨j a, ?_, ?_⟩
  · rw [mem_roots ((hf.map i).map j).ne_zero, IsRoot.def, eval_map_apply, ha, map_zero]
  · simp [eval_comp, eval_map_apply, hb]

/-- x.ring.roots.sum-of-roots.solution, the two factors for the square roots. -/
theorem quartic (x : ℝ) :
    ((x - √2)^2 - 3) * ((x + √2)^2 - 3) = x^4 - 10*x^2 + 1 ∧
    (√2 + √3)^4 - 10*(√2 + √3)^2 + 1 = 0 := by
  have calcQ (t : ℝ) : ((t - √2)^2 - 3) * ((t + √2)^2 - 3) =
      t^4 - 10*t^2 + 1 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linear_combination (2 * t^2 * (-1) + (√2)^2 - 4) * h
  refine ⟨calcQ x, ?_⟩
  rw [← calcQ, add_sub_cancel_left, Real.sq_sqrt (by norm_num), sub_self, zero_mul]


/-- x.ring.roots.sum-of-roots.solution, explicit double product with multiplicities. -/
theorem doubleProduct (f g : K[X]) (hf : f.Monic) (hg : g.Monic) (i : K →+* L)
    (sf : (f.map i).Splits) (sg : (g.map i).Splits) :
    (answer f g).map i = ((f.map i).roots.map fun a =>
      ((g.map i).roots.map fun b => X - C a - C b).prod).prod := by
  rw [product f g hf i sf]
  have e (a : L) : (g.map i).comp (X - C a) =
      ((g.map i).roots.map fun b => X - C a - C b).prod := by
    conv_lhs => lhs; rw [sg.eq_prod_roots_of_monic (hg.map i)]
    simp [multiset_prod_comp]
  simp_rw [e]

/-- x.ring.roots.sum-of-roots.solution, factoring both inputs and expanding the output. -/
theorem squareRoots :
    (X^2 - 2 : ℝ[X]) = (X-C (√2))*(X+C (√2)) ∧
    (X^2 - 3 : ℝ[X]) = (X-C (√3))*(X+C (√3)) ∧
    ((X-C (√2))^2-3)*((X+C (√2))^2-3) = X^4-10*X^2+1 := by
  have two : C (√2)^2 = (2 : ℝ[X]) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have three : C (√3)^2 = (3 : ℝ[X]) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  refine ⟨?_,?_,?_⟩
  · linear_combination two
  · linear_combination three
  · linear_combination (-2*X^2 + C (√2)^2 - 4) * two

end Arche.Lessons.PolynomialRoots.SumOfRoots
