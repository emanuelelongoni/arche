import Mathlib

namespace Arche.Lessons.Galois.Pythagoras

open Complex
open scoped ComplexConjugate

noncomputable def gauss (m n : ℚ) : ℂ := m + n * I

/-- fld.galois.eg-pythagoras. Conjugate product and the explicit Noether sum. -/
theorem weighted (u v : ℚ) (h : u^2 + v^2 = 1) :
    gauss u v * conj (gauss u v) = 1 ∧
    ∃ m n : ℚ, (m ≠ 0 ∨ n ≠ 0) ∧ gauss u v = gauss m n / conj (gauss m n) ∧
      (gauss u v ≠ -1 → gauss m n = 1 + gauss u v) := by
  have norm : gauss u v * conj (gauss u v) = 1 := by
    apply Complex.ext <;> simp [gauss]
    · exact_mod_cast (show u*u + v*v = 1 by nlinarith)
    · ring
  refine ⟨norm,?_⟩
  by_cases e : gauss u v = -1
  · refine ⟨0,1,Or.inr one_ne_zero,?_,fun h' => (h' e).elim⟩
    rw [e]
    simp [gauss]
  have nz : 1 + gauss u v ≠ 0 := by rwa [add_comm, Ne, add_eq_zero_iff_eq_neg]
  have sum : gauss (1+u) v = 1 + gauss u v := by simp [gauss,add_assoc]
  refine ⟨1+u,v,?_,?_,fun _ => sum⟩
  · by_contra! h'
    apply nz
    rw [← sum,h'.1,h'.2]
    simp [gauss]
  · rw [sum,eq_div_iff ((map_ne_zero _).mpr nz),map_add,map_one,mul_add,mul_one,norm,add_comm]

open IntermediateField

/-- fld.galois.eg-pythagoras. The two automorphisms of the Gaussian field. -/
theorem conjugation :
    Nat.card Gal(ℚ⟮I⟯/ℚ) = 2 ∧
    ∃ s : Gal(ℚ⟮I⟯/ℚ), (∀ x, (s x : ℂ) = conj (x : ℂ)) ∧ ∀ t, t = 1 ∨ t = s := by
  classical
  let L := ℚ⟮I⟯
  have cyc := Complex.isPrimitiveRoot_I.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.finiteDimensional {4} ℚ L
  have := IsCyclotomicExtension.isGalois {4} ℚ L
  have card : Nat.card Gal(L/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank,IsCyclotomicExtension.finrank L
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 4))]
    decide
  let s := (Complex.conjAe.restrictScalars ℚ).restrictNormal L
  have act (x : L) : (s x : ℂ) = conj (x : ℂ) :=
    AlgEquiv.restrictNormal_apply L _ x
  have ne : s ≠ 1 := by
    intro eq
    have e := act (AdjoinSimple.gen ℚ I)
    rw [eq] at e
    change I = conj I at e
    have := congrArg Complex.im e
    norm_num at this
  have pair : ({1,s} : Finset Gal(L/ℚ)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_eq_nat_card,card,Finset.card_pair ne.symm]
  refine ⟨card,s,act,fun t => ?_⟩
  have h : t ∈ ({1,s} : Finset Gal(L/ℚ)) := by rw [pair]; exact Finset.mem_univ _
  simpa using h

/-- fld.galois.eg-pythagoras. Norm for arbitrary rational coordinates. -/
theorem conjugateProduct (u v : ℚ) :
    gauss u v * conj (gauss u v) = ((u^2+v^2 : ℚ) : ℂ) := by
  apply Complex.ext <;> simp [gauss,sq]
  ring

private lemma coordinates (x : ℚ⟮I⟯) : ∃ m n : ℚ, (x : ℂ) = gauss m n := by
  refine adjoin_induction ℚ (s := {I}) (motive := fun t _ => ∃ m n : ℚ, t = gauss m n)
    ?_ ?_ ?_ ?_ ?_ x.property
  · rintro _ (rfl : _ = I)
    exact ⟨0,1,by simp [gauss]⟩
  · intro q
    exact ⟨q,0,by simp [gauss]⟩
  · rintro _ _ _ _ ⟨m,n,rfl⟩ ⟨p,q,rfl⟩
    exact ⟨m+p,n+q,by simp [gauss]; ring⟩
  · rintro _ _ ⟨m,n,rfl⟩
    refine ⟨m/(m^2+n^2),-n/(m^2+n^2),?_⟩
    calc
      _ = conj (gauss m n) / (gauss m n * conj (gauss m n)) := by
        by_cases h : gauss m n = 0
        · simp [h]
        rw [eq_div_iff (mul_ne_zero h ((map_ne_zero _).mpr h)),← mul_assoc,inv_mul_cancel₀ h,one_mul]
      _ = _ := by
        rw [conjugateProduct]
        simp [gauss]
        ring
  · rintro _ _ _ _ ⟨m,n,rfl⟩ ⟨p,q,rfl⟩
    refine ⟨m*p-n*q,m*q+n*p,?_⟩
    apply Complex.ext <;> simp [gauss]

private lemma quotient (u v : ℚ) (h : u^2+v^2 = 1) :
    ∃ m n : ℚ, gauss m n ≠ 0 ∧ gauss u v = gauss m n / conj (gauss m n) := by
  classical
  let L := ℚ⟮I⟯
  have cyc := Complex.isPrimitiveRoot_I.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.finiteDimensional {4} ℚ L
  have := IsCyclotomicExtension.isGalois {4} ℚ L
  obtain ⟨card,s,act,all⟩ := conjugation
  have gen (t : Gal(L/ℚ)) : t ∈ Subgroup.zpowers s := by
    rcases all t with rfl|rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  have : IsCyclic Gal(L/ℚ) := ⟨s,gen⟩
  have ne : s ≠ 1 := by
    intro e
    have eq := act (AdjoinSimple.gen ℚ I)
    rw [e] at eq
    change I = conj I at eq
    have := congrArg Complex.im eq
    norm_num at this
  let a : L := ⟨gauss u v, by
    unfold gauss
    exact L.add_mem (L.algebraMap_mem u) (L.mul_mem (L.algebraMap_mem v) (mem_adjoin_simple_self ℚ I))⟩
  have pair : Finset.univ = ({1,s} : Finset Gal(L/ℚ)) := by
    ext t
    simpa using all t
  have norm : Algebra.norm ℚ a = 1 := by
    apply (algebraMap ℚ L).injective
    rw [map_one,Algebra.norm_eq_prod_automorphisms,pair,Finset.prod_pair ne.symm]
    apply L.val.injective
    change gauss u v * (s a : ℂ) = 1
    rw [act]
    rw [show (a : ℂ) = gauss u v from rfl,conjugateProduct,h,Rat.cast_one]
  obtain ⟨b,hb⟩ := groupCohomology.exists_div_of_norm_eq_one gen norm
  obtain ⟨m,n,e⟩ := coordinates b
  refine ⟨m,n,?_,?_⟩
  · rw [← e]
    exact (map_ne_zero L.val).mpr b.ne_zero
  · rw [← e,← act]
    exact congrArg L.val hb.symm

private lemma clearDen (m n : ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ M N : ℤ, d*m = M ∧ d*n = N := by
  refine ⟨m.den * (n.den : ℚ),by positivity,m.num * n.den,n.num * m.den,?_,?_⟩
  · push_cast
    rw [mul_right_comm, mul_comm _ m, Rat.mul_den_eq_num]
  · push_cast
    rw [mul_comm (m.den : ℚ),mul_right_comm,mul_comm _ n,Rat.mul_den_eq_num]

/-- fld.galois.eg-pythagoras. Clear both denominators and compare real and imaginary parts. -/
theorem circle (u v : ℚ) (h : u^2 + v^2 = 1) :
    ∃ M N : ℤ, (M:ℚ)^2 + (N:ℚ)^2 ≠ 0 ∧
      u = ((M:ℚ)^2 - (N:ℚ)^2) / ((M:ℚ)^2 + (N:ℚ)^2) ∧
      v = 2*M*N / ((M:ℚ)^2 + (N:ℚ)^2) := by
  obtain ⟨m,n,ne,e⟩ := quotient u v h
  have nz : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! h'
    simp [gauss,h'.1,h'.2] at ne
  rw [eq_div_iff ((map_ne_zero _).mpr ne)] at e
  have r : u*m - v*(-n) = m := by
    have t := congrArg Complex.re e
    simp [gauss] at t
    simp only [mul_neg,sub_neg_eq_add]
    exact_mod_cast t
  have i : -(u*n) + v*m = n := by
    have t := congrArg Complex.im e
    simp [gauss] at t
    exact_mod_cast t
  obtain ⟨d,hd,M,N,hM,hN⟩ := clearDen m n
  refine ⟨M,N,?_⟩
  rw [← hM,← hN]
  have pos : (d*m)^2 + (d*n)^2 ≠ 0 := by rcases nz with h'|h' <;> positivity
  refine ⟨pos,(eq_div_iff pos).2 ?_,(eq_div_iff pos).2 ?_⟩
  · linear_combination d^2*m*r - d^2*n*i
  · linear_combination d^2*n*r + d^2*m*i

/-- fld.galois.eg-pythagoras. Normalize a triangle and recover its ratios. -/
theorem triangle (x y z : ℤ) (hz : 0 < z) (h : x^2+y^2=z^2) :
    ∃ M N : ℤ, (M:ℚ)^2 + (N:ℚ)^2 ≠ 0 ∧
      (x:ℚ)/z = ((M:ℚ)^2 - (N:ℚ)^2) / ((M:ℚ)^2 + (N:ℚ)^2) ∧
      (y:ℚ)/z = 2*M*N / ((M:ℚ)^2 + (N:ℚ)^2) := by
  apply circle
  rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul]
  exact_mod_cast h

/-- fld.galois.eg-pythagoras. Parameters two and one. -/
theorem threeFourFive : ((2:ℤ)^2-1^2,2*2*1,2^2+1^2) = (3,4,5) := by norm_num

/-- fld.galois.eg-pythagoras. Rationalizing the quotient squares its numerator. -/
theorem rationalize (m n : ℚ) (nz : gauss m n ≠ 0) :
    gauss m n / conj (gauss m n) = gauss m n ^ 2 / ((m^2+n^2 : ℚ) : ℂ) := by
  rw [← conjugateProduct,sq,mul_comm (gauss m n) (conj _),mul_div_mul_right _ _ nz]

/-- fld.galois.eg-pythagoras. Conjugation, the circle, triangle ratios and the example. -/
theorem parametrization :
    (Nat.card Gal(ℚ⟮I⟯/ℚ) = 2 ∧
      ∃ s : Gal(ℚ⟮I⟯/ℚ), (∀ x, (s x : ℂ) = conj (x : ℂ)) ∧ ∀ t, t = 1 ∨ t = s) ∧
    (∀ u v : ℚ, gauss u v * conj (gauss u v) = ((u^2+v^2 : ℚ) : ℂ)) ∧
    (∀ u v : ℚ, u^2+v^2 = 1 →
      (∃ m n : ℚ, (m ≠ 0 ∨ n ≠ 0) ∧ gauss u v = gauss m n / conj (gauss m n) ∧
        (gauss u v ≠ -1 → gauss m n = 1 + gauss u v)) ∧
      ∃ M N : ℤ, (M:ℚ)^2 + (N:ℚ)^2 ≠ 0 ∧
        u = ((M:ℚ)^2 - (N:ℚ)^2) / ((M:ℚ)^2 + (N:ℚ)^2) ∧
        v = 2*M*N / ((M:ℚ)^2 + (N:ℚ)^2)) ∧
    (∀ x y z : ℤ, 0 < z → x^2+y^2=z^2 →
      ∃ M N : ℤ, (M:ℚ)^2 + (N:ℚ)^2 ≠ 0 ∧
        (x:ℚ)/z = ((M:ℚ)^2 - (N:ℚ)^2) / ((M:ℚ)^2 + (N:ℚ)^2) ∧
        (y:ℚ)/z = 2*M*N / ((M:ℚ)^2 + (N:ℚ)^2)) ∧
    ((2:ℤ)^2-1^2,2*2*1,2^2+1^2) = (3,4,5) :=
  ⟨conjugation, conjugateProduct, fun u v h => ⟨(weighted u v h).2,circle u v h⟩,
    triangle, threeFourFive⟩

end Arche.Lessons.Galois.Pythagoras
