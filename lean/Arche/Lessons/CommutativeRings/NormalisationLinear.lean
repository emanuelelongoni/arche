import Mathlib

namespace Arche.Lessons.CommutativeRings.NormalisationLinear

open MvPolynomial
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}

lemma root (D : Subalgebra K A) (z : Fin n → A) (hz : ∀ i, IsIntegral D (z i))
    (t : A) (p : Polynomial (MvPolynomial (Fin n) K))
    (u : IsUnit p.leadingCoeff) (h : Polynomial.aevalTower (aeval z) t p = 0) :
    IsIntegral D t := by
  let B := integralClosure D A
  let b : Fin n → B := fun i => ⟨z i,hz i⟩
  let ψ : MvPolynomial (Fin n) K →ₐ[K] B := aeval b
  have e : (algebraMap B A).comp ψ.toRingHom = (aeval z).toRingHom := by
    have eq : (B.val.restrictScalars K).comp ψ = aeval z := by
      ext i
      simp [ψ,b]
    exact congrArg AlgHom.toRingHom eq
  apply isIntegral_trans (A := B)
  refine ⟨_, (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u).map ψ.toRingHom, ?_⟩
  rw [Polynomial.eval₂_map, e]
  change Polynomial.aevalTower (aeval z) t (u.unit⁻¹.val • p) = 0
  rw [Polynomial.smul_eq_C_mul, map_mul, h, mul_zero]

section
variable {ι R : Type*} [CommRing R] [Algebra K R]
open Polynomial

lemma product (P : ι → Polynomial R) (hp : ∀ i, (P i).natDegree ≤ 1)
    (d : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, P i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, P i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (P i).coeff 1 ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have h : (P i ^ d i).natDegree ≤ d i := by
      simpa using natDegree_pow_le_of_le (d i) (hp i)
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add h ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h ih.1, ih.2]
    congr 1
    simpa using coeff_pow_of_natDegree_le (m := d i) (hp i)

lemma topPart (f : MvPolynomial ι K) (P : ι → Polynomial R) (c : ι → K)
    (hp : ∀ i, (P i).natDegree ≤ 1) (hc : ∀ i, (P i).coeff 1 = algebraMap K R (c i))
    (hne : MvPolynomial.eval c (homogeneousComponent f.totalDegree f) ≠ 0) :
    IsUnit (MvPolynomial.aeval P f).leadingCoeff := by
  classical
  let m := f.totalDegree
  let q := fun d => MvPolynomial.aeval P (MvPolynomial.monomial d (f.coeff d))
  have eq : MvPolynomial.aeval P f = ∑ d ∈ f.support, q d := by
    unfold q
    rw [← map_sum, support_sum_monomial_coeff]
  have bound (d : ι →₀ ℕ) : (q d).natDegree ≤ d.degree := by
    unfold q
    rw [MvPolynomial.aeval_monomial, IsScalarTower.algebraMap_apply K R (Polynomial R),
      Polynomial.algebraMap_eq]
    exact (natDegree_C_mul_le _ _).trans (product P hp d d.support).1
  have deg : (MvPolynomial.aeval P f).natDegree ≤ m := by
    rw [eq]
    exact natDegree_sum_le_of_forall_le _ _ fun d hd => (bound d).trans (le_totalDegree hd)
  have he : (MvPolynomial.aeval P f).coeff m =
      algebraMap K R (MvPolynomial.eval c (homogeneousComponent m f)) := by
    rw [eq, finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rw [← h]
      unfold q
      rw [MvPolynomial.aeval_monomial, IsScalarTower.algebraMap_apply K R (Polynomial R),
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, MvPolynomial.eval_monomial, map_mul]
      change _ * (∏ i ∈ d.support, P i ^ d i).coeff (∑ i ∈ d.support, d i) =
        _ * algebraMap K R (∏ i ∈ d.support, c i ^ d i)
      rw [(product P hp d d.support).2, map_prod]
      simp_rw [hc,map_pow]
    · exact coeff_eq_zero_of_natDegree_lt ((bound d).trans_lt
        (lt_of_le_of_ne (le_totalDegree hd) h))
  have u : IsUnit ((MvPolynomial.aeval P f).coeff m) := he.symm ▸
    (isUnit_iff_ne_zero.mpr hne).map (algebraMap K R)
  nontriviality R
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero deg u.ne_zero]
  exact u
end

variable [Infinite K]

lemma direction (f : MvPolynomial (Fin (n+1)) K) (hf : f ≠ 0) :
    ∃ c : Fin (n+1) → K, c 0 = 1 ∧ eval c (homogeneousComponent f.totalDegree f) ≠ 0 := by
  let F := homogeneousComponent f.totalDegree f
  let tail := fun d : Fin (n+1) →₀ ℕ =>
    Finsupp.equivFunOnFinite.symm (fun i : Fin n => d i.succ)
  let b : Fin (n+1) → MvPolynomial (Fin n) K := Fin.cons 1 X
  have term (d : Fin (n+1) →₀ ℕ) :
      aeval b (monomial d (f.coeff d)) = monomial (tail d) (f.coeff d) := by
    rw [monomial_eq,monomial_eq,Finsupp.prod_pow d (fun i => X i),
      Finsupp.prod_pow (tail d) (fun i => X i),Fin.prod_univ_succ]
    simp [b,tail,algebraMap_eq]
  have distinct (d e : Fin (n+1) →₀ ℕ) (hd : d.degree = f.totalDegree)
      (he : e.degree = f.totalDegree) (h : tail d = tail e) : d = e := by
    have hs (i : Fin n) : d i.succ = e i.succ := by
      simpa [tail] using DFunLike.congr_fun h i
    have hh := hd.trans he.symm
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,Fin.sum_univ_succ,
      Fin.sum_univ_succ] at hh
    simp_rw [hs] at hh
    exact Finsupp.ext fun i => by
      cases i using Fin.cases
      · exact Nat.add_right_cancel hh
      · exact hs _
  have hn : aeval b F ≠ 0 := by
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      (fun d => d.degree)
    change f.totalDegree = d.degree at he
    intro h
    unfold F at h
    rw [homogeneousComponent_apply,map_sum] at h
    simp_rw [term] at h
    have hh := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (tail d)) h
    rw [coeff_sum,Finset.sum_eq_single_of_mem d (Finset.mem_filter.mpr ⟨hd,he.symm⟩)] at hh
    · simp [coeff_monomial,mem_support_iff.mp hd] at hh
    · intro e hm hne
      have ne : tail e ≠ tail d := fun h =>
        hne (distinct e d (Finset.mem_filter.mp hm).2 he.symm h)
      simp [coeff_monomial,ne.symm]
  have ex : ∃ a : Fin n → K, aeval a (aeval b F) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun a => by simpa using h a)
  obtain ⟨a,ha⟩ := ex
  refine ⟨fun i => aeval a (b i),by simp [b],?_⟩
  change ((aeval a).comp (aeval b)) F ≠ 0 at ha
  rw [comp_aeval] at ha
  simpa [F] using ha

variable [Nontrivial A]

lemma reduce (x : Fin (n+1) → A) (hd : ¬ AlgebraicIndependent K x) :
    ∃ z : Fin n → A, (∀ i, z i ∈ Submodule.span K (Set.range x)) ∧
      ∀ D : Subalgebra K A, (∀ i, IsIntegral D (z i)) → ∀ i, IsIntegral D (x i) := by
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨f,hf,hn⟩ := hd
  have pos : 0 < f.totalDegree := by
    by_contra! h
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [eq,aeval_C] at hf
    have hz := (algebraMap K A).injective (hf.trans (map_zero _).symm)
    exact hn (eq.trans (by rw [hz,map_zero]))
  obtain ⟨c,hc,he⟩ := direction f (fun h => by simp [h] at pos)
  let z := fun i : Fin n => x i.succ - c i.succ • x 0
  let b : Fin (n+1) → MvPolynomial (Fin n) K := Fin.cons 0 X
  let P := fun i => Polynomial.C (b i) + Polynomial.C (C (c i)) * Polynomial.X
  have hp (i) : (P i).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le _ _ |>.trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hpc (i) : (P i).coeff 1 = algebraMap K (MvPolynomial (Fin n) K) (c i) := by
    simp [P,algebraMap_eq]
  have u := topPart f P c hp hpc he
  have eq : (Polynomial.aevalTower (aeval z) (x 0)).comp (aeval P) = aeval x := by
    ext i
    cases i using Fin.cases <;>
      simp [P,b,z,Polynomial.aevalTower_C,Polynomial.aevalTower_X,hc,Algebra.smul_def]
  refine ⟨z,fun i => Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))),fun D hz => ?_⟩
  have h0 := root D z hz (x 0) _ u ((DFunLike.congr_fun eq f).trans hf)
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have h := (hz i).add (h0.smul (c i.succ))
    simpa [z] using h

lemma inductionStep (x : Fin n → A) :
    ∃ (d : ℕ) (y : Fin d → A), d ≤ n ∧ (¬ AlgebraicIndependent K x → d < n) ∧
      AlgebraicIndependent K y ∧ (∀ i, y i ∈ Submodule.span K (Set.range x)) ∧
      ∀ D : Subalgebra K A, (∀ i, IsIntegral D (y i)) → ∀ i, IsIntegral D (x i) := by
  induction n with
  | zero =>
    exact ⟨0,x,le_rfl,fun hn => (hn algebraicIndependent_empty_type).elim,
      algebraicIndependent_empty_type,fun i => Submodule.subset_span (Set.mem_range_self i),fun _ h => h⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent K x
    · exact ⟨_,x,le_rfl,fun hn => (hn h).elim,h,fun i => Submodule.subset_span (Set.mem_range_self i),fun _ h => h⟩
    obtain ⟨z,hspan,hz⟩ := reduce x h
    obtain ⟨d,y,hd,_,hy,hlin,ht⟩ := ih z
    refine ⟨d,y,by omega,fun _ => by omega,hy,?_,fun D h => hz D (ht D h)⟩
    have hle : Submodule.span K (Set.range z) ≤ Submodule.span K (Set.range x) :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hspan j)
    exact fun i => hle (hlin i)

/-- ring.comm.normalisation-linear.proof -/
theorem normalise (x : Fin n → A) (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ (d : ℕ) (y : Fin d → A), d ≤ n ∧ (¬ AlgebraicIndependent K x → d < n) ∧
      AlgebraicIndependent K y ∧ (∀ i, y i ∈ Submodule.span K (Set.range x)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) A := by
  obtain ⟨d,y,hd,hs,hy,hlin,ht⟩ := inductionStep (K := K) x
  let D := Algebra.adjoin K (Set.range y)
  have h := ht D (fun i => isIntegral_algebraMap
    (x := (⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : D)))
  have le : Algebra.adjoin K (Set.range x) ≤ (integralClosure D A).restrictScalars K :=
    Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact h i)
  rw [hx] at le
  exact ⟨d,y,hd,hs,hy,hlin,⟨fun a => le (Algebra.mem_top)⟩⟩


end Arche.Lessons.CommutativeRings.NormalisationLinear
