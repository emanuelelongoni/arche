import Mathlib
open Matrix Finset Equiv
namespace Arche.Lessons.Exterior.Vandermonde
variable {n m : ℕ} {R : Type*} [CommRing R]
open Polynomial
noncomputable section

def delta (x : Fin n → R) := ∏ j, ∏ i ∈ Iio j, (x j - x i)

lemma changeBasis (x : Fin n → R) (p : Fin n → R[X])
    (hm : ∀ j, (p j).Monic) (hd : ∀ j, (p j).natDegree = j.val) :
    (vandermonde x).det = (of fun i j => (p j).eval (x i)).det := by
  let V := vandermonde x
  let W := of fun i j => (p j).eval (x i)
  let stage := fun k : ℕ => of fun i (j : Fin n) => if j.val < k then V i j else W i j
  have values := eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x p
    (fun j => (hd j).le)
  have change (k : ℕ) (hk : k < n) : (stage k).det = (stage (k+1)).det := by
    let j : Fin n := ⟨k,hk⟩
    let c := fun i : Fin n => (p j).coeff i
    have diag : c j = 1 := by
      unfold c
      rw [← hd j]
      exact hm j
    have col (i) : W i j = ∑ r, c r • stage (k+1) i r := by
      unfold W
      rw [values, Matrix.mul_apply]
      apply sum_congr rfl
      intro r _
      by_cases h : r.val < k+1
      · simp [stage,h,c,V,mul_comm]
      · have zero : (p j).coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hd]; simp [j]; omega)
        simp [c,zero]
    have replace : stage k = (stage (k+1)).updateCol j
        (fun i => ∑ r, c r • stage (k+1) i r) := by
      ext i r
      by_cases e : r = j
      · subst r
        rw [updateCol_self, ← col]
        simp [stage,j]
      · rw [updateCol_ne e]
        have ne : r.val ≠ k := fun h => e (Fin.ext h)
        simp only [stage,of_apply,show (r.val < k+1) ↔ (r.val < k) by omega]
    rw [replace,det_updateCol_sum,diag,one_smul]
  have chain (k) (hk : k ≤ n) : (stage k).det = (stage 0).det := by
    induction k with
    | zero => rfl
    | succ k ih => exact (change k hk).symm.trans (ih (by omega))
  simpa [stage, V, W,vandermonde] using chain n le_rfl

lemma degreeProduct [Nontrivial R] (x : Fin n → R) (s : Finset (Fin n)) :
    (∏ i ∈ s, (X - C (x i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

/-- lin.exterior.vandermonde.proof-by-monic-polynomials -/
theorem monicProof (x : Fin n → R) : (vandermonde x).det = delta x := by
  nontriviality R
  let p := fun j => ∏ i ∈ Iio j, (X - C (x i))
  have hd (j : Fin n) : (p j).natDegree = j.val := by
    rw [show p j = _ from rfl, degreeProduct, Fin.card_Iio]
  rw [changeBasis x p (fun j => monic_prod_X_sub_C x _) hd]
  have tri : (of fun i j => (p j).eval (x i)).IsLowerTriangular := by
    intro i j h
    simp only [p,of_apply,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_Iio.mpr h) (sub_self _)
  rw [det_of_isLowerTriangular _ tri]
  simp [delta,p,eval_prod]

abbrev Letters (n : ℕ) := MvPolynomial (Fin n) ℤ
def v (i : Fin n) : Letters n := MvPolynomial.X i

lemma linearPrime (i j : Fin n) (h : i < j) : Prime (v j - v i) := by
  let f := MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* Letters n)
    (fun k => if k = j then v j + v i else v k)
  let g := MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* Letters n)
    (fun k => if k = j then v j - v i else v k)
  have inv : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext (by simp [g,f])
    intro k
    by_cases e : k = j <;> simp [f,g,v,e,h.ne]
  apply comap_prime f g (fun a => DFunLike.congr_fun inv a)
  simpa [f,v,h.ne] using (MvPolynomial.prime_X (R := ℤ) (i := j))

lemma factors (n : ℕ) : delta (@v n) ∣ (vandermonde (@v n)).det := by
  unfold delta
  rw [prod_sigma']
  apply prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    obtain ⟨j,i⟩ := p
    obtain ⟨l,k⟩ := q
    simp only [mem_coe,mem_sigma,mem_univ,true_and,mem_Iio] at hp hq
    apply (linearPrime i j hp).irreducible.isRelPrime_iff_not_dvd.mpr
    intro d
    let r := fun t => if t = j then i else t
    change v j - v i ∣ v l - v k at d
    have eq := map_dvd (MvPolynomial.rename r (R := ℤ)) d
    simp only [v,map_sub,MvPolynomial.rename_X,show r j = r i by simp [r],
      sub_self,zero_dvd_iff,sub_eq_zero] at eq
    have same := MvPolynomial.X_injective eq
    unfold r at same
    apply ne
    split_ifs at same <;> simp_all; omega
  · rintro ⟨j,i⟩ hp
    simp only [mem_sigma,mem_univ,true_and,mem_Iio] at hp
    let I := Ideal.span ({v j - v i} : Set (Letters n))
    let f := Ideal.Quotient.mk I
    have eq : f (v j) = f (v i) := by
      rw [← sub_eq_zero,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change v j - v i ∣ _
    rw [← Ideal.mem_span_singleton]
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    rw [RingHom.map_det]
    apply det_zero_of_row_eq hp.ne'
    funext k
    change f (v j ^ k.val) = f (v i ^ k.val)
    rw [map_pow,map_pow,eq]

lemma productDegree {α : Type} (s : Finset α) (f : α → Letters n)
    (h : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert ha,sum_insert ha,MvPolynomial.totalDegree_mul_of_isDomain
      h.1 (prod_ne_zero_iff.mpr h.2),ih h.2]

lemma deltaDegree (n : ℕ) : (delta (@v n)).totalDegree = ∑ i : Fin n, i.val := by
  have nz (j : Fin n) (i) (hi : i ∈ Iio j) : v j - v i ≠ 0 :=
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne (mem_Iio.mp hi).ne')
  unfold delta
  rw [productDegree _ _ (fun j _ => prod_ne_zero_iff.mpr (nz j))]
  apply sum_congr rfl
  intro j _
  rw [productDegree _ _ (nz j)]
  calc
    _ = ∑ _i ∈ Iio j, 1 := by
      apply sum_congr rfl
      intro i hi
      have le := MvPolynomial.totalDegree_sub (v j) (v i)
      simp [v] at le
      have non : (v j - v i).totalDegree ≠ 0 := by
        intro h
        have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
        apply nz j i hi
        rw [eq]
        rw [show (v j - v i).coeff 0 = 0 by simp [v], map_zero]
      exact le.antisymm (Nat.one_le_iff_ne_zero.mpr non)
    _ = _ := by simp

lemma constantFactor (n : ℕ) : ∃ c : ℤ, (vandermonde (@v n)).det =
    MvPolynomial.C c * delta (@v n) := by
  have bound : (vandermonde (@v n)).det.totalDegree ≤ ∑ i : Fin n, i.val := by
    rw [det_apply']
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [show (↑(↑(Perm.sign σ) : ℤ) : Letters n) = MvPolynomial.C (↑(Perm.sign σ) : ℤ) by simp,
      MvPolynomial.totalDegree_C,zero_add]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    simp [vandermonde_apply,v]
  obtain ⟨q,hq⟩ := factors n
  by_cases z : q = 0
  · exact ⟨0,by simp [hq,z]⟩
  have nz : delta (@v n) ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (MvPolynomial.X_injective.ne (mem_Iio.mp hi).ne')
  rw [hq,MvPolynomial.totalDegree_mul_of_isDomain nz z,deltaDegree] at bound
  exact ⟨q.coeff 0,by rw [hq,← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (show q.totalDegree = 0 by omega),mul_comm]⟩

lemma specialize (c : ℤ)
    (h : (vandermonde (@v n)).det = MvPolynomial.C c * delta (@v n))
    (x : Fin n → R) : (vandermonde x).det = (c : R) * delta x := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have spec : f.mapMatrix (vandermonde (@v n)) = vandermonde x := by
    ext i j
    simp [v,f,vandermonde_apply]
  rw [← spec,← RingHom.map_det,h,map_mul,show f (MvPolynomial.C c) = (c : R) by rw [show (MvPolynomial.C c : Letters n) = ↑c by simp, map_intCast]]
  simp [delta,v,f]

-- The highest power of the last letter forces the final diagonal entry.
lemma comparison (c : ℤ)
    (h : (vandermonde (@v (n+1))).det = MvPolynomial.C c * delta (@v (n+1))) :
    (vandermonde (@v n)).det = MvPolynomial.C c * delta (@v n) := by
  let x := @v n
  let y : Fin (n+1) → (Letters n)[X] := Fin.snoc (fun i => C (x i)) X
  let l := Fin.last n
  let M := vandermonde y
  have left : M.det.coeff n = (vandermonde x).det := by
    rw [det_succ_row _ l,finsetSum_coeff,sum_eq_single l]
    · have diag : M.submatrix l.succAbove l.succAbove = C.mapMatrix (vandermonde x) := by
        ext i j
        simp [M,y,l,vandermonde_apply]
      rw [diag,← RingHom.map_det]
      have sign : (-1 : (Letters n)[X]) ^ (l.val + l.val) = 1 :=
        by
          have s : (-1 : ℤ) ^ (l.val + l.val) = 1 :=
            (show Even (l.val + l.val) from ⟨_,rfl⟩).neg_one_pow
          simpa only [map_pow,map_neg,map_one] using
            congrArg (Int.castRingHom ((Letters n)[X])) s
      rw [sign,one_mul,show M l l = X ^ n by simp [M,y,l,vandermonde_apply],
        mul_comm,coeff_C_mul_X_pow]
      simp
    · intro j _ hj
      let W : Matrix (Fin n) (Fin n) (Letters n) :=
        of fun i k => x i ^ (j.succAbove k).val
      have minor : M.submatrix l.succAbove j.succAbove = C.mapMatrix W := by
        ext i k
        simp [M,y,l,vandermonde_apply,W]
      rw [minor,← RingHom.map_det,mul_right_comm]
      have ne : n ≠ j.val := fun e => hj (Fin.ext e.symm)
      rw [show M l j = X ^ j.val by simp [M,y,l,vandermonde_apply],
        ← map_one (C : Letters n →+* (Letters n)[X]),← map_neg,← map_pow,← map_mul,
        coeff_C_mul_X_pow]
      simp [ne]
    · simp
  let P := ∏ i, (X - C (x i))
  have split : delta y = C (delta x) * P := by
    unfold delta
    rw [Fin.prod_univ_castSucc]
    simp [y,Fin.prod_Iio_castSucc,Fin.Iio_last_eq_map,prod_map,P]
  have degree : P.natDegree = n := by simp [P]
  have mon : P.Monic := monic_prod_X_sub_C x _
  have top : P.coeff n = 1 := (congrArg P.coeff degree.symm).trans mon.coeff_natDegree
  rw [← left,show M.det = _ from specialize c h y,split,
    show (c : (Letters n)[X]) = C (MvPolynomial.C c) by simp,← mul_assoc,← map_mul,
    coeff_C_mul,top,mul_one]

lemma constantOne (c : ℤ)
    (h : (vandermonde (@v n)).det = MvPolynomial.C c * delta (@v n)) : c = 1 := by
  induction n with
  | zero =>
    have e := specialize c h (fun _ => (0 : ℤ))
    simpa [delta] using e.symm
  | succ n ih => exact ih (comparison c h)

/-- lin.exterior.vandermonde.proof-by-divisibility -/
theorem divisibility (x : Fin n → R) : (vandermonde x).det = delta x := by
  obtain ⟨c,h⟩ := constantFactor n
  simpa [constantOne c h] using specialize c h x

/-- The field corollary of both lin.exterior.vandermonde proofs. -/
theorem invertible {K : Type*} [Field K] (x : Fin n → K) :
    IsUnit (vandermonde x) ↔ Function.Injective x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, monicProof, delta]
  simp only [prod_ne_zero_iff, mem_univ, forall_true_left, mem_Iio, sub_ne_zero]
  constructor
  · intro h i j e
    rcases lt_trichotomy i j with l|r|l
    · exact (h j i l e.symm).elim
    · exact r
    · exact (h i j l e).elim
  · exact fun h _ _ l => h.ne l.ne'

end
end Arche.Lessons.Exterior.Vandermonde
