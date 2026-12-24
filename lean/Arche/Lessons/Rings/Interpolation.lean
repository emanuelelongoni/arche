import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Arche.Interpolation
open Polynomial Finset
variable {K : Type*} [Field K] {n : ℕ}

theorem polynomialCRT (m q : Fin n → K[X])
    (cop : Pairwise fun i j => IsCoprime (m i) (m j)) :
    (∃ p : K[X], ∀ i, m i ∣ p - q i) ∧
    ∀ p r : K[X], (∀ i, m i ∣ p - q i) → (∀ i, m i ∣ r - q i) →
      (∏ i, m i) ∣ p-r := by
  let other (i : Fin n) := ∏ j ∈ univ.erase i, m j
  have hc : ∀ i, IsCoprime (other i) (m i) :=
    fun i => IsCoprime.prod_left fun _ hj => cop (mem_erase.mp hj).1
  choose u v huv using (show ∀ i, ∃ u v, u * other i + v * m i = 1 from hc)
  let t (i : Fin n) := q i * (u i * other i)
  constructor
  · refine ⟨∑ i, t i, fun i => ?_⟩
    rw [← sum_erase_add univ t (mem_univ i),add_sub_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro j hj
      have h : m i ∣ other j :=
        dvd_prod_of_mem m (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ i⟩)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
    · refine ⟨-(q i * v i),?_⟩
      change q i * (u i * other i) - q i = _
      rw [eq_sub_of_add_eq (huv i)]
      ring
  · intro p r hp hr
    apply Fintype.prod_dvd_of_coprime cop
    intro i
    simpa using dvd_sub (hp i) (hr i)

theorem shift (m q : Fin n → K[X]) (p h : K[X]) (hp : ∀ i, m i ∣ p - q i) :
    ∀ i, m i ∣ p + (∏ j, m j)*h - q i := by
  intro i
  rw [add_sub_right_comm]
  exact dvd_add (hp i) (dvd_mul_of_dvd_left (dvd_prod_of_mem m (mem_univ i)) _)

theorem value (p : K[X]) (a b : K) :
    p.eval a = b ↔ X - C a ∣ p - C b := by
  rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero]

theorem interpolate (hn : 0 < n) (a b : Fin n → K) (ha : Function.Injective a) :
    ∃! p : K[X], p.natDegree < n ∧ ∀ i, p.eval (a i) = b i := by
  let m := fun i => X - C (a i)
  let M := ∏ i, m i
  have cop : Pairwise fun i j => IsCoprime (m i) (m j) :=
    fun _ _ h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne (ha.ne h)).isUnit
  have d : M.natDegree = n := by
    rw [show M = ∏ i, m i from rfl, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
    simp
  obtain ⟨⟨p,hp⟩,unique⟩ := polynomialCRT m (fun i => C (b i)) cop
  have hd : (p % M).natDegree < n :=
    (natDegree_mod_lt p (show M.natDegree ≠ 0 by omega)).trans_eq d
  have he : ∀ i, m i ∣ p % M - C (b i) := by
    intro i
    have h : m i ∣ M := dvd_prod_of_mem m (mem_univ i)
    rw [EuclideanDomain.mod_eq_sub_mul_div,sub_right_comm]
    exact dvd_sub (hp i) (dvd_mul_of_dvd_left h _)
  refine ⟨p % M,⟨hd,fun i => (value _ _ _).mpr (he i)⟩,?_⟩
  rintro r ⟨hr,hr'⟩
  have u : M ∣ r - p % M := unique _ _ (fun i => (value _ _ _).mp (hr' i)) he
  apply sub_eq_zero.mp
  by_contra h
  have small := lt_of_le_of_lt (natDegree_sub_le r (p % M)) (max_lt hr hd)
  exact small.not_ge (d ▸ natDegree_le_of_dvd u h)

theorem minimal (hn : 0 < n) (a b : Fin n → K) (ha : Function.Injective a)
    {p r : K[X]} (hp : p.natDegree < n)
    (vp : ∀ i, p.eval (a i) = b i) (vr : ∀ i, r.eval (a i) = b i)
    (hne : r ≠ p) : n ≤ r.natDegree :=
  le_of_not_gt fun h => hne ((interpolate hn a b ha).unique ⟨h,vr⟩ ⟨hp,vp⟩)

noncomputable def otherFactors (a : Fin n → K) (i : Fin n) : K[X] :=
  ∏ j ∈ univ.erase i, (X - C (a j))

noncomputable def basis (a : Fin n → K) (i : Fin n) : K[X] :=
  C ((otherFactors a i).eval (a i))⁻¹ * otherFactors a i

noncomputable def formula (a b : Fin n → K) : K[X] := ∑ i, C (b i) * basis a i

theorem lagrange (hn : 0 < n) (a b : Fin n → K) (ha : Function.Injective a) :
    (∀ i, (otherFactors a i).eval (a i) ≠ 0) ∧
    (∀ i j, (basis a i).eval (a j) = if j = i then 1 else 0) ∧
    (formula a b).natDegree < n ∧ (∀ j, (formula a b).eval (a j) = b j) ∧
    ∀ p : K[X], p.natDegree < n → (∀ i, p.eval (a i) = b i) → p = formula a b := by
  have nz : ∀ i, (otherFactors a i).eval (a i) ≠ 0 := by
    intro i
    rw [otherFactors,eval_prod,prod_ne_zero_iff]
    intro j hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero_of_ne (ha.ne (mem_erase.mp hj).1.symm)
  have delta : ∀ i j, (basis a i).eval (a j) = if j = i then 1 else 0 := by
    intro i j
    rw [basis,eval_mul,eval_C]
    split
    · subst j; exact inv_mul_cancel₀ (nz i)
    · rename_i h
      have zero : (otherFactors a i).eval (a j) = 0 := by
        rw [otherFactors,eval_prod]
        apply prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩)
        simp
      rw [zero,mul_zero]
  have low : (formula a b).natDegree < n := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n-1) ?_) (by omega)
    intro i _
    refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    rw [otherFactors,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (a j))]
    simp
  have vals : ∀ j, (formula a b).eval (a j) = b j := by
    intro j
    simp [formula, eval_finsetSum,delta]
  refine ⟨nz,delta,low,vals,fun p hp hv => ?_⟩
  exact (interpolate hn a b ha).unique ⟨hp,hv⟩ ⟨low,vals⟩

theorem firstExample :
    let p : ℝ[X] := -2*X^2+9*X-5
    ((1:ℝ)-2)*(1-3) = 2 ∧ ((2:ℝ)-1)*(2-3) = -1 ∧ ((3:ℝ)-1)*(3-2) = 2 ∧
    p = (X-2)*(X-3)-5*(X-1)*(X-3)+2*(X-1)*(X-2) ∧
    p.eval 1 = 2 ∧ p.eval 2 = 5 ∧ p.eval 3 = 4 := by
  intro p
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · dsimp [p]; ring
  all_goals norm_num [p,eval_add,eval_sub,eval_mul,eval_pow]

theorem exercise :
    let p : ℝ[X] := 3*X^2-32*X+86
    ((5:ℝ)-6)*(5-7) = 2 ∧ ((6:ℝ)-5)*(6-7) = -1 ∧ ((7:ℝ)-5)*(7-6) = 2 ∧
    p = C ((2:ℝ)⁻¹)*((X-6)*(X-7)-4*(X-5)*(X-7)+9*(X-5)*(X-6)) ∧
    p.eval 5 = 1 ∧ p.eval 6 = 2 ∧ p.eval 7 = 9 := by
  intro p
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · have h : (X-6)*(X-7)-4*(X-5)*(X-7)+9*(X-5)*(X-6) = C (2:ℝ)*p := by
      rw [map_ofNat]; dsimp [p]; ring
    rw [h,← mul_assoc,← map_mul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),map_one,one_mul]
  all_goals norm_num [p,eval_add,eval_sub,eval_mul,eval_pow]

theorem exerciseClass (r : ℝ[X]) :
    let p : ℝ[X] := 3*X^2-32*X+86
    let M : ℝ[X] := (X-C 5)*(X-C 6)*(X-C 7)
    (r.eval 5 = 1 ∧ r.eval 6 = 2 ∧ r.eval 7 = 9 ↔ M ∣ r-p) ∧
    p.natDegree ≤ 2 ∧ (M ∣ r-p → r.natDegree ≤ 2 → r = p) := by
  intro p M
  obtain ⟨_,_,_,_,h5,h6,h7⟩ := exercise
  have hp : p.natDegree ≤ 2 := by
    dsimp [p]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact (natDegree_mul_le).trans (by simp [natDegree_pow])
      · exact (natDegree_mul_le).trans (by simp)
    · simp
  refine ⟨?_,hp,?_⟩
  · have c56 : IsCoprime (X-C (5:ℝ)) (X-C 6) :=
      isCoprime_X_sub_C_of_isUnit_sub (show (5:ℝ)-6 ≠ 0 by norm_num).isUnit
    have c57 : IsCoprime (X-C (5:ℝ)) (X-C 7) :=
      isCoprime_X_sub_C_of_isUnit_sub (show (5:ℝ)-7 ≠ 0 by norm_num).isUnit
    have c67 : IsCoprime (X-C (6:ℝ)) (X-C 7) :=
      isCoprime_X_sub_C_of_isUnit_sub (show (6:ℝ)-7 ≠ 0 by norm_num).isUnit
    have eq (a : ℝ) : X-C a ∣ r-p ↔ r.eval a = p.eval a := by
      rw [dvd_iff_isRoot, IsRoot, eval_sub, sub_eq_zero]
    change p.eval 5 = 1 at h5
    change p.eval 6 = 2 at h6
    change p.eval 7 = 9 at h7
    rw [← h5,← h6,← h7,← eq,← eq,← eq]
    constructor
    · rintro ⟨a,b,c⟩
      exact (c57.mul_left c67).mul_dvd (c56.mul_dvd a b) c
    · intro u
      exact ⟨dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) u),
        dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) u),
        dvd_trans (dvd_mul_left _ _) u⟩
  · intro h hr
    apply sub_eq_zero.mp
    by_contra hn
    have d : M.natDegree = 3 := by
      dsimp [M]
      rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
      simp
    have low := (natDegree_sub_le r p).trans (max_le hr hp)
    have high := natDegree_le_of_dvd h hn
    omega

end Arche.Interpolation
