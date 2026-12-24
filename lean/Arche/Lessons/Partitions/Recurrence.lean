import Mathlib

namespace Arche.Lessons.Partitions.Recurrence
open PowerSeries Finset
noncomputable section
variable {K : Type*} [Field K]
def denom (c : ℕ → K) (r : ℕ) : K⟦X⟧ :=
  1 - ∑ i ∈ range r, C (c (i+1)) * X^(i+1)

/-- comb.partitions.recurrence.proof (a). Read off the tail of QA and
recover its numerator by truncation, including the zero numerator. -/
theorem recurrence (A : K⟦X⟧) (c : ℕ → K) (r : ℕ) :
    (∀ n ≥ r, coeff n A = ∑ i ∈ range r, c (i+1) * coeff (n-(i+1)) A) ↔
    ∃ P : Polynomial K, P.degree < r ∧ A = (P : K⟦X⟧) * (denom c r)⁻¹ := by
  let Q := denom c r
  have inv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q, denom])
  have tail (n : ℕ) (hn : r ≤ n) : coeff n (Q*A) = 0 ↔
      coeff n A = ∑ i ∈ range r, c (i+1) * coeff (n-(i+1)) A := by
    unfold Q denom
    rw [sub_mul, one_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum]
    apply iff_of_eq
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.le_trans (mem_range.mp hi) hn)]
  constructor
  · intro h
    have eq : (trunc r (Q*A) : K⟦X⟧) = Q*A := by
      ext n
      rw [Polynomial.coeff_coe, coeff_trunc]
      split
      · rfl
      · exact ((tail n (by omega)).mpr (h n (by omega))).symm
    refine ⟨_, degree_trunc_lt (Q*A) r, ?_⟩
    rw [eq, mul_comm Q, mul_assoc, inv, mul_one]
  rintro ⟨P,hP,rfl⟩ n hn
  apply (tail n hn).mp
  change coeff n (Q * ((P : K⟦X⟧) * Q⁻¹)) = 0
  rw [mul_left_comm, inv, mul_one, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast hn))

def geom (a : K) : K⟦X⟧ := mk (a^·)
lemma geom_inv (a : K) : (1 - C a * X) * geom a = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  cases n with
  | zero => simp [geom]
  | succ n => simp [coeff_succ_X_mul, geom, pow_succ', coeff_one]

/-- comb.partitions.recurrence.proof step 2. Multiply by a geometric
series and add a column of Pascal's triangle. -/
theorem factor (a : K) (j n : ℕ) :
    coeff n (geom a ^ (j+1)) = (↑((n+j).choose j) : K) * a^n := by
  induction j generalizing n with
  | zero => simp [geom]
  | succ j ih =>
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [show n+j.succ = n+j+1 by omega, ← Nat.sum_range_add_choose, Nat.cast_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [ih, mul_assoc]
    simp only [geom, coeff_mk, ← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]

section
open Polynomial
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K) (m : ι → ℕ)
def lin (b : K) : K[X] := 1 - Polynomial.C b * Polynomial.X
def den : K[X] := ∏ i, lin (a i) ^ m i
abbrev Idx := Σ i, Fin (m i)
def num (p : Idx m) : K[X] :=
  lin (a p.1) ^ (m p.1 - (p.2.val+1)) * ∏ i ∈ univ.erase p.1, lin (a i)^m i

lemma clear (p : Idx m) : lin (a p.1)^(p.2.val+1) * num a m p = den a m := by
  rw [num, ← mul_assoc, ← pow_add, Nat.add_sub_of_le p.2.isLt, den,
    mul_prod_erase univ (fun i => lin (a i)^m i) (mem_univ p.1)]

lemma small (p : Idx m) : num a m p ∈ degreeLT K (∑ i, m i) := by
  rw [mem_degreeLT]
  have h (i : ι) : (lin (a i)).natDegree ≤ 1 := by
    unfold lin
    exact natDegree_sub_le .. |>.trans (by simp; exact (natDegree_C_mul_le _ _).trans (by simp))
  have bound (i : ι) (j : ℕ) : (lin (a i)^j).natDegree ≤ j := by
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left j (h i)
  apply lt_of_le_of_lt degree_le_natDegree
  rw [Nat.cast_lt]
  unfold num
  apply lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add (bound _ _)
    ((natDegree_prod_le _ _).trans (sum_le_sum (fun i _ => bound i (m i))))))
  rw [← add_sum_erase univ m (mem_univ p.1)]
  have := p.2.isLt
  omega

-- At a pole of maximal order in the relation, every other numerator
-- contains one more linear factor than the selected numerator.
lemma independent (ha : Function.Injective a) (hz : ∀ i, a i ≠ 0) :
    LinearIndependent K (num a m) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w rel p
  by_contra hp
  let s := univ.filter (fun q => w q ≠ 0)
  obtain ⟨q,hq,maxq⟩ := exists_max_image s (fun q => q.2.val)
    ⟨p, mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have wq := (mem_filter.mp hq).2
  let i := q.1
  let d := m i - (q.2.val+1)
  have he : d < m i := by unfold d i; have := q.2.isLt; omega
  have dvd : lin (a i)^(d+1) ∣ w q • num a m q := by
    rw [← add_sum_erase univ _ (mem_univ q)] at rel
    rw [eq_neg_of_add_eq_zero_left rel]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro r hr
    by_cases hw : w r = 0
    · simp [hw]
    rw [Polynomial.smul_eq_C_mul]
    apply dvd_mul_of_dvd_right
    unfold num
    by_cases e : r.1 = i
    · apply dvd_mul_of_dvd_left
      have le := maxq r (mem_filter.mpr ⟨mem_univ _,hw⟩)
      have ne : r.2.val ≠ q.2.val := by
        intro heq
        apply (mem_erase.mp hr).1
        exact Sigma.ext e ((Fin.heq_ext_iff (congrArg m e)).mpr heq)
      rw [show lin (a r.1) = lin (a i) by rw [e]]
      apply pow_dvd_pow
      have em : m r.1 = m q.1 := congrArg m e
      unfold d i
      have := q.2.isLt
      omega
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ he).trans
        (dvd_prod_of_mem (fun j => lin (a j)^m j) (mem_erase.mpr ⟨Ne.symm e,mem_univ i⟩))) _
  have nz : lin (a i) ≠ 0 := by
    intro e
    simpa [lin] using congrArg (Polynomial.eval 0) e
  rw [pow_succ, Polynomial.smul_eq_C_mul, num, mul_left_comm] at dvd
  have div := (mul_dvd_mul_iff_left (pow_ne_zero d nz)).mp dvd
  obtain ⟨z,ez⟩ := div
  have ev := congrArg (Polynomial.eval (a i)⁻¹) ez
  rw [eval_mul, eval_C, eval_prod, eval_mul, show (lin (a i)).eval (a i)⁻¹ = 0 by
    simp [lin,hz], zero_mul] at ev
  apply (mul_ne_zero wq (prod_ne_zero_iff.mpr ?_)) ev
  intro j hj
  rw [eval_pow]
  apply pow_ne_zero
  simp only [lin, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  exact sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1 (ha ((mul_inv_eq_one₀ (hz i)).mp e.symm)))

lemma spanning (ha : Function.Injective a) (hz : ∀ i, a i ≠ 0)
    (P : K[X]) (hP : P.degree < ↑(∑ i, m i)) :
    ∃ w : Idx m → K, ∑ p, w p • num a m p = P := by
  let N := ∑ i, m i
  let b : Idx m → degreeLT K N := fun p => ⟨num a m p, small a m p⟩
  have li : LinearIndependent K b :=
    LinearIndependent.of_comp (degreeLT K N).subtype (independent a m ha hz)
  have card : Fintype.card (Idx m) = Module.finrank K (degreeLT K N) := by
    rw [(degreeLTEquiv K N).finrank_eq]
    simp [Idx,N,Fintype.card_sigma]
  let B := basisOfLinearIndependentOfCardEqFinrank' b li card
  let v : degreeLT K N := ⟨P,mem_degreeLT.mpr hP⟩
  refine ⟨B.repr v, ?_⟩
  have t := congrArg (degreeLT K N).subtype (B.sum_repr v)
  simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank', map_sum, map_smul,
    Submodule.subtype_apply,b,v] using t

lemma partialFractions (ha : Function.Injective a) (hz : ∀ i, a i ≠ 0)
    (P : K[X]) (hP : P.degree < ↑(∑ i, m i)) (A : K⟦X⟧)
    (hA : (den a m : K⟦X⟧) * A = P) :
    ∃ w : Idx m → K, (∑ p, w p • num a m p) = P ∧ A = ∑ p : Idx m, w p • geom (a p.1)^(p.2.val+1) := by
  obtain ⟨w, hw⟩ := spanning a m ha hz P hP
  refine ⟨w, hw, ?_⟩
  have nz : (den a m : K⟦X⟧) ≠ 0 := by
    rw [Ne, coe_eq_zero_iff]
    apply prod_ne_zero_iff.mpr
    intro i _
    apply pow_ne_zero
    intro e
    simpa [lin] using congrArg (Polynomial.eval 0) e
  apply mul_left_cancel₀ nz
  rw [hA, ← hw, Finset.mul_sum]
  have term (p : Idx m) : (den a m : K⟦X⟧) * (w p • geom (a p.1)^(p.2.val+1)) =
      ((w p • num a m p : K[X]) : K⟦X⟧) := by
    rw [← clear a m p, Polynomial.coe_mul, Polynomial.coe_pow, mul_smul_comm, Polynomial.coe_smul,
      mul_comm (_ ^ _) _, mul_assoc, ← mul_pow]
    simp [lin, geom_inv]
  simp_rw [term]
  ext n
  simp only [Polynomial.coeff_coe, finsetSum_coeff, map_sum]

variable [CharZero K]
def bin (K : Type*) [Field K] (j : ℕ) : K[X] :=
  (j.factorial : K)⁻¹ • (descPochhammer K j).comp (Polynomial.X + Polynomial.C (j:K))

lemma evalBin (n j : ℕ) : (bin K j).eval (n:K) = ↑((n+j).choose j) := by
  rw [bin, eval_smul, smul_eq_mul, eval_comp, eval_add, eval_X, eval_C,
    Nat.cast_choose_eq_descPochhammer_div, Nat.cast_add, div_eq_mul_inv, mul_comm]

/-- comb.partitions.recurrence.proof (b). Expand the numerator in the
independent family of cleared fractions, and group equal bases. -/
theorem powers (ha : Function.Injective a) (hz : ∀ i, a i ≠ 0)
    (P : K[X]) (hP : P.degree < ↑(∑ i, m i)) (A : K⟦X⟧)
    (hA : (den a m : K⟦X⟧) * A = P) :
    ∃ g : ι → K[X], (∀ i, (g i).degree < m i) ∧
      ∀ n : ℕ, PowerSeries.coeff n A = ∑ i, (g i).eval (n:K) * a i ^ n := by
  obtain ⟨w,_,rfl⟩ := partialFractions a m ha hz P hP A hA
  refine ⟨fun i => ∑ j : Fin (m i), w ⟨i,j⟩ • bin K j.val, ?_, ?_⟩
  · intro i
    rw [← mem_degreeLT]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    rw [mem_degreeLT]
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Nat.cast_lt, bin, natDegree_smul _ (inv_ne_zero (Nat.cast_ne_zero.mpr j.val.factorial_ne_zero)),
      natDegree_comp, descPochhammer_natDegree, natDegree_X_add_C, mul_one]
    exact j.isLt
  intro n
  rw [map_sum, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp [eval_finsetSum, Finset.sum_mul, evalBin, factor, mul_assoc]
end

/-- comb.partitions.recurrence.proof. Recurrence criterion over any field,
and polynomial times power expansion for a split denominator in characteristic zero. -/
theorem certificate :
    (∀ (A : K⟦X⟧) (c : ℕ → K) (r : ℕ),
      (∀ n ≥ r, coeff n A = ∑ i ∈ range r, c (i+1) * coeff (n-(i+1)) A) ↔
      ∃ P : Polynomial K, P.degree < r ∧ A = (P : K⟦X⟧) * (denom c r)⁻¹) ∧
    (∀ [CharZero K] (k : ℕ) (a : Fin k → K) (m : Fin k → ℕ),
      Function.Injective a → (∀ i, a i ≠ 0) →
      ∀ P : Polynomial K, P.degree < ↑(∑ i, m i) →
      ∃ g : Fin k → Polynomial K, (∀ i, (g i).degree < m i) ∧
      ∀ n : ℕ, coeff n ((P : K⟦X⟧) * (den a m : K⟦X⟧)⁻¹) =
        ∑ i, (g i).eval (n:K) * a i ^ n) := by
  refine ⟨recurrence,?_⟩
  intro _ k a m ha hz P hp
  apply powers a m ha hz P hp
  rw [mul_left_comm,PowerSeries.mul_inv_cancel, mul_one]
  change constantCoeff (Polynomial.coeToPowerSeries.ringHom (den a m)) ≠ 0
  rw [den,map_prod,map_prod]
  simp [lin]

end
end Arche.Lessons.Partitions.Recurrence
