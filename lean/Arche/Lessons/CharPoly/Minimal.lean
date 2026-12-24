import Mathlib
import Arche.Lessons.CharPoly.Triangular
open Polynomial Matrix
namespace Arche.Lessons.CharPoly.Minimal
variable {K : Type*} [Field K] {n : ℕ}

private lemma difference (A : Matrix (Fin n) (Fin n) K) (f : K[X]) :
    ∃ Q, scalar (Fin n) f - C.mapMatrix (aeval A f) = A.charmatrix * Q := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    refine ⟨P+Q, ?_⟩
    rw [map_add, map_add, map_add, mul_add, ← hP, ← hQ]
    abel
  | monomial i a =>
    let B := C.mapMatrix A
    let T := scalar (Fin n) (X : K[X])
    have h : Commute T B := scalar_commute _ (Commute.all _) _
    have c : C.mapMatrix (algebraMap K (Matrix (Fin n) (Fin n) K) a) =
        scalar (Fin n) (C a) := by
      ext j k
      by_cases hj : j = k <;> simp [Matrix.algebraMap_eq_diagonal, hj]
    refine ⟨(∑ j ∈ Finset.range i, T ^ j * B ^ (i-1-j)) * scalar (Fin n) (C a), ?_⟩
    rw [← C_mul_X_pow_eq_monomial, mul_comm, map_mul, map_pow, map_mul, map_pow,
      aeval_X, aeval_C, map_mul, map_pow, c, ← sub_mul, ← mul_assoc]
    exact congrArg (· * scalar (Fin n) (C a)) (h.mul_geom_sum₂ i).symm

/-- lin.charpoly.minimal-divides.proof -/
theorem minimal (A : Matrix (Fin n) (Fin n) K) :
    minpoly K A ∣ A.charpoly ∧ A.charpoly ∣ minpoly K A ^ n ∧
    (∀ p : K[X], Irreducible p → (p ∣ minpoly K A ↔ p ∣ A.charpoly)) ∧
    ∀ a : K, (minpoly K A).IsRoot a ↔ A.charpoly.IsRoot a := by
  have h₁ := minpoly.dvd K A A.aeval_self_charpoly
  obtain ⟨Q,hQ⟩ := difference A (minpoly K A)
  rw [minpoly.aeval, map_zero, sub_zero] at hQ
  have h₂ : A.charpoly ∣ minpoly K A ^ n := by
    refine ⟨Q.det, ?_⟩
    simpa [scalar_apply, det_diagonal, det_mul, charpoly] using congrArg Matrix.det hQ
  have h₃ : ∀ p : K[X], Irreducible p → (p ∣ minpoly K A ↔ p ∣ A.charpoly) :=
    fun _ hp => ⟨fun h => h.trans h₁, fun h => hp.prime.dvd_of_dvd_pow (h.trans h₂)⟩
  exact ⟨h₁,h₂,h₃,fun a => by
    rw [← dvd_iff_isRoot, ← dvd_iff_isRoot]
    exact h₃ _ (irreducible_X_sub_C a)⟩
end Arche.Lessons.CharPoly.Minimal

namespace Arche.Lessons.CharPoly.Minimal
variable {K : Type*} [Field K]

private lemma square {R : Type*} [CommRing R] [Nontrivial R] (A : Matrix (Fin 2) (Fin 2) R) (h : A.det = 0) :
    A ^ 2 = A.trace • A := by
  have ch := A.aeval_self_charpoly
  rw [charpoly_fin_two, h, map_zero, add_zero, map_sub, map_pow, map_mul, aeval_X,
    aeval_C, ← Algebra.smul_def] at ch
  exact sub_eq_zero.mp ch

/-- x.lin.charpoly.two-by-two.solution, both parts. -/
theorem twoByTwo (A : Matrix (Fin 2) (Fin 2) K) (h : A ^ 100 = 0) :
    (A.det = 0 ∧ A.trace = 0 ∧ A ^ 2 = 0) ∧
    (let B : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![2,1;0,0]
     B.trace = 2 ∧ B.det = 0 ∧ B ^ 2 = (2 : ZMod 4) • B ∧
     B ^ 2 = !![0,2;0,0] ∧ B ^ 2 ≠ 0 ∧ B ^ 3 = 0 ∧ B.trace ≠ 0 ∧ B.trace ^ 2 = 0) := by
  constructor
  · have hd : A.det = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 100)
      rw [← det_pow, h, det_zero]
    have hs := square A hd
    have powers (m : ℕ) : A ^ (m+1) = A.trace ^ m • A := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ A (m+1), ih, smul_mul_assoc, ← sq, hs, smul_smul, pow_succ]
    have hz : A.trace ^ 99 • A = 0 := (powers 99).symm.trans h
    have ht : A.trace = 0 := by
      rcases smul_eq_zero.mp hz with ht | ha
      · exact eq_zero_of_pow_eq_zero ht
      · simp [ha]
    exact ⟨hd,ht,by rw [hs, ht, zero_smul]⟩
  · let B : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![2,1;0,0]
    let : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
    have bt : B.trace = 2 := by decide +revert
    have bd : B.det = 0 := by decide +revert
    have bs : B ^ 2 = (2 : ZMod 4) • B := by rw [square B bd, bt]
    have be : B ^ 2 = !![0,2;0,0] := by
      rw [bs]
      ext i j
      fin_cases i <;> fin_cases j <;> decide +revert
    have bc : B ^ 3 = 0 := by
      rw [pow_succ, bs, smul_mul_assoc, ← sq, bs, smul_smul,
        show (2 : ZMod 4) * 2 = 0 by decide +revert, zero_smul]
    exact ⟨bt, bd, bs, be, fun e => (by decide +revert : (B ^ 2) 0 1 ≠ 0)
      (congrArg (fun M => M 0 1) e), bc, by decide +revert, by decide +revert⟩
end Arche.Lessons.CharPoly.Minimal

namespace Arche.Lessons.CharPoly.Minimal
variable {K : Type*} [Field K] {n : ℕ}

private lemma rootList (a : Fin n → K) :
    (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
  simpa [Multiset.map_map, Function.comp_def, Finset.prod] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map a)

/-- lin.charpoly.trace-sum.proof -/
theorem traceSum (A : Matrix (Fin n) (Fin n) K) (a : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (a i))) :
    A.trace = ∑ i, a i ∧ A.det = ∏ i, a i ∧
    ∀ k : ℕ, 1 ≤ k → (A^k).trace = ∑ i, a i ^ k := by
  have split : A.charpoly.Splits := by
    rw [h]
    exact Splits.prod fun i _ => Splits.X_sub_C _
  obtain ⟨P,ht,hcp⟩ := Triangular.triangular A split
  let T := P.inv * A * P.val
  change T.IsUpperTriangular at ht
  have roots : Finset.univ.val.map (fun i => T i i) = Finset.univ.val.map a :=
    (rootList _).symm.trans ((congrArg Polynomial.roots (hcp.symm.trans h)).trans (rootList a))
  have powers (k : ℕ) : T ^ k = P.inv * A ^ k * P.val := by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, P.inv_val]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      unfold T
      rw [mul_assoc _ P.val, ← mul_assoc P.val, ← mul_assoc P.val, P.val_inv, one_mul, ← mul_assoc, mul_assoc P.inv]
  have tr (k : ℕ) : (A^k).trace = (T^k).trace := by
    rw [powers, trace_mul_comm, ← mul_assoc, P.val_inv, one_mul]
  have det : A.det = T.det := by
    unfold T
    rw [det_mul, det_mul, mul_comm _ P.val.det, ← mul_assoc, ← det_mul, P.val_inv,
      det_one, one_mul]
  have diagpow (k : ℕ) (i : Fin n) : (T^k) i i = T i i ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · rw [ht.pow k (i := i) (j := j) hj, zero_mul]
        · rw [ht (i := j) (j := i) hj, mul_zero]
      · simp
  have formula (k : ℕ) : (A^k).trace = ∑ i, a i ^ k := by
    rw [tr, trace]
    simp only [diag_apply, diagpow]
    simpa [Finset.sum, Multiset.map_map, Function.comp_def] using
      congrArg (fun s : Multiset K => (s.map (· ^ k)).sum) roots
  refine ⟨by simpa using formula 1, ?_, fun k _ => formula k⟩
  rw [det, det_of_isUpperTriangular ht]
  exact congrArg Multiset.prod roots
end Arche.Lessons.CharPoly.Minimal
