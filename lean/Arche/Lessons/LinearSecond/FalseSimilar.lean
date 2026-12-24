import Arche.Lessons.ModulesPid.RationalForm
import Arche.Lessons.Operator.Jordan
import Arche.Lessons.CharPoly.Nilpotent

/-! The characteristic and the minimal polynomial do not determine a matrix up to similarity,
except for `n ≤ 3`; the ranks of the powers `(A - a)^k` do. -/

namespace Arche.Lessons.LinearSecond.FalseSimilar
open Polynomial Module
open Arche.Lessons.ModulesPid
open Arche.Lessons.ModulesPid.RationalForm (Factors normal form classify)
open Arche.Lessons.Operator.Jordan (D blocks blockRanks blockCount)
open Arche.Lessons.Operator.Chains (Idx)
open scoped Classical
noncomputable section

/-! ### The two matrices -/

/-- The diagonal blocks `N, N` with `N = (0 1; 0 0)`. -/
def A : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- The diagonal blocks `N, 0, 0`. -/
def B : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

lemma A_sq : A ^ 2 = 0 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]

lemma B_sq : B ^ 2 = 0 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]

lemma A_ne : A ≠ 0 := fun h => by simpa [A] using congrFun (congrFun h 0) 1

lemma B_ne : B ≠ 0 := fun h => by simpa [B] using congrFun (congrFun h 0) 1

/-- A nonzero matrix with square zero has these two polynomials. -/
lemma polynomials (M : Matrix (Fin 4) (Fin 4) ℂ) (sq : M ^ 2 = 0) (ne : M ≠ 0) :
    M.charpoly = X ^ 4 ∧ minpoly ℂ M = X ^ 2 := by
  refine ⟨(CharPoly.Nilpotent.criterion M).1.mp ⟨2, by norm_num, sq⟩, ?_⟩
  have dvd : minpoly ℂ M ∣ X ^ 2 := minpoly.dvd ℂ M (by simpa using sq)
  obtain ⟨i, hi, as⟩ := (dvd_prime_pow prime_X 2).mp dvd
  have e : minpoly ℂ M = X ^ i :=
    eq_of_monic_of_associated (minpoly.monic M.isIntegral) (monic_X_pow i) as
  have two : ¬ i ≤ 1 := by
    intro h
    apply ne
    obtain ⟨c, hc⟩ := pow_dvd_pow (X : ℂ[X]) h
    have z := congrArg (aeval M) hc
    rw [map_mul, ← e, minpoly.aeval, zero_mul, pow_one, aeval_X] at z
    exact z
  rw [e, show i = 2 by omega]

lemma rank_A : A.rank = 2 := by
  let C : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 0; 0, 1; 0, 0]
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 1]
  have f : A = C * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, R, Matrix.mul_apply, Fin.sum_univ_two]
  have g : C.transpose * A * R.transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, R, Matrix.mul_apply, Fin.sum_univ_four]
  apply le_antisymm
  · rw [f]
    exact (Matrix.rank_mul_le_left C R).trans (by simpa using C.rank_le_width)
  · calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
      _ ≤ (C.transpose * A).rank := g ▸ Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_mul_le_right _ _

lemma rank_B : B.rank = 1 := by
  let C : Matrix (Fin 4) (Fin 1) ℂ := !![1; 0; 0; 0]
  let R : Matrix (Fin 1) (Fin 4) ℂ := !![0, 1, 0, 0]
  have f : B = C * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, R, Matrix.mul_apply]
  have g : C.transpose * B * R.transpose = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [B, C, R, Matrix.mul_apply, Fin.sum_univ_four]
  apply le_antisymm
  · rw [f]
    exact (Matrix.rank_mul_le_left C R).trans (by simpa using C.rank_le_width)
  · calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := by simp
      _ ≤ (C.transpose * B).rank := g ▸ Matrix.rank_mul_le_left _ _
      _ ≤ B.rank := Matrix.rank_mul_le_right _ _

variable {n : ℕ}

/-- Similar matrices have the same rank. -/
lemma rank_similar {M N : Matrix (Fin n) (Fin n) ℂ} (h : RationalForm.Similar M N) : M.rank = N.rank := by
  have le {M N : Matrix (Fin n) (Fin n) ℂ} (h : RationalForm.Similar M N) : M.rank ≤ N.rank := by
    obtain ⟨P, Q, l, _, e⟩ := h
    have m : M = P * N * Q := by rw [← e, Matrix.mul_assoc, l, Matrix.mul_one]
    rw [m]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (le h) (le h.symm)

/-! ### What is true: the ranks of the powers decide -/

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The rank of `(T - a)^k`. -/
def rk (T : End ℂ V) (a : ℂ) (k : ℕ) : ℕ := finrank ℂ (LinearMap.range (D T a ^ k))

/-- Blocks of size exactly `k + 1` are counted by two successive differences. -/
lemma exact_count {I : Type} [Fintype I] (z : I → ℂ) (m : I → ℕ) (a : ℂ) (k : ℕ) :
    Fintype.card {i // (z i, m i) = (a, k + 1)} + (∑ i, if z i = a ∧ k + 1 + 1 ≤ m i then 1 else 0)
      = ∑ i, if z i = a ∧ k + 1 ≤ m i then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i = a
  · simp only [Prod.mk.injEq, h, true_and]
    split_ifs <;> omega
  · simp [h]

/-- Operators with the same ranks of all `(T - a)^k` have the same Jordan blocks. -/
theorem operators_of_ranks (T S : End ℂ V) (h : ∀ a k, rk T a k = rk S a k) :
    ∃ P : V ≃ₗ[ℂ] V, ∀ x, P (T x) = S (P x) := by
  obtain ⟨I, _, z, m, v, pos, stop, b, hb⟩ := blocks T (IsAlgClosed.splits _)
  obtain ⟨I', _, z', m', v', pos', stop', b', hb'⟩ := blocks S (IsAlgClosed.splits _)
  have same (a : ℂ) (k : ℕ) : (∑ i, if z i = a ∧ k + 1 ≤ m i then 1 else 0) =
      ∑ i, if z' i = a ∧ k + 1 ≤ m' i then 1 else 0 := by
    rw [blockCount T z m v stop b (fun i j => (hb i j).1),
      blockCount S z' m' v' stop' b' (fun i j => (hb' i j).1)]
    exact congrArg₂ (· - ·) (h a k) (h a (k + 1))
  have fibre (p : ℂ × ℕ) : Nonempty ({i // (z i, m i) = p} ≃ {i // (z' i, m' i) = p}) := by
    apply Fintype.card_eq.mp
    obtain ⟨a, _ | k⟩ := p
    · rw [Fintype.card_eq_zero_iff.mpr ⟨fun i => (pos i.1).ne' (congrArg Prod.snd i.2)⟩,
        Fintype.card_eq_zero_iff.mpr ⟨fun i => (pos' i.1).ne' (congrArg Prod.snd i.2)⟩]
    · have c := exact_count z m a k
      have c' := exact_count z' m' a k
      rw [same a k, same a (k + 1)] at c
      omega
  let f (i : I) := (z i, m i)
  let g (i : I') := (z' i, m' i)
  let φ (p : ℂ × ℕ) : {i // f i = p} ≃ {i // g i = p} := (fibre p).some
  let σ : I ≃ I' := Equiv.ofFiberEquiv φ
  have hσ (i) : (z' (σ i), m' (σ i)) = (z i, m i) := Equiv.ofFiberEquiv_map φ i
  have hz (i) : z' (σ i) = z i := congrArg Prod.fst (hσ i)
  have hm (i) : m i = m' (σ i) := (congrArg Prod.snd (hσ i)).symm
  let e : Idx m ≃ Idx m' := Equiv.sigmaCongr σ fun i => finCongr (hm i)
  let P := b.equiv b' e
  have chain (i) (j : ℕ) : P ((D T (z i) ^ j) (v i)) = (D S (z i) ^ j) (v' (σ i)) := by
    by_cases hj : j < m i
    · rw [← (hb i ⟨j, hj⟩).1, Basis.equiv_apply, ← hz i]
      exact (hb' (σ i) ⟨j, hm i ▸ hj⟩).1
    · have s := stop' (σ i)
      rw [hz, ← hm] at s
      rw [show j = (j - m i) + m i by omega, pow_add, pow_add, mul_apply_eq_comp,
        mul_apply_eq_comp, stop, s, map_zero, map_zero, map_zero]
  refine ⟨P, fun x => LinearMap.congr_fun
    (f := P.toLinearMap.comp T) (g := S.comp P.toLinearMap) (b.ext ?_) x⟩
  rintro ⟨i, j⟩
  change P (T (b ⟨i, j⟩)) = S (P (b ⟨i, j⟩))
  have next : S ((D S (z i) ^ j.val) (v' (σ i))) =
      z i • (D S (z i) ^ j.val) (v' (σ i)) + (D S (z i) ^ (j.val + 1)) (v' (σ i)) := by
    rw [pow_succ', mul_apply_eq_comp]
    simp [D]
  rw [(hb i j).2, map_add, map_smul, (hb i j).1, chain, chain, next]

/-- The rank of a matrix power as the rank of an operator. -/
lemma rk_matrix (M : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (k : ℕ) :
    rk M.mulVecLin a k = ((M - a • 1) ^ k).rank := by
  have e : D M.mulVecLin a ^ k = ((M - a • 1) ^ k).mulVecLin := by
    rw [Matrix.mulVecLin_pow]
    congr 1
    ext x
    simp [D]
  rw [rk, e, Matrix.finrank_range_mulVecLin]

lemma similar_of_operators (M N : Matrix (Fin n) (Fin n) ℂ) (P : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (h : ∀ x, P (M.mulVecLin x) = N.mulVecLin (P x)) : RationalForm.Similar M N := by
  apply RationalForm.Similar.symm
  have t := congrArg LinearMap.toMatrix'
    (LinearMap.ext h : P.toLinearMap.comp M.mulVecLin = N.mulVecLin.comp P.toLinearMap)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin,
    Matrix.toMatrix'_mulVecLin] at t
  refine ⟨LinearMap.toMatrix' P.toLinearMap, LinearMap.toMatrix' P.symm.toLinearMap, ?_, ?_, t.symm⟩
  · rw [← LinearMap.toMatrix'_comp, P.comp_symm, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, P.symm_comp, LinearMap.toMatrix'_id]

/-- Two complex matrices are similar if and only if all powers `(M - a)^k`, `(N - a)^k` have the
same ranks. -/
theorem similar_iff_ranks (M N : Matrix (Fin n) (Fin n) ℂ) :
    RationalForm.Similar M N ↔ ∀ (a : ℂ) (k : ℕ), ((M - a • 1) ^ k).rank = ((N - a • 1) ^ k).rank := by
  constructor
  · rintro ⟨P, Q, l, r, e⟩ a k
    refine rank_similar ⟨P, Q, l, r, ?_⟩
    have one : (M - a • 1) * P = P * (N - a • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, e, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
    exact (show SemiconjBy P (N - a • 1) (M - a • 1) from one.symm).pow_right k |>.eq.symm
  · intro h
    obtain ⟨P, hP⟩ := operators_of_ranks M.mulVecLin N.mulVecLin
      (fun a k => by rw [rk_matrix, rk_matrix, h])
    exact similar_of_operators M N P hP

/-! ### The case `n ≤ 3` -/

/-- The minimal polynomial gives the size of the largest block: there is no block for `a` of
size greater than `k` exactly if the root `a` has at most the multiplicity `k`. -/
lemma largest (T : End ℂ V) (a : ℂ) (k : ℕ) :
    rk T a k = rk T a (k + 1) ↔ (minpoly ℂ T).rootMultiplicity a ≤ k := by
  have le : LinearMap.ker (D T a ^ k) ≤ LinearMap.ker (D T a ^ (k + 1)) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ', mul_apply_eq_comp, hx, map_zero]
  have kr : rk T a k = rk T a (k + 1) ↔
      LinearMap.ker (D T a ^ k) = LinearMap.ker (D T a ^ (k + 1)) := by
    have p := (D T a ^ k).finrank_range_add_finrank_ker
    have q := (D T a ^ (k + 1)).finrank_range_add_finrank_ker
    unfold rk
    constructor
    · intro h; exact Submodule.eq_of_le_of_finrank_eq le (by omega)
    · intro h; rw [h] at p; omega
  rw [kr]
  have ne : minpoly ℂ T ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  obtain ⟨q, hq, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ ne a
  set e := (minpoly ℂ T).rootMultiplicity a
  have lin : aeval T (X - C a) = D T a := by
    simp [D, Algebra.algebraMap_eq_smul_one]
  have kill (x : V) : (D T a ^ e) (aeval T q x) = 0 := by
    have z := minpoly.aeval ℂ T
    rw [hq, map_mul, map_pow, lin] at z
    exact LinearMap.congr_fun z x
  constructor
  · intro stable
    by_contra! lt
    have all := Module.End.ker_pow_constant (f := D T a) (k := k) stable (e - k)
    rw [Nat.add_sub_cancel' lt.le] at all
    have dvd : minpoly ℂ T ∣ (X - C a) ^ k * q := by
      apply minpoly.dvd
      ext x
      rw [map_mul, map_pow, lin]
      exact all.symm.le (LinearMap.mem_ker.mpr (kill x))
    have q0 : q ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
    have d := natDegree_le_of_dvd dvd (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) q0)
    rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) q0,
      natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) q0] at d
    simp only [natDegree_pow, natDegree_X_sub_C] at d
    omega
  · intro bound
    apply le_antisymm le
    intro x hx
    obtain ⟨u, w, uw⟩ := (((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr nd).pow_left (m := k + 1))
    have split := LinearMap.congr_fun (congrArg (aeval T) uw) x
    simp only [map_add, map_mul, map_pow, lin, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      LinearMap.mem_ker.mp hx, map_zero, zero_add, one_apply_eq_self] at split
    have comm : Commute (D T a ^ e) (aeval T w) := by
      rw [← lin, ← map_pow]
      exact (Commute.all _ _).map (aeval T)
    have z : (D T a ^ e) x = 0 := by
      rw [← split, ← mul_apply_eq_comp, comm.eq, mul_apply_eq_comp, kill, map_zero]
    rw [LinearMap.mem_ker, show k = (k - e) + e by omega, pow_add, mul_apply_eq_comp, z,
      map_zero]

/-- The characteristic polynomial gives the total size of the blocks for `a`. -/
lemma total (T : End ℂ V) (a : ℂ) (k : ℕ) (hk : finrank ℂ V ≤ k) :
    rk T a k + T.charpoly.rootMultiplicity a = finrank ℂ V := by
  have g : LinearMap.ker (D T a ^ k) = T.maxGenEigenspace a := by
    rw [T.maxGenEigenspace_eq_genEigenspace_finrank a,
      ← T.genEigenspace_eq_genEigenspace_finrank_of_le a hk, Module.End.genEigenspace_nat]
    rfl
  rw [← LinearMap.finrank_maxGenEigenspace_eq, ← g]
  exact (D T a ^ k).finrank_range_add_finrank_ker

/-- The numbers of blocks of size at least `k` decrease with `k`. -/
lemma decreasing (T : End ℂ V) (a : ℂ) (k : ℕ) :
    rk T a (k + 1) ≤ rk T a k ∧
      rk T a (k + 1) - rk T a (k + 2) ≤ rk T a k - rk T a (k + 1) := by
  obtain ⟨I, _, z, m, v, _, stop, b, hb⟩ := blocks T (IsAlgClosed.splits _)
  have r := blockRanks T z m v stop b (fun i j => (hb i j).1) a
  have c := blockCount T z m v stop b (fun i j => (hb i j).1) a
  constructor
  · unfold rk
    rw [r, r]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  · unfold rk
    rw [← c, ← c]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : z i = a
    · simp only [h, true_and]
      split_ifs <;> omega
    · simp [h]

/-- If the total size of the blocks is at most three, the total and the largest size
determine all sizes. -/
lemma ranks_small (T S : End ℂ V) (hn : finrank ℂ V ≤ 3) (hc : T.charpoly = S.charpoly)
    (hm : minpoly ℂ T = minpoly ℂ S) (a : ℂ) (k : ℕ) : rk T a k = rk S a k := by
  have t3 := total T a 3 hn
  have s3 := total S a 3 hn
  rw [hc] at t3
  have zero (R : End ℂ V) : rk R a 0 = finrank ℂ V := by
    rw [rk, pow_zero, show LinearMap.range (1 : End ℂ V) = ⊤ from LinearMap.range_id, finrank_top]
  have t0 := zero T
  have s0 := zero S
  obtain ⟨t1, t1'⟩ := decreasing T a 0
  obtain ⟨t2, t2'⟩ := decreasing T a 1
  obtain ⟨t4, _⟩ := decreasing T a 2
  obtain ⟨s1, s1'⟩ := decreasing S a 0
  obtain ⟨s2, s2'⟩ := decreasing S a 1
  obtain ⟨s4, _⟩ := decreasing S a 2
  have l (k) : rk T a k = rk T a (k + 1) ↔ rk S a k = rk S a (k + 1) := by
    rw [largest, largest, hm]
  have l0 := l 0
  have l1 := l 1
  have l2 := l 2
  simp only [Nat.reduceAdd, zero_add] at t1 t1' t2 t2' t4 s1 s1' s2 s2' s4 l0 l1 l2
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases small with rfl | rfl | rfl | big
  · omega
  · omega
  · omega
  · have t := total T a k (hn.trans big)
    have s := total S a k (hn.trans big)
    rw [hc] at t
    omega

theorem similar_small (hn : n ≤ 3) (M N : Matrix (Fin n) (Fin n) ℂ)
    (hc : M.charpoly = N.charpoly) (hm : minpoly ℂ M = minpoly ℂ N) : RationalForm.Similar M N := by
  obtain ⟨P, hP⟩ := operators_of_ranks M.mulVecLin N.mulVecLin
    (ranks_small _ _ (by simpa using hn) (by rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin, hc])
      (by rw [Matrix.minpoly_mulVecLin, Matrix.minpoly_mulVecLin, hm]))
  exact similar_of_operators M N P hP

/-! ### Invariant factors over any field -/

/-- The complete list of the invariant factors decides, the last one is the minimal polynomial
and their product is the characteristic polynomial. -/
theorem invariant_factors {K : Type*} [Field K] (hn : 0 < n) (M : Matrix (Fin n) (Fin n) K) :
    (∃! s : Factors K, RationalForm.Similar M (normal s)) ∧
    ∀ s : Factors K, RationalForm.Similar M (normal s) →
      (∃ j : Fin s.k, (∀ i, i ≤ j) ∧ minpoly K M = s.f j) ∧ M.charpoly = ∏ i, s.f i ∧
      ∀ (N : Matrix (Fin n) (Fin n) K) (t : Factors K), RationalForm.Similar N (normal t) →
        (RationalForm.Similar M N ↔ s = t) := by
  refine ⟨form M, fun s hs => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have mat : LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
      M.mulVecLin = M := Matrix.toMatrix'_mulVecLin M
  obtain ⟨d, hd⟩ := (ModulesPid.RationalForm.inBasis M.mulVecLin (Pi.basisFun K (Fin n)) s).mpr
    (by rw [mat]; exact hs)
  have p := ModulesPid.RationalForm.operatorPolys M.mulVecLin s d hd
  rw [Matrix.minpoly_mulVecLin, Matrix.charpoly_mulVecLin] at p
  exact ⟨p.1, p.2, fun N t ht => classify hs ht⟩

universe u

/-- lin.second.false-similar.witness. The matrices `A` and `B` have the same characteristic and
the same minimal polynomial, but the ranks `2` and `1`, so the claim is false. It is true for
`n ≤ 3`, and in general the ranks of all powers `(M - a)^k` decide. Over any field the list of
the invariant factors decides. -/
theorem falseSimilar :
    (A.charpoly = X ^ 4 ∧ B.charpoly = X ^ 4 ∧ minpoly ℂ A = X ^ 2 ∧ minpoly ℂ B = X ^ 2 ∧
      A.rank = 2 ∧ B.rank = 1 ∧ ¬ RationalForm.Similar A B) ∧
    (¬ ∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℂ), M.charpoly = N.charpoly →
      minpoly ℂ M = minpoly ℂ N → RationalForm.Similar M N) ∧
    (∀ n ≤ 3, ∀ M N : Matrix (Fin n) (Fin n) ℂ, M.charpoly = N.charpoly →
      minpoly ℂ M = minpoly ℂ N → RationalForm.Similar M N) ∧
    (∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℂ), RationalForm.Similar M N ↔
      ∀ (a : ℂ) (k : ℕ), ((M - a • 1) ^ k).rank = ((N - a • 1) ^ k).rank) ∧
    ∀ (K : Type u) [Field K] (n : ℕ), 0 < n → ∀ M : Matrix (Fin n) (Fin n) K,
      (∃! s : Factors K, RationalForm.Similar M (normal s)) ∧
      ∀ s : Factors K, RationalForm.Similar M (normal s) →
        (∃ j : Fin s.k, (∀ i, i ≤ j) ∧ minpoly K M = s.f j) ∧ M.charpoly = ∏ i, s.f i ∧
        ∀ (N : Matrix (Fin n) (Fin n) K) (t : Factors K), RationalForm.Similar N (normal t) →
          (RationalForm.Similar M N ↔ s = t) := by
  obtain ⟨ac, am⟩ := polynomials A A_sq A_ne
  obtain ⟨bc, bm⟩ := polynomials B B_sq B_ne
  have ns : ¬ RationalForm.Similar A B := by
    intro h
    have := rank_similar h
    rw [rank_A, rank_B] at this
    omega
  exact ⟨⟨ac, bc, am, bm, rank_A, rank_B, ns⟩,
    fun h => ns (h 4 A B (ac.trans bc.symm) (am.trans bm.symm)),
    fun n hn => similar_small hn, fun n => similar_iff_ranks,
    fun K _ n hn M => invariant_factors hn M⟩

end
end Arche.Lessons.LinearSecond.FalseSimilar
