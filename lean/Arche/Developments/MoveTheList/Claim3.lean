import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.MoveTheList.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.annihilate.cyclic.move-the-list`, stated in the section
"The matrix that belongs to one vector". Rows and columns are numbered `0, ..., n - 1`, so that
column `j` belongs to the basis vector `T ^ j v`.
-/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If the `n` vectors `T ^ i v` with `i < n` form a basis, then a monic polynomial `m` of least
degree with `m(T) v = 0` has the degree `n`. -/
theorem natDegree_eq {n : ℕ} (T : Module.End K V) (v : V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ i, b i = (T ^ (i : ℕ)) v) (m : K[X]) (hm : m.Monic) (hmv : aeval T m v = 0)
    (hmin : ∀ q : K[X], q.Monic → aeval T q v = 0 → m.natDegree ≤ q.natDegree) :
    m.natDegree = n := by
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · -- `T ^ n v` is a combination of the basis, and this gives a monic polynomial of degree `n`
    set p : K[X] := ∑ i : Fin n, C (b.repr ((T ^ n) v) i) * X ^ (i : ℕ) with hp
    have hdeg : p.degree < n := degree_sum_fin_lt _
    have hmon : (X ^ n - p).Monic := monic_X_pow_sub hdeg
    have hnat : (X ^ n - p).natDegree = n := by
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    rw [← hnat]
    refine hmin _ hmon ?_
    have h := b.sum_repr ((T ^ n) v)
    simp only [hb] at h
    simp only [hp, map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C, LinearMap.sub_apply,
      LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
    rw [h, sub_self]
  · -- a shorter equation would be a relation between the basis vectors
    have h := hmv
    rw [aeval_eq_sum_range' hlt, LinearMap.sum_apply, Finset.sum_range] at h
    have h' : ∑ i : Fin n, m.coeff i • b i = 0 := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => by rw [hb, LinearMap.smul_apply]
    have h0 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h' ⟨m.natDegree, hlt⟩
    exact one_ne_zero (hm.coeff_natDegree.symm.trans h0)

/-- The claim `m3`. Let the vectors `T ^ i v` with `i < n` form a basis `b` of `V`, with `n ≥ 1`,
and let `m` be a monic polynomial of least degree with `m(T) v = 0`. Then `m` has the degree `n`, and
in the basis `b` the matrix of `T` has the entries `- m.coeff i` in the last column, ones just below
the diagonal, and zeros elsewhere. Such a polynomial `m` exists, and there is only one. -/
theorem certificate {n : ℕ} (hn : 1 ≤ n) (T : Module.End K V) (v : V)
    (b : Module.Basis (Fin n) K V) (hb : ∀ i, b i = (T ^ (i : ℕ)) v) :
    (∃! m : K[X], m.Monic ∧ aeval T m v = 0 ∧
      ∀ q : K[X], q.Monic → aeval T q v = 0 → m.natDegree ≤ q.natDegree) ∧
    ∀ m : K[X], m.Monic → aeval T m v = 0 →
      (∀ q : K[X], q.Monic → aeval T q v = 0 → m.natDegree ≤ q.natDegree) →
      m.natDegree = n ∧
      -- the last column
      (∀ i j : Fin n, (j : ℕ) = n - 1 → LinearMap.toMatrix b b T i j = -m.coeff i) ∧
      -- just below the diagonal
      (∀ i j : Fin n, (i : ℕ) = j + 1 → LinearMap.toMatrix b b T i j = 1) ∧
      -- elsewhere
      (∀ i j : Fin n, (j : ℕ) ≠ n - 1 → (i : ℕ) ≠ j + 1 → LinearMap.toMatrix b b T i j = 0) := by
  have hstep : ∀ i j : Fin n, (hj : (j : ℕ) + 1 < n) →
      LinearMap.toMatrix b b T i j = if i = (⟨j + 1, hj⟩ : Fin n) then 1 else 0 := by
    intro i j hj
    have : T (b j) = b ⟨j + 1, hj⟩ := by
      rw [hb, hb, pow_succ', mul_apply_eq_comp]
    rw [LinearMap.toMatrix_apply, this, b.repr_self, Finsupp.single_apply]
  have hlast : ∀ m : K[X], m.Monic → aeval T m v = 0 → m.natDegree = n →
      (T ^ n) v = ∑ i : Fin n, (-m.coeff i) • b i := by
    intro m hm hmv hdeg
    have h := hmv
    rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.sum_apply,
      Finset.sum_range] at h
    have h1 : m.coeff n = 1 := by rw [← hdeg]; exact hm.coeff_natDegree
    rw [h1, one_smul] at h
    rw [eq_neg_of_add_eq_zero_right h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hb, neg_smul, LinearMap.smul_apply]
  refine ⟨?_, fun m hm hmv hmin => ?_⟩
  · classical
    have hex : ∃ d, ∃ q : K[X], (q.Monic ∧ aeval T q v = 0) ∧ q.natDegree = d := by
      set p : K[X] := ∑ i : Fin n, C (b.repr ((T ^ n) v) i) * X ^ (i : ℕ) with hp
      refine ⟨_, X ^ n - p, ⟨monic_X_pow_sub (degree_sum_fin_lt _), ?_⟩, rfl⟩
      have h := b.sum_repr ((T ^ n) v)
      simp only [hb] at h
      simp only [hp, map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C, LinearMap.sub_apply,
        LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
      rw [h, sub_self]
    obtain ⟨m, ⟨hm, hmv⟩, hd⟩ := Nat.find_spec hex
    have hmin : ∀ q : K[X], q.Monic → aeval T q v = 0 → m.natDegree ≤ q.natDegree :=
      fun q hq hqv => hd.le.trans (Nat.find_min' hex ⟨q, ⟨hq, hqv⟩, rfl⟩)
    refine ⟨m, ⟨hm, hmv, hmin⟩, fun q hq => ?_⟩
    have hdm := natDegree_eq T v b hb m hm hmv hmin
    have hdq := natDegree_eq T v b hb q hq.1 hq.2.1 hq.2.2
    have h := (hlast q hq.1 hq.2.1 hdq).symm.trans (hlast m hm hmv hdm)
    have hc : ∀ i : Fin n, q.coeff i = m.coeff i := fun i => by
      have := congrArg (fun x => b.repr x i) h
      simpa [Finsupp.single_apply] using this
    ext i
    rcases lt_trichotomy i n with hi | rfl | hi
    · exact hc ⟨i, hi⟩
    · have h1 := hq.1.coeff_natDegree
      have h2 := hm.coeff_natDegree
      rw [hdq] at h1
      rw [hdm] at h2
      rw [h1, h2]
    · rw [coeff_eq_zero_of_natDegree_lt (hdq.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt (hdm.trans_lt hi)]
  · have hdeg := natDegree_eq T v b hb m hm hmv hmin
    refine ⟨hdeg, fun i j hj => ?_, fun i j hij => ?_, fun i j hj hij => ?_⟩
    · have hT : T (b j) = (T ^ n) v := by
        rw [hb, ← mul_apply_eq_comp, ← pow_succ', show (j : ℕ) + 1 = n by omega]
      rw [LinearMap.toMatrix_apply, hT, hlast m hm hmv hdeg]
      simp [Finsupp.single_apply]
    · rw [hstep i j (by omega), ite_eq_left (Fin.ext hij)]
    · rw [hstep i j (by omega), ite_eq_right fun h => hij (congrArg Fin.val h)]

end Arche.Developments.MoveTheList.Claim3
