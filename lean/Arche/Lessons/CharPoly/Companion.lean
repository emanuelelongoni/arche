import Mathlib

open Matrix Polynomial
noncomputable section
namespace Arche.Lessons.CharPoly.Companion
variable {K : Type*} [Field K] {n : ℕ}

def shift (n : ℕ) (f : K[X]) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  of fun i => Fin.lastCases (-f.coeff i.val) fun j => if i = j.succ then 1 else 0

private def rows (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) K[X] :=
  of fun i j => if i ≤ j then X^(j.val-i.val) else 0

-- Row i is the original row plus X times the already transformed row i+1.
private lemma eliminate (f : K[X]) (hf : f.Monic) (hd : f.natDegree = n+1) :
    (shift n f).charpoly = f := by
  let H : Matrix (Fin (n+1)) (Fin (n+1)) K[X] := rows n
  let M := (shift n f).charmatrix
  have detH : H.det = 1 := by
    have hu : H.IsUpperTriangular := by
      intro i j h
      exact ite_eq_right (not_le.mpr h)
    rw [det_of_isUpperTriangular hu]
    simp [H, rows]
  have column (i : Fin (n+1)) (j : Fin n) :
      (H * M) i j.castSucc = if i = j.succ then -1 else 0 := by
    have entry (k : Fin (n+1)) : M k j.castSucc =
        (if k = j.castSucc then X else 0) - (if k = j.succ then 1 else 0) := by
      simp [M, charmatrix_apply, diagonal_apply, shift, apply_ite C]
    rw [Matrix.mul_apply]
    simp only [entry, mul_sub, mul_ite, mul_zero, mul_one, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hc := Fin.val_castSucc j
    have hs := Fin.val_succ j
    by_cases h : i ≤ j.castSucc
    · have h' : i ≤ j.succ := by omega
      have ne : i ≠ j.succ := by omega
      simp [H, rows, h, h', ne, show j.val + 1 - i.val = j.val - i.val + 1 by omega, pow_succ]
    · by_cases he : i = j.succ
      · subst i
        simp [H, rows, h]
      · have lt : j.succ < i := by omega
        simp [H, rows, h, he, not_le.mpr lt]
  have top : (H * M) 0 (Fin.last n) = f := by
    have entry (i : Fin (n+1)) : M i (Fin.last n) =
        (if i = Fin.last n then X else 0) + C (f.coeff i.val) := by
      simp [M, charmatrix_apply, diagonal_apply, shift]
    rw [Matrix.mul_apply]
    simp only [entry, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have lead : f.coeff (n+1) = 1 := by rw [← hd, hf.coeff_natDegree]
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow, hd, Finset.sum_range_succ, lead,
      ← Fin.sum_univ_eq_sum_range]
    simp [H, rows, pow_succ]
    rw [add_comm]
  have minor : ((H * M).submatrix Fin.succ (Fin.last n).succAbove).det = (-1)^n := by
    rw [Fin.succAbove_last]
    have e : (H * M).submatrix Fin.succ Fin.castSucc = -1 := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [column, h]
    rw [e, det_neg, det_one, Fintype.card_fin, mul_one]
  change M.det = _
  rw [← one_mul M.det, ← detH, ← det_mul, det_succ_row_zero,
    Finset.sum_eq_single (Fin.last n)]
  · rw [top, minor, Fin.val_last]
    calc
      _ = ((-1 : K[X]) * -1)^n * f := by rw [mul_pow]; ring
      _ = f := by simp
  · intro j _ hj
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    simp [column, Ne.symm (Fin.succ_ne_zero i)]
  · simp

private lemma expansion {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (f : K[X])
    (hf : f.Monic) (hd : f.natDegree = n+1) (v : Fin m → K) :
    aeval A f *ᵥ v = (∑ i : Fin (n+1), f.coeff i.val • ((A^i.val) *ᵥ v)) +
      A^(n+1) *ᵥ v := by
  have lead : f.coeff (n+1) = 1 := by rw [← hd, hf.coeff_natDegree]
  rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, lead, one_smul,
    add_mulVec, sum_mulVec, ← Fin.sum_univ_eq_sum_range]
  simp only [smul_mulVec]

/-- lin.charpoly.companion.proof -/
theorem companion (f : K[X]) (hf : f.Monic) (hd : f.natDegree = n+1) :
    (shift n f).charpoly = f ∧ aeval (shift n f) f = 0 ∧ minpoly K (shift n f) = f ∧
      ∀ g : K[X], g ≠ 0 → g.natDegree < n+1 → aeval (shift n f) g ≠ 0 := by
  refine ⟨eliminate f hf hd, ?_⟩
  let A := shift n f
  let e : Fin (n+1) → Fin (n+1) → K := fun i : Fin (n+1) => Pi.single i (1 : K)
  have orbit (i : Fin (n+1)) : (A^i.val) *ᵥ e 0 = e i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.val_succ, pow_succ', ← mulVec_mulVec, ← Fin.val_castSucc i, ih]
      funext j
      simp [e, Function.swap, A, shift, Pi.single_apply]
  have first : aeval A f *ᵥ e 0 = 0 := by
    rw [expansion A f hf hd, pow_succ', ← mulVec_mulVec, show A^n *ᵥ e 0 = e (Fin.last n) from orbit (Fin.last n)]
    simp_rw [orbit]
    funext j
    simp [e, Pi.single_apply, Finset.sum_apply, Function.swap, A, shift]
  have vanish : aeval A f = 0 := by
    apply ext_of_mulVec_single
    intro i
    have comm : Commute (aeval A f) (A ^ i.val) := by
      have h := (Commute.all f X).map (aeval A)
      rw [aeval_X] at h
      exact h.pow_right _
    rw [zero_mulVec]
    change aeval A f *ᵥ e i = _
    rw [← orbit, mulVec_mulVec, comm.eq, ← mulVec_mulVec, first, mulVec_zero]
  have minimal (g : K[X]) (hg : g ≠ 0) (small : g.natDegree < n+1) : aeval A g ≠ 0 := by
    intro hz
    have rel := congrArg (fun M => M *ᵥ e 0) hz
    change aeval A g *ᵥ e 0 = (0 : Matrix _ _ K) *ᵥ e 0 at rel
    rw [aeval_eq_sum_range' small, sum_mulVec, ← Fin.sum_univ_eq_sum_range, zero_mulVec] at rel
    simp_rw [smul_mulVec, orbit] at rel
    have htop := congrFun rel ⟨g.natDegree,small⟩
    simp [Finset.sum_apply, e, Pi.single_apply] at htop
    exact hg htop
  refine ⟨vanish, (minpoly.unique K A hf vanish ?_).symm, minimal⟩
  intro g hg hz
  by_contra! h
  exact minimal g hg.ne_zero (hd ▸ natDegree_lt_natDegree hg.ne_zero h) hz

private def orbit (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (m : ℕ) :=
  fun i : Fin m => (A^i.val) *ᵥ v

private lemma firstRelation (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (hv : v ≠ 0) :
    ∃ k : ℕ, LinearIndependent K (orbit A v (k+1)) ∧
      ∃ c : Fin (k+1) → K, ∑ i, c i • orbit A v (k+1) i = A^(k+1) *ᵥ v := by
  classical
  let L := fun m => LinearIndependent K (orbit A v m)
  have bound {m} (h : L m) : m ≤ n := by
    simpa using LinearIndependent.fintype_card_le_finrank h
  have one : L 1 := by
    unfold L
    rw [linearIndependent_unique_iff]
    simpa [orbit] using hv
  let m := Nat.findGreatest L n
  have ok : L m := Nat.findGreatest_spec (bound one) one
  have pos : 1 ≤ m := Nat.le_findGreatest (bound one) one
  have stop : ¬ L (m+1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (bound h) h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [hk] at ok stop
  refine ⟨k, ok, (Submodule.mem_span_range_iff_exists_fun K).mp ?_⟩
  by_contra outside
  apply stop
  have e : orbit A v (k+1+1) = Fin.snoc (orbit A v (k+1)) (A^(k+1) *ᵥ v) := by
    funext j
    cases j using Fin.lastCases <;> simp [orbit]
  rw [show L (k+1+1) = LinearIndependent K (orbit A v (k+1+1)) from rfl, e]
  exact linearIndependent_finSnoc.mpr ⟨ok,outside⟩

private lemma cyclicFactor (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) {k : ℕ}
    (li : LinearIndependent K (orbit A v (k+1))) (f : K[X])
    (hf : f.Monic) (hd : f.natDegree = k+1)
    (last : A^(k+1) *ᵥ v = ∑ i : Fin (k+1), (-f.coeff i.val) • orbit A v (k+1) i) :
    f ∣ A.charpoly := by
  classical
  let J := Module.Basis.sumExtendIndex li
  let b := Module.Basis.sumExtend li
  let _ : Fintype J := by
    let _ : Fintype (Fin (k+1) ⊕ J) := FiniteDimensional.fintypeBasisIndex b
    exact Fintype.ofInjective (Sum.inr : J → Fin (k+1) ⊕ J) Sum.inr_injective
  have head (i : Fin (k+1)) : b (.inl i) = orbit A v (k+1) i := by
    unfold b Module.Basis.sumExtend
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  let M := LinearMap.toMatrix b b (toLin' A)
  have col (i : Fin (k+1) ⊕ J) (j : Fin (k+1)) :
      M i (.inl j) = Sum.elim (fun r => shift k f r j) (fun _ => 0) i := by
    unfold M
    rw [LinearMap.toMatrix_apply, head, toLin'_apply]
    cases j using Fin.lastCases with
    | cast j =>
      have step : A *ᵥ orbit A v (k+1) j.castSucc = b (.inl j.succ) := by
        rw [head]
        simp [orbit, mulVec_mulVec, pow_succ']
      rw [step, b.repr_self_apply]
      cases i <;> simp [shift, eq_comm]
    | last =>
      have step : A *ᵥ orbit A v (k+1) (Fin.last k) = A^(k+1) *ᵥ v := by
        simp [orbit, mulVec_mulVec, pow_succ']
      rw [step, last]
      simp_rw [← head, map_sum, map_smul, b.repr_self]
      cases i <;> simp [shift, Finsupp.single_apply]
  have block : M.toBlocks₁₁ = shift k f := Matrix.ext fun i j => col (.inl i) j
  have zero : M.toBlocks₂₁ = 0 := Matrix.ext fun i j => col (.inr i) j
  have cp : M.charpoly = A.charpoly := by
    unfold M
    rw [LinearMap.charpoly_toMatrix, charpoly_toLin']
  rw [← cp, ← fromBlocks_toBlocks M, block, zero, charpoly_fromBlocks_zero₂₁,
    (companion f hf hd).1]
  exact dvd_mul_right _ _

/-- lin.charpoly.cayley-hamilton.proof-by-cyclic-subspaces -/
theorem byCyclic (A : Matrix (Fin n) (Fin n) K) : aeval A A.charpoly = 0 := by
  classical
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨k,li,c,rel⟩ := firstRelation A v hv
  let f : K[X] := X^(k+1) + Polynomial.ofFn (k+1) (-c)
  have hf : f.Monic := monic_X_pow_add (ofFn_degree_lt _)
  have hd : f.natDegree = k+1 := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact ofFn_natDegree_lt (by omega) _
  have coeffs (i : Fin (k+1)) : f.coeff i.val = -c i := by
    simp [f, coeff_X_pow, ofFn_coeff_eq_val_of_lt _ i.isLt,
      ne_of_lt i.isLt]
  have kill : aeval A f *ᵥ v = 0 := by
    rw [expansion A f hf hd]
    simp_rw [coeffs, neg_smul, Finset.sum_neg_distrib]
    change -(∑ i, c i • orbit A v (k+1) i) + _ = _
    rw [rel, neg_add_cancel]
  have divides := cyclicFactor A v li f hf hd (by simp_rw [coeffs, neg_neg]; exact rel.symm)
  obtain ⟨g,hg⟩ := divides
  rw [hg, mul_comm, map_mul, ← mulVec_mulVec, kill, mulVec_zero]

/-- lin.charpoly.cayley-hamilton.proof-by-cyclic-subspaces, in dimension two. -/
theorem byCyclicTwo (A : Matrix (Fin 2) (Fin 2) K) :
    A^2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  have e := byCyclic A
  rw [charpoly_fin_two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at e
  exact e

end Arche.Lessons.CharPoly.Companion
