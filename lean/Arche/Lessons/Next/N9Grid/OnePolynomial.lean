import Arche.Lessons.Next.N9Grid.SimilarMinors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Similar or not, without eigenvalues (x.mod.grid.similar-minors)
-/

open Polynomial Matrix Module
open Arche.Lessons.ModulesPid.SmithUnique (delta Form uniqueness)

namespace Arche.Lessons.Next.N9Grid.OnePolynomial

/-- Each minor of size `k + 1` is a combination of minors of size `k`. -/
lemma delta_succ {R : Type*} [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    delta M (k + 1) ≤ delta M k := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨r, c, rfl⟩
  rw [Matrix.det_succ_row_zero]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨r ∘ Fin.succ, c ∘ j.succAbove, rfl⟩)

/-- So the divisor of a size divides those of the larger sizes. -/
lemma delta_mono {R : Type*} [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) {k l : ℕ}
    (h : k ≤ l) : delta M l ≤ delta M k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (delta_succ M _).trans ih

/-- The only minor of full size is the determinant, up to sign. -/
lemma delta_full {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    delta M n = Ideal.span {M.det} := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨r, c, rfl⟩
    have h : M.submatrix r c
        = (1 : Matrix (Fin n) (Fin n) R).submatrix r id * M *
          (1 : Matrix (Fin n) (Fin n) R).submatrix id c := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [h, det_mul, det_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨id, id, by simp⟩

/-! ### Part (a) -/

/-- The matrix with the two blocks `J` and with `0` in the corner. -/
def A : Matrix (Fin 4) (Fin 4) ℚ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
/-- The matrix with the two blocks `J` and with `I` in the corner. -/
def B : Matrix (Fin 4) (Fin 4) ℚ := !![0, -1, 1, 0; 1, 0, 0, 1; 0, 0, 0, -1; 0, 0, 1, 0]

lemma char_A : charmatrix A = !![X, 1, 0, 0; -1, X, 0, 0; 0, 0, X, 1; 0, 0, -1, X] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [A]

lemma char_B : charmatrix B = !![X, 1, -1, 0; -1, X, 0, -1; 0, 0, X, 1; 0, 0, -1, X] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B]

/-- The row changes that bring `t I - A` to its diagonal form. -/
noncomputable def U : (Matrix (Fin 4) (Fin 4) ℚ[X])ˣ where
  val := !![1, 0, 0, 0; 0, 0, 1, 0; -X, 1, 0, 0; 0, 0, -X, 1]
  inv := !![1, 0, 0, 0; X, 0, 1, 0; 0, 1, 0, 0; 0, X, 0, 1]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The column changes that bring `t I - A` to its diagonal form. -/
noncomputable def V : (Matrix (Fin 4) (Fin 4) ℚ[X])ˣ where
  val := !![0, 0, -1, 0; 1, 0, X, 0; 0, 0, 0, -1; 0, 1, 0, X]
  inv := !![X, 1, 0, 0; 0, 0, X, 1; -1, 0, 0, 0; 0, 0, -1, 0]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Step 1. `t I - A` is equivalent to the diagonal matrix with `1, 1, t² + 1, t² + 1`. -/
lemma form_A : Form (U.val * charmatrix A * V.val)
    (fun i => if i < 2 then 1 else (X : ℚ[X]) ^ 2 + 1) := by
  refine ⟨fun i j => ?_, fun i j hij _ => ?_⟩
  · rw [char_A]
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · by_cases hj : j < 2
    · simp [hj, lt_of_le_of_lt hij hj]
    · by_cases hi : i < 2 <;> simp [hi, hj]

/-- The divisors for `A` are `1, 1, t² + 1, (t² + 1)²`. -/
theorem divisors_A :
    delta (charmatrix A) 1 = Ideal.span {1} ∧ delta (charmatrix A) 2 = Ideal.span {1} ∧
    delta (charmatrix A) 3 = Ideal.span {(X : ℚ[X]) ^ 2 + 1} ∧
    delta (charmatrix A) 4 = Ideal.span {((X : ℚ[X]) ^ 2 + 1) ^ 2} := by
  have h := (uniqueness _ U V _ form_A).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h 1 (by decide)]; simp
  · rw [h 2 (by decide)]; simp [Finset.prod_range_succ]
  · rw [h 3 (by decide)]; simp [Finset.prod_range_succ]
  · rw [h 4 (by decide)]; simp [Finset.prod_range_succ, sq]

/-- The two minors `t² - 1` and `2t` have no common divisor. -/
lemma delta_B_three : delta (charmatrix B) 3 = ⊤ := by
  have h1 : (X : ℚ[X]) ^ 2 - 1 ∈ delta (charmatrix B) 3 :=
    Ideal.subset_span ⟨![0, 1, 3], ![1, 2, 3], by
      rw [char_B, det_fin_three]; simp; ring⟩
  have h2 : 2 * (X : ℚ[X]) ∈ delta (charmatrix B) 3 :=
    Ideal.subset_span ⟨![0, 1, 2], ![1, 2, 3], by
      rw [char_B, det_fin_three]; simp; ring⟩
  rw [Ideal.eq_top_iff_one]
  have e : (1 : ℚ[X]) = C (1 / 2) * X * (2 * X) - (X ^ 2 - 1) := by
    have : (C (1 / 2) : ℚ[X]) * 2 = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
    linear_combination (-X ^ 2) * this
  rw [e]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) h1

lemma det_B : (charmatrix B).det = ((X : ℚ[X]) ^ 2 + 1) ^ 2 := by
  rw [char_B, det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove]
  ring

/-- The divisors for `B` are `1, 1, 1, (t² + 1)²`. -/
theorem divisors_B :
    delta (charmatrix B) 1 = Ideal.span {1} ∧ delta (charmatrix B) 2 = Ideal.span {1} ∧
    delta (charmatrix B) 3 = Ideal.span {1} ∧
    delta (charmatrix B) 4 = Ideal.span {((X : ℚ[X]) ^ 2 + 1) ^ 2} := by
  have small (k : ℕ) (hk : k ≤ 3) : delta (charmatrix B) k = Ideal.span {1} := by
    rw [Ideal.span_singleton_one, eq_top_iff, ← delta_B_three]
    exact delta_mono _ hk
  exact ⟨small 1 (by norm_num), small 2 (by norm_num), small 3 le_rfl, by
    rw [delta_full, det_B]⟩

theorem part_a : ¬ SimilarMinors.IsSimilar A B := by
  intro h
  have e := (SimilarMinors.step1 A B).mp h 3 (by norm_num) (by norm_num)
  rw [divisors_A.2.2.1, divisors_B.2.2.1, Ideal.span_singleton_one,
    Ideal.span_singleton_eq_top] at e
  have := natDegree_eq_zero_of_isUnit e
  have d : ((X : ℚ[X]) ^ 2 + 1).natDegree = 2 := by compute_degree!
  omega

/-! ### Part (b) -/

variable {K : Type*} [Field K]

/-- The minors of size `k` have no common divisor of positive degree. -/
def NoCommon {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : Prop :=
  ∀ d : K[X], 0 < d.natDegree → ¬ ∀ r c : Fin k → Fin n, d ∣ ((charmatrix A).submatrix r c).det

lemma delta_top {n k : ℕ} {A : Matrix (Fin n) (Fin n) K} (h : NoCommon A k) :
    delta (charmatrix A) k = ⊤ := by
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (delta (charmatrix A) k)
  have hg : delta (charmatrix A) k = Ideal.span {g} := hg
  have dvd (r c : Fin k → Fin n) : g ∣ ((charmatrix A).submatrix r c).det :=
    Ideal.mem_span_singleton.mp (hg ▸ Ideal.subset_span ⟨r, c, rfl⟩)
  have g0 : g ≠ 0 := by
    rintro rfl
    exact h X (by simp) fun r c => (zero_dvd_iff.mp (dvd r c)) ▸ dvd_zero _
  have deg : g.natDegree = 0 := by
    by_contra hd
    exact h g (Nat.pos_of_ne_zero hd) dvd
  rw [hg, Ideal.span_singleton_eq_top]
  exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree g0, deg]; rfl)

/-- Step 2. All divisors below the full size are `1`, and the last one is the characteristic
polynomial. -/
theorem part_b {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (hA : NoCommon A (n - 1))
    (hB : NoCommon B (n - 1)) (h : A.charpoly = B.charpoly) : SimilarMinors.IsSimilar A B := by
  rw [SimilarMinors.step1]
  intro k _ hk
  rcases hk.eq_or_lt with rfl | lt
  · rw [delta_full, delta_full]
    exact congrArg (fun p => Ideal.span {p}) h
  · have top (M : Matrix (Fin n) (Fin n) K) (hM : NoCommon M (n - 1)) :
        delta (charmatrix M) k = ⊤ := by
      rw [eq_top_iff, ← delta_top hM]
      exact delta_mono _ (by omega)
    rw [top A hA, top B hB]

/-! ### Part (c) -/

/-- A cyclic module is determined by the ideal that kills it. -/
theorem cyclic_determined {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (v : M)
    (hv : ∀ m : M, ∃ r : R, r • v = m) : Nonempty ((R ⧸ annihilator R M) ≃ₗ[R] M) := by
  have ker : annihilator R M = LinearMap.ker (LinearMap.toSpanSingleton R M v) := by
    ext r
    rw [Module.mem_annihilator, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    refine ⟨fun h => h v, fun h m => ?_⟩
    obtain ⟨s, rfl⟩ := hv m
    rw [smul_comm, h, smul_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans
    ((LinearMap.toSpanSingleton R M v).quotKerEquivOfSurjective hv)⟩

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `v, T v, …, T^(n-1) v` span the space of dimension `n`. -/
def IsCyclicVector (T : End K V) (v : V) : Prop :=
  Submodule.span K (Set.range fun i : Fin (finrank K V) => (T ^ i.val) v) = ⊤

omit [FiniteDimensional K V] in
lemma cyclic_surj {T : End K V} {v : V} (h : IsCyclicVector T v) (m : AEval' T) :
    ∃ p : K[X], p • AEval'.of T v = m := by
  obtain ⟨w, rfl⟩ := (AEval'.of T).surjective m
  have hw : w ∈ Submodule.span K (Set.range fun i : Fin (finrank K V) => (T ^ i.val) v) := by
    rw [h]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  refine ⟨∑ i : Fin (finrank K V), C (c i) * X ^ i.val, ?_⟩
  rw [Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, AEval'.X_pow_smul_of, ← Polynomial.algebraMap_eq, algebraMap_smul, ← map_smul]
  rfl

/-- The ideal that kills the module of `T` is generated by the characteristic polynomial. -/
lemma cyclic_annihilator {T : End K V} {v : V} (h : IsCyclicVector T v) :
    annihilator K[X] (AEval' T) = Ideal.span {T.charpoly} := by
  have ann (p : K[X]) : p ∈ annihilator K[X] (AEval' T) ↔ aeval T p = 0 := by
    rw [Module.mem_annihilator]
    refine ⟨fun hp => LinearMap.ext fun w => ?_, fun hp m => ?_⟩
    · exact (AEval'.of T).injective ((AEval.of_aeval_smul (R := K) (a := T) p w).trans
        ((hp _).trans (map_zero _).symm))
    · obtain ⟨w, rfl⟩ := (AEval'.of T).surjective m
      refine (AEval.of_aeval_smul (R := K) (a := T) p w).symm.trans ?_
      rw [hp, zero_smul, map_zero]
  apply le_antisymm
  · intro p hp
    rw [ann] at hp
    -- the remainder of `p` has degree below `n` and kills `v`
    have mon := T.charpoly_monic
    set r := p %ₘ T.charpoly with hr
    have r0 : aeval T r = 0 := by
      have e := congrArg (aeval T) (modByMonic_add_div p T.charpoly)
      rwa [map_add, map_mul, LinearMap.aeval_self_charpoly, zero_mul, add_zero, hp] at e
    have li := linearIndependent_of_top_le_span_of_card_eq_finrank
      (b := fun i : Fin (finrank K V) => (T ^ i.val) v) h.ge (Fintype.card_fin _)
    have deg : r.degree < finrank K V := by
      have := degree_modByMonic_lt p mon
      rwa [degree_eq_natDegree mon.ne_zero, LinearMap.charpoly_natDegree] at this
    have rz : r = 0 := by
      have sum : ∑ i : Fin (finrank K V), r.coeff i • (T ^ i.val) v = 0 := by
        have e := LinearMap.congr_fun r0 v
        have hs : aeval T r = ∑ i : Fin (finrank K V), r.coeff i • T ^ i.val := by
          rw [aeval_def, eval₂_eq_sum, ← Polynomial.sum_fin (fun i a => (algebraMap K _) a * T ^ i)
            (by simp) deg]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rw [hs] at e
        simpa [LinearMap.sum_apply] using e
      have c := Fintype.linearIndependent_iff.mp li _ sum
      ext i
      by_cases hi : i < finrank K V
      · exact c ⟨i, hi⟩
      · exact coeff_eq_zero_of_degree_lt (deg.trans_le (by exact_mod_cast not_lt.mp hi))
    exact Ideal.mem_span_singleton.mpr ((modByMonic_eq_zero_iff_dvd mon).mp rz)
  · rw [Ideal.span_singleton_le_iff_mem, ann]
    exact LinearMap.aeval_self_charpoly T

/-- Step 3. With a cyclic vector the module of the operator is `K[t]/(f)`, with the characteristic
polynomial `f`. -/
theorem cyclic_module {T : End K V} {v : V} (h : IsCyclicVector T v) :
    Nonempty ((K[X] ⧸ Ideal.span {T.charpoly}) ≃ₗ[K[X]] AEval' T) := by
  rw [← cyclic_annihilator h]
  exact cyclic_determined _ (cyclic_surj h)

/-- Operators with cyclic vectors and one characteristic polynomial are similar. -/
theorem part_c {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {T : End K V} {S : End K W} {v : V} {w : W} (hv : IsCyclicVector T v)
    (hw : IsCyclicVector S w) (h : T.charpoly = S.charpoly) :
    ∃ e : V ≃ₗ[K] W, ∀ x, e (T x) = S (e x) := by
  obtain ⟨a⟩ := cyclic_module hv
  obtain ⟨b⟩ := cyclic_module hw
  rw [← h] at b
  let c : AEval' T ≃ₗ[K[X]] AEval' S := a.symm.trans b
  refine ⟨((AEval'.of T).trans (c.restrictScalars K)).trans (AEval'.of S).symm, fun x => ?_⟩
  apply (AEval'.of S).injective
  rw [← AEval'.X_smul_of]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.restrictScalars_apply]
  rw [← AEval'.X_smul_of, map_smul]

/-- The statement on groups that the problem starts from: with an element of order `n`, a
commutative group with `n` elements is `ℤ/n`. -/
theorem group_side {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n] (hG : Nat.card G = n) (g : G)
    (hg : addOrderOf g = n) : Nonempty (G ≃+ ZMod n) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ NeZero.ne n)
  have : IsAddCyclic G := isAddCyclic_of_addOrderOf_eq_card g (hg.trans hG.symm)
  exact ⟨(hG ▸ zmodAddCyclicAddEquiv this).symm⟩

/-- x.mod.grid.similar-minors.solution. (a) The divisors of the minors of `t I - A` and `t I - B`;
the matrices are not similar. (b) If the minors of size `n - 1` have no common divisor, the
characteristic polynomial decides. (c) The same for operators with a cyclic vector, whose module is
`K[t]/(f)`, beside the statement on groups. -/
theorem solution :
    ((delta (charmatrix A) 1 = Ideal.span {1} ∧ delta (charmatrix A) 2 = Ideal.span {1} ∧
        delta (charmatrix A) 3 = Ideal.span {(X : ℚ[X]) ^ 2 + 1} ∧
        delta (charmatrix A) 4 = Ideal.span {((X : ℚ[X]) ^ 2 + 1) ^ 2}) ∧
      (delta (charmatrix B) 1 = Ideal.span {1} ∧ delta (charmatrix B) 2 = Ideal.span {1} ∧
        delta (charmatrix B) 3 = Ideal.span {1} ∧
        delta (charmatrix B) 4 = Ideal.span {((X : ℚ[X]) ^ 2 + 1) ^ 2}) ∧
      ¬ ∃ P : (Matrix (Fin 4) (Fin 4) ℚ)ˣ, P.val * A * P⁻¹.val = B) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), 2 ≤ n →
      NoCommon A (n - 1) → NoCommon B (n - 1) → A.charpoly = B.charpoly →
      ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * A * P⁻¹.val = B) ∧
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W] (T : End K V) (S : End K W)
      (v : V) (w : W), IsCyclicVector T v → IsCyclicVector S w →
      Nonempty ((K[X] ⧸ Ideal.span {T.charpoly}) ≃ₗ[K[X]] AEval' T) ∧
      (T.charpoly = S.charpoly → ∃ e : V ≃ₗ[K] W, ∀ x, e (T x) = S (e x))) ∧
    ∀ (G : Type*) [AddCommGroup G] (n : ℕ) [NeZero n], Nat.card G = n →
      (∃ g : G, addOrderOf g = n) → Nonempty (G ≃+ ZMod n) :=
  ⟨⟨divisors_A, divisors_B, part_a⟩, fun _ _ _ A B _ => part_b A B,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hw => ⟨cyclic_module hv, part_c hv hw⟩,
    fun _ _ _ _ hG ⟨g, hg⟩ => group_side hG g hg⟩

end Arche.Lessons.Next.N9Grid.OnePolynomial
