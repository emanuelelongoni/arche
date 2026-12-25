import Arche.Lessons.PolynomialRoots.Resultant
import Arche.Lessons.Rings.SplitTower
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# At which primes do two polynomials meet?

The resultant of two whole polynomials is the determinant of one whole matrix. Its adjugate gives
an equation `uf + vg = ρ`, and the matrix is reduced modulo each prime.
-/

namespace Arche.Lessons.Next.N1Factoring.Meeting
open Polynomial
universe w

section Matrix
variable {R : Type*} [CommRing R]

/-- The images of the basis pairs `(X^(n-1), 0), …, (1, 0), (0, X^(m-1)), …, (0, 1)` under the map
`(u, v) ↦ uf + vg`. -/
noncomputable def column (f g : R[X]) (m n : ℕ) (j : Fin (m + n)) : R[X] :=
  if (j : ℕ) < n then X ^ (n - 1 - j) * f else X ^ (m + n - 1 - j) * g

/-- The matrix of `(u, v) ↦ uf + vg` with respect to the bases of ring.roots.resultant: row `i`
belongs to `X^(m+n-1-i)`. -/
noncomputable def matrix (f g : R[X]) (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  .of fun i j => (column f g m n j).coeff (m + n - 1 - i)

/-- The resultant as in ring.roots.resultant, the determinant of this matrix. -/
noncomputable def Res (f g : R[X]) : R := (matrix f g f.natDegree g.natDegree).det

/-- Mathlib's matrix has the bases in the opposite order, so the determinant is the same. -/
lemma det_eq {f g : R[X]} {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (matrix f g m n).det = f.resultant g m n := by
  have e : matrix f g m n = (sylvester f g m n).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    obtain ⟨j, rfl⟩ := Fin.revPerm.surjective j
    obtain ⟨i, rfl⟩ := Fin.revPerm.surjective i
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Fin.rev_rev, matrix, Matrix.of_apply]
    have hi : m + n - 1 - (Fin.rev i : ℕ) = i := by rw [Fin.val_rev]; omega
    rw [hi]
    induction j using Fin.addCases with
    | left j =>
      have c : column f g m n (Fin.rev (Fin.castAdd n j)) = X ^ (j : ℕ) * g := by
        have := j.isLt
        rw [column, ite_eq_right (by rw [Fin.val_rev, Fin.val_castAdd]; omega)]
        congr 2
        rw [Fin.val_rev, Fin.val_castAdd]; omega
      rw [c, coeff_X_pow_mul']
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with a b b
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · omega
      · rfl
    | right j =>
      have c : column f g m n (Fin.rev (Fin.natAdd m j)) = X ^ (j : ℕ) * f := by
        have := j.isLt
        rw [column, ite_eq_left (by rw [Fin.val_rev, Fin.val_natAdd]; omega)]
        congr 2
        rw [Fin.val_rev, Fin.val_natAdd]; omega
      rw [c, coeff_X_pow_mul']
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with a b b
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · omega
      · rfl
  rw [e, Matrix.det_submatrix_equiv_self]
  rfl

/-- The matrix for the images of `f` and `g` under a map of the coefficients is the image of the
matrix. -/
lemma matrix_map {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X]) (m n : ℕ) :
    matrix (f.map φ) (g.map φ) m n = (matrix f g m n).map φ := by
  ext i j
  simp only [matrix, column, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> rw [← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]

/-- Step 1. The column of the adjugate matrix that belongs to the constant `1` gives `u` and `v`. -/
lemma bezout (f g : R[X]) (hf : 0 < f.natDegree) :
    ∃ u v : R[X], u * f + v * g = C (Res f g) := by
  set m := f.natDegree with hm
  set n := g.natDegree with hn
  let M := matrix f g m n
  let last : Fin (m + n) := ⟨m + n - 1, by omega⟩
  let c : Fin (m + n) → R := fun j => M.adjugate j last
  have adj (i : Fin (m + n)) : ∑ j, M i j * c j = if i = last then M.det else 0 := by
    have := congrFun (congrFun (Matrix.mul_adjugate M) i) last
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨∑ j : Fin (m + n), if (j : ℕ) < n then C (c j) * X ^ (n - 1 - (j : ℕ)) else 0,
    ∑ j : Fin (m + n), if (j : ℕ) < n then 0 else C (c j) * X ^ (m + n - 1 - (j : ℕ)), ?_⟩
  have split : (∑ j : Fin (m + n), if (j : ℕ) < n then C (c j) * X ^ (n - 1 - (j : ℕ)) else 0) * f +
      (∑ j : Fin (m + n), if (j : ℕ) < n then 0 else C (c j) * X ^ (m + n - 1 - (j : ℕ))) * g =
      ∑ j, C (c j) * column f g m n j := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold column
    split_ifs <;> ring
  rw [split]
  ext k
  rw [finsetSum_coeff, coeff_C]
  simp only [coeff_C_mul]
  by_cases hk : k < m + n
  · have := adj ⟨m + n - 1 - k, by omega⟩
    simp only [M, matrix, Matrix.of_apply, last, Fin.mk.injEq] at this
    rw [show m + n - 1 - (m + n - 1 - k) = k by omega] at this
    simp only [mul_comm (c _)]
    rw [this]
    by_cases k0 : k = 0
    · subst k0
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right k0]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (column f g m n j).coeff k = 0 := by
      have := j.isLt
      unfold column
      split_ifs <;> rw [coeff_X_pow_mul'] <;> split_ifs <;> first
        | rfl
        | exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, mul_zero]

end Matrix

/-- `f` and `g` have a common root in `E`. -/
def Meet (E : Type*) [Field E] (f g : ℤ[X]) : Prop := ∃ z : E, aeval z f = 0 ∧ aeval z g = 0

lemma eval_through {F E : Type*} [Field F] [Field E] (i : F →+* E) (z : E) (f : ℤ[X]) :
    ((f.map (Int.castRingHom F)).map i).eval z = aeval z f := by
  rw [Polynomial.map_map, eval_map, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

/-- Step 1, the consequence: at a common root the left side of `uf + vg = ρ` is `0`. -/
lemma divides {f g : ℤ[X]} (hf : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) {E : Type*}
    [Field E] [Algebra (ZMod p) E] (h : Meet E f g) : (p : ℤ) ∣ Res f g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, e⟩ := bezout f g hf
  obtain ⟨z, hf, hg⟩ := h
  have t := congrArg (aeval z) e
  rw [map_add, map_mul, map_mul, hf, hg, mul_zero, mul_zero, add_zero, aeval_C] at t
  have : CharP E p := charP_of_injective_algebraMap' (ZMod p) p
  exact (CharP.intCast_eq_zero_iff E p _).mp (by simpa using t.symm)

/-- Step 2. If the leading coefficients do not vanish in the field `K`, the resultant of the images
is the image of `ρ`, so it is `0` exactly if the images have a common factor of positive degree. -/
lemma reduced {f g : ℤ[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) {K : Type*} [Field K]
    (lf : (f.leadingCoeff : K) ≠ 0) (lg : (g.leadingCoeff : K) ≠ 0) :
    ((Res f g : ℤ) : K) = 0 ↔ ∃ h : K[X], 0 < h.natDegree ∧ h ∣ f.map (Int.castRingHom K) ∧
      h ∣ g.map (Int.castRingHom K) := by
  let φ := Int.castRingHom K
  have df : (f.map φ).natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ lf
  have dg : (g.map φ).natDegree = g.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ lg
  have e : ((Res f g : ℤ) : K) = (f.map φ).resultant (g.map φ) f.natDegree g.natDegree := by
    rw [← det_eq df.le dg.le, matrix_map]
    exact RingHom.map_det φ _
  rw [e]
  exact PolynomialRoots.Resultant.commonFactor _ _ df dg hf hg

/-- A common factor of positive degree is the same as a common root in some larger field, by
ring.splitting.common. -/
lemma factor_iff_shared {K : Type w} [Field K] {f g : K[X]} (nz : f ≠ 0) :
    (∃ h : K[X], 0 < h.natDegree ∧ h ∣ f ∧ h ∣ g) ↔ RootCopy.Shared f g := by
  rw [← not_iff_not, ← RootCopy.common]
  constructor
  · intro no h h1 h2
    by_contra u
    refine no ⟨h, Nat.pos_of_ne_zero fun d => u ?_, h1, h2⟩
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree (ne_zero_of_dvd_ne_zero nz h1), d]
    rfl
  · rintro cop ⟨h, d, h1, h2⟩
    exact d.ne' (natDegree_eq_zero_of_isUnit (cop h1 h2))

/-- Part (b). -/
lemma atPrime {f g : ℤ[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) {p : ℕ} (hp : p.Prime)
    (lf : ¬ (p : ℤ) ∣ f.leadingCoeff) (lg : ¬ (p : ℤ) ∣ g.leadingCoeff) :
    (∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod p) E), Meet E f g) ↔ (p : ℤ) ∣ Res f g := by
  have : Fact p.Prime := ⟨hp⟩
  have lf' : (f.leadingCoeff : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have lg' : (g.leadingCoeff : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have nz : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro e
    have := natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod p)) lf'
    rw [e, natDegree_zero] at this
    omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, reduced hf hg lf' lg', factor_iff_shared nz]
  constructor
  · rintro ⟨E, _, _, z, h1, h2⟩
    exact ⟨E, inferInstance, algebraMap (ZMod p) E, z, by rwa [eval_through], by rwa [eval_through]⟩
  · rintro ⟨E, _, i, z, h1, h2⟩
    rw [eval_through] at h1 h2
    exact ⟨E, inferInstance, i.toAlgebra, z, h1, h2⟩

/-- Step 3, which is part (c). -/
lemma complex {f g : ℤ[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    Res f g = 0 ↔ Meet ℂ f g := by
  have lead {q : ℤ[X]} (hq : 0 < q.natDegree) : (q.leadingCoeff : ℂ) ≠ 0 := by
    rw [Int.cast_ne_zero, leadingCoeff_ne_zero]
    rintro rfl
    simp at hq
  have at_root (q : ℤ[X]) (z : ℂ) :
      (q.map (Int.castRingHom ℂ)).eval z = aeval z q := by
    rw [eval_map, aeval_def]; rfl
  rw [← Int.cast_eq_zero (α := ℂ), reduced hf hg (lead hf) (lead hg)]
  constructor
  · rintro ⟨h, d, ⟨s, hs⟩, ⟨t, ht⟩⟩
    obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp d)
    refine ⟨z, ?_, ?_⟩
    · rw [← at_root, hs, eval_mul, hz.eq_zero, zero_mul]
    · rw [← at_root, ht, eval_mul, hz.eq_zero, zero_mul]
  · rintro ⟨z, h1, h2⟩
    refine ⟨X - C z, by rw [natDegree_X_sub_C]; norm_num, ?_, ?_⟩
    · rw [dvd_iff_isRoot, IsRoot.def, at_root, h1]
    · rw [dvd_iff_isRoot, IsRoot.def, at_root, h2]

section Example
open private division from Arche.Lessons.PolynomialRoots.Resultant

/-- The multiplication by `g` on the remainders modulo `f` sends `v` to `r` if `f` divides
`gv - r`. -/
lemma mu_eq {K : Type*} [Field K] {m n : ℕ} {f g : K[X]} (hf : f.natDegree = m) (nz : f ≠ 0)
    (hg : g.natDegree ≤ n) (v r : degreeLT K m) (h : f ∣ g * v.val - r.val) :
    PolynomialRoots.Resultant.mu f g hf nz hg v = r := by
  let y := PolynomialRoots.Resultant.coordinates f g hf nz hg (v, 0)
  have eq : f * y.2.val + 1 * y.1.val = f * 0 + g * v.val :=
    congrArg Subtype.val ((division f hf nz n).apply_symm_apply (sylvesterMap f g hf.le hg (v, 0)))
  have d : f ∣ y.1.val - r.val := by
    have e : y.1.val - r.val = (g * v.val - r.val) - f * y.2.val := by linear_combination eq
    rw [e]
    exact dvd_sub h (dvd_mul_right _ _)
  change y.1 = r
  apply Subtype.ext
  rw [← sub_eq_zero]
  by_contra ne
  have lt := degree_le_of_dvd d ne
  rw [degree_eq_natDegree nz, hf] at lt
  exact (mem_degreeLT.mp (y.1 - r).property).not_ge lt

/-- Step 4: the determinant of the multiplication by `X³ - X - 1` on the remainders `a + bX`
modulo `X² + 1`, which sends `1` to `-1 - 2X` and `X` to `2 - X`, is `5`. -/
lemma example_res : Res (X ^ 2 + 1 : ℤ[X]) (X ^ 3 - X - 1) = 5 := by
  have d1 : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have d2 : (X ^ 3 - X - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  have e1 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have e2 : (X ^ 3 - X - 1 : ℚ[X]).natDegree ≤ 3 := by compute_degree!
  have mon : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have nz := mon.ne_zero
  have cast : ((Res (X ^ 2 + 1 : ℤ[X]) (X ^ 3 - X - 1) : ℤ) : ℚ) =
      (X ^ 2 + 1 : ℚ[X]).resultant (X ^ 3 - X - 1) 2 3 := by
    unfold Res
    rw [d1, d2, ← det_eq e1.le e2]
    have := matrix_map (Int.castRingHom ℚ) (X ^ 2 + 1) (X ^ 3 - X - 1) 2 3
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_one] at this
    rw [this]
    exact RingHom.map_det (Int.castRingHom ℚ) _
  have small (a b : ℚ) : C a + C b * X ∈ degreeLT ℚ 2 := by
    rw [mem_degreeLT, add_comm]
    exact degree_linear_lt
  let T := PolynomialRoots.Resultant.mu (X ^ 2 + 1 : ℚ[X]) (X ^ 3 - X - 1) e1 nz e2
  have one : T ⟨C 1 + C 0 * X, small 1 0⟩ = ⟨C (-1) + C (-2) * X, small _ _⟩ :=
    mu_eq e1 nz e2 _ _ ⟨X, by simp [show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]; ring⟩
  have two : T ⟨C 0 + C 1 * X, small 0 1⟩ = ⟨C 2 + C (-1) * X, small _ _⟩ :=
    mu_eq e1 nz e2 _ _ ⟨X ^ 2 - 2, by simp [show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]; ring⟩
  let b := degreeLT.basis ℚ 2
  have b0 : b 0 = ⟨C 1 + C 0 * X, small 1 0⟩ := Subtype.ext (by simp [b])
  have b1 : b 1 = ⟨C 0 + C 1 * X, small 0 1⟩ := Subtype.ext (by simp [b])
  have mat : LinearMap.toMatrix b b T = !![-1, 2; -2, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j
    · change b.repr (T (b 0)) i = _
      rw [b0, one]
      fin_cases i <;> simp [b, coeff_X, coeff_C, -map_neg]
    · change b.repr (T (b 1)) i = _
      rw [b1, two]
      fin_cases i <;> simp [b, coeff_X, coeff_C, -map_neg]
  have five : (X ^ 2 + 1 : ℚ[X]).resultant (X ^ 3 - X - 1) 2 3 = 5 := by
    rw [PolynomialRoots.Resultant.block _ _ e1 nz e2, mon.leadingCoeff, one_pow, one_mul]
    change LinearMap.det T = 5
    rw [← LinearMap.det_toMatrix b, mat, Matrix.det_fin_two_of]
    norm_num
  rw [five] at cast
  exact_mod_cast cast

lemma identity : (-2 * X ^ 2 + X + 4) * (X ^ 2 + 1) + (2 * X - 1) * (X ^ 3 - X - 1) =
    (5 : ℤ[X]) := by ring

end Example

/-- ring.factoring.meeting-primes.proof, the three parts and the example. -/
theorem meetingPrimes :
    (∀ f g : ℤ[X], 0 < f.natDegree → 0 < g.natDegree →
      ((∃ u v : ℤ[X], u * f + v * g = C (Res f g)) ∧
        ∀ p : ℕ, p.Prime → ∀ (E : Type w) [Field E] [Algebra (ZMod p) E],
          (∃ z : E, aeval z f = 0 ∧ aeval z g = 0) → (p : ℤ) ∣ Res f g) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → ¬ (p : ℤ) ∣ g.leadingCoeff →
        ((∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod p) E) (z : E),
          aeval z f = 0 ∧ aeval z g = 0) ↔ (p : ℤ) ∣ Res f g)) ∧
      (Res f g = 0 ↔ ∃ z : ℂ, aeval z f = 0 ∧ aeval z g = 0)) ∧
    (Res (X ^ 2 + 1 : ℤ[X]) (X ^ 3 - X - 1) = 5 ∧
      (-2 * X ^ 2 + X + 4) * (X ^ 2 + 1) + (2 * X - 1) * (X ^ 3 - X - 1) = (5 : ℤ[X]) ∧
      (¬ ∃ z : ℂ, aeval z (X ^ 2 + 1 : ℤ[X]) = 0 ∧ aeval z (X ^ 3 - X - 1 : ℤ[X]) = 0) ∧
      (aeval (2 : ZMod 5) (X ^ 2 + 1 : ℤ[X]) = 0 ∧
        aeval (2 : ZMod 5) (X ^ 3 - X - 1 : ℤ[X]) = 0) ∧
      ∀ p : ℕ, p.Prime → ∀ (E : Type w) [Field E] [Algebra (ZMod p) E],
        (∃ z : E, aeval z (X ^ 2 + 1 : ℤ[X]) = 0 ∧ aeval z (X ^ 3 - X - 1 : ℤ[X]) = 0) →
          p = 5) := by
  have d1 : 0 < (X ^ 2 + 1 : ℤ[X]).natDegree := by
    rw [show (X ^ 2 + 1 : ℤ[X]).natDegree = 2 by compute_degree!]; norm_num
  have d2 : 0 < (X ^ 3 - X - 1 : ℤ[X]).natDegree := by
    rw [show (X ^ 3 - X - 1 : ℤ[X]).natDegree = 3 by compute_degree!]; norm_num
  refine ⟨fun f g hf hg => ⟨⟨bezout f g hf, fun p hp E _ _ h => divides hf hp h⟩,
    fun p hp lf lg => atPrime hf hg hp lf lg, complex hf hg⟩,
    example_res, identity, fun h => ?_, ⟨?_, ?_⟩, fun p hp E _ _ h => ?_⟩
  · have := (complex d1 d2).mpr h
    rw [example_res] at this
    norm_num at this
  · simp only [map_add, map_pow, aeval_X, map_one]; decide
  · simp only [map_sub, map_pow, aeval_X, map_one]; decide
  · have := divides d1 hp h
    rw [example_res] at this
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (by exact_mod_cast this)

end Arche.Lessons.Next.N1Factoring.Meeting
