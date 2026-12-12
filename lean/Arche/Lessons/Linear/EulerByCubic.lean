import Mathlib
import Arche.Lessons.Linear.EulerRotation

namespace Arche.Lessons.Linear.EulerByCubic

open Matrix Polynomial EulerRotation
open scoped ComplexConjugate ComplexOrder

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ
local notation "SO" => specialOrthogonalGroup (Fin 3) ℝ
local notation "ι" => Complex.ofRealHom

/-- grp.linear.euler-rotation-theorem.proof-real-root-of-the-cubic.
roots: count with multiplicity and evaluate the factorization at zero. -/
private theorem threeRoots (A : M) (ha : A ∈ SO) :
    ∃ a b c : ℂ, A.charpoly.map ι = (X - C a) * (X - C b) * (X - C c) ∧
      a * b * c = 1 := by
  let p := A.charpoly.map ι
  have mon : p.Monic := A.charpoly_monic.map ι
  have deg : p.natDegree = 3 := by
    unfold p; rw [natDegree_map]
    simp
  have split : p.Splits := IsAlgClosed.splits _
  obtain ⟨a, b, c, h⟩ := Multiset.card_eq_three.mp (split.natDegree_eq_card_roots.symm.trans deg)
  have fac : p = (X - C a) * (X - C b) * (X - C c) := by
    rw [split.eq_prod_roots_of_monic mon, h]
    simp [mul_assoc]
  refine ⟨a, b, c, fac, ?_⟩
  have zero : p.eval 0 = -1 := by
    have d : A.charpoly.eval 0 = -1 := by
      rw [eval_charpoly, map_zero, zero_sub, det_neg, Fintype.card_fin, show A.det = 1 from ha.2]
      norm_num
    simpa [p] using congrArg ι d
  rw [fac] at zero
  simpa using zero

/-- grp.linear.euler-rotation-theorem.proof-real-root-of-the-cubic.
modulus-one: compare the Hermitian square of an eigenvector before and after A. -/
private theorem modulusOne (A : M) (ha : A ∈ SO) (l : ℂ)
    (hl : (A.charpoly.map ι).eval l = 0) : ‖l‖ = 1 := by
  let B := A.map ι
  have orth : Bᵀ * B = 1 := by
    have h := congrArg (fun D : M => D.map ι) ((mem_orthogonalGroup_iff' _ _).mp ha.1)
    simp [Matrix.map_mul] at h
    exact h
  rw [← charpoly_map, eval_charpoly] at hl
  obtain ⟨z, hz, hk⟩ := exists_mulVec_eq_zero_iff.mpr hl
  have eig : B *ᵥ z = l • z := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply] at hk
    simpa [B, funext_iff, mulVec_diagonal] using hk.symm
  have bar : B *ᵥ star z = star l • star z := by
    have realB : Bᴴ = Bᵀ := by ext; simp [B]
    have eq := congrArg star eig
    rw [star_mulVec, realB, vecMul_transpose, star_smul] at eq
    exact eq
  have nonzero : star z ⬝ᵥ z ≠ 0 := mt dotProduct_star_self_eq_zero.mp hz
  have calcEq : star z ⬝ᵥ z = star l * l * (star z ⬝ᵥ z) := by
    calc
      _ = star z ⬝ᵥ ((Bᵀ * B) *ᵥ z) := by rw [orth, one_mulVec]
      _ = (B *ᵥ star z) ⬝ᵥ (B *ᵥ z) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      _ = _ := by rw [bar, eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have unit : star l * l = 1 := mul_right_cancel₀ nonzero (calcEq.symm.trans (one_mul _).symm)
  rw [Complex.star_def, mul_comm, Complex.mul_conj] at unit
  have sq : ‖l‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast unit
  nlinarith [norm_nonneg l]

/-- grp.linear.euler-rotation-theorem.proof-real-root-of-the-cubic.
root-one: renumber the factors to put the chosen real root last. -/
private theorem renumber (p : ℂ[X]) (r : ℂ) (hr : p.eval r = 0)
    (roots : ∃ a b c : ℂ, p = (X - C a) * (X - C b) * (X - C c) ∧ a * b * c = 1) :
    ∃ a b : ℂ, p = (X - C a) * (X - C b) * (X - C r) ∧ a * b * r = 1 := by
  obtain ⟨a, b, c, fac, prod⟩ := roots
  rw [fac] at hr
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hr
  rcases hr with (rfl | rfl) | rfl
  · exact ⟨b, c, by rw [fac]; ring, by rw [← prod]; ring⟩
  · exact ⟨a, c, by rw [fac]; ring, by rw [← prod]; ring⟩
  · exact ⟨a, b, fac, prod⟩

/-- grp.linear.euler-rotation-theorem.proof-real-root-of-the-cubic.
root-one: the remaining quadratic has real coefficients. -/
private theorem quadratic (p : ℝ[X]) (r : ℝ) (hr : p.IsRoot r) (a b : ℂ)
    (fac : p.map ι = (X - C a) * (X - C b) * (X - C (ι r))) :
    (conj a ≠ a → b = conj a) ∧ (conj a = a → conj b = b) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
  have pair : q.map ι = (X - C a) * (X - C b) := by
    rw [hq, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, mul_comm] at fac
    exact mul_right_cancel₀ (X_sub_C_ne_zero _) fac
  constructor
  · intro hn
    have root : (q.map ι).eval a = 0 := by simp [pair]
    have same : (conj : ℂ →+* ℂ).comp ι = ι := by ext; simp
    have h := eval_map_apply (p := q.map ι) (starRingEnd ℂ) a
    rw [Polynomial.map_map, same, root, map_zero, pair] at h
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at h
    exact (h.resolve_left hn).symm
  · intro realA
    have sum : ι (q.coeff 1) = -a - b := by
      rw [← coeff_map, pair, coeff_mul_X_sub_C]
      simp
    have eq := congrArg (starRingEnd ℂ) sum
    simp only [map_sub, map_neg, realA, Complex.ofRealHom_eq_coe, Complex.conj_ofReal] at eq
    exact sub_right_injective (eq.symm.trans sum)

/-- grp.linear.euler-rotation-theorem.proof-real-root-of-the-cubic.
root-one (core): use odd degree first, then conjugacy or three real signs. -/
private theorem rootOne (A : M)
    (roots : ∃ a b c : ℂ, A.charpoly.map ι = (X - C a) * (X - C b) * (X - C c) ∧
      a * b * c = 1)
    (unit : ∀ l : ℂ, (A.charpoly.map ι).eval l = 0 → ‖l‖ = 1) :
    (1 - A).det = 0 := by
  have odd : Odd A.charpoly.natDegree := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; norm_num
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree odd
  have realRoot : (A.charpoly.map ι).eval (ι r) = 0 := by
    rw [eval_map_apply, hr.eq_zero, map_zero]
  obtain ⟨a, b, fac, prod⟩ := renumber _ _ realRoot roots
  have signs (l : ℂ) (hl : ‖l‖ = 1) (realL : conj l = l) : l = 1 ∨ l = -1 := by
    have h := Complex.mul_conj' l
    rw [realL, hl, Complex.ofReal_one, one_pow, ← sq] at h
    exact sq_eq_one_iff.mp h
  have sr := signs _ (unit _ realRoot) (show conj (ι r) = ι r by simp)
  have ua := unit a (by simp [fac])
  have ub := unit b (by simp [fac])
  obtain ⟨pair, both⟩ := quadratic _ _ hr a b fac
  have one : a = 1 ∨ b = 1 ∨ ι r = 1 := by
    by_cases h : conj a = a
    · rcases signs a ua h with e | e
      · exact Or.inl e
      rcases signs b ub (both h) with f | f
      · exact Or.inr (Or.inl f)
      rcases sr with g | g
      · exact Or.inr (Or.inr g)
      norm_num [e, f, g] at prod
    · have ab : a * b = 1 := by rw [pair h, Complex.mul_conj', ua]; simp
      rw [ab, one_mul] at prod
      exact Or.inr (Or.inr prod)
  have root : A.charpoly.eval 1 = 0 := by
    apply Complex.ofRealHom.injective
    rw [← eval_map_apply, map_one, map_zero, fac]
    rcases one with e | e | e <;> simp [e]
  rwa [eval_charpoly, map_one] at root

/-- grp.linear.euler-rotation-theorem.proof-real-root-of-the-cubic.
Euler's theorem by the real root of the characteristic cubic. -/
theorem eulerByCubic (A : M) (ha : A ∈ SO) :
    (∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u) ∧
    ∀ u : V, u ⬝ᵥ u = 1 → A *ᵥ u = u → RotationFacts A u := by
  -- roots
  have roots := threeRoots A ha
  -- modulus-one
  have unit := modulusOne A ha
  -- root-one (core)
  have singular := rootOne A roots unit
  -- unit-vector
  have unitVector : ∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u := by
    obtain ⟨x, hx, hk⟩ := exists_mulVec_eq_zero_iff.mpr singular
    have he : A *ᵥ x = x := by rw [sub_mulVec, one_mulVec, sub_eq_zero] at hk; exact hk.symm
    have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹ • x, ?_, by rw [mulVec_smul, he]⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, ← sq, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  -- normal-form
  exact ⟨unitVector, rotation A ha⟩

end Arche.Lessons.Linear.EulerByCubic
