import Arche.Lessons.First.L2Annihilate.Examples
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneMoreThanItself

/-!
Certificates for the drills of
`library/drills/dev.lin.annihilate.equation.one-more-than-itself.yaml`.

An operator on `V` is an element of `Module.End ℝ V`. A number in an equation between operators stands
for that multiple of the identity, and the product of operators is their composition.
-/

open Polynomial Module

/-- **The inverse from `T³ = 2T + 1`.** On every real vector space `T² - 2` is the inverse of such a
`T`, on both sides, and nothing else is a left or a right inverse. The numbers `1, 0, -2` are the only
ones that are right for every such `T`: there is one `T` on `ℝ³` that leaves no other choice.
Last, `T - 1`, the inverse for `T² = T + 1`, is not right for every such `T`. -/
theorem find_the_inverse :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V), T ^ 3 = 2 * T + 1 →
      (T * (T ^ 2 - 2) = 1 ∧ (T ^ 2 - 2) * T = 1) ∧
      (T ^ 2 - 2 = (1 : ℝ) • T ^ 2 + (0 : ℝ) • T + (-2 : ℝ) • 1) ∧
      ∀ S : End ℝ V, (S * T = 1 ∨ T * S = 1) → S = T ^ 2 - 2) ∧
    (∃ T : End ℝ (Fin 3 → ℝ), T ^ 3 = 2 * T + 1 ∧
      ∀ a b c : ℝ, T * (a • T ^ 2 + b • T + c • 1) = 1 → a = 1 ∧ b = 0 ∧ c = -2) ∧
    ∃ T : End ℝ ℝ, T ^ 3 = 2 * T + 1 ∧ T * (T - 1) ≠ 1 := by
  refine ⟨?_, ?_, -1, ?_, ?_⟩
  · intro V _ _ T h
    have h1 : T * (T ^ 2 - 2) = 1 := by
      have : T * (T ^ 2 - 2) = T ^ 3 - 2 * T := by noncomm_ring
      rw [this, h]; abel
    have h2 : (T ^ 2 - 2) * T = 1 := by
      have : (T ^ 2 - 2) * T = T ^ 3 - 2 * T := by noncomm_ring
      rw [this, h]; abel
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · ext v
      simp [sub_eq_add_neg, two_smul]
    · rintro S (hS | hS)
      · exact left_inv_eq_right_inv hS h1
      · exact (left_inv_eq_right_inv h2 hS).symm
  · let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 2; 0, 1, 0]
    let φ := Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin 3)
    refine ⟨φ M, ?_, ?_⟩
    · have hM : M ^ 3 = 2 * M + 1 := by
        rw [two_mul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      rw [← map_pow, hM, map_add, map_mul, map_one, map_ofNat]
    · intro a b c h
      have h' : M * (a • M ^ 2 + b • M + c • 1) = 1 := by
        apply φ.injective
        simpa only [map_mul, map_add, map_smul, map_pow, map_one] using h
      have e0 := congrFun (congrFun h' 0) 0
      have e1 := congrFun (congrFun h' 1) 0
      have e2 := congrFun (congrFun h' 2) 0
      simp [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] at e0 e1 e2
      exact ⟨e0, e2, by linarith⟩
  · ext; norm_num [pow_succ]
  · intro h
    have := LinearMap.congr_fun h 1
    norm_num at this

/-- **The eigenvalues that `T³ = 4T` allows.** On every real vector space other than `{0}` the numbers
that occur as eigenvalues of operators with this equation are exactly `0`, `2` and `-2`; so `1` and `4`
do not occur. For each of the three the operator `v ↦ l v` satisfies the equation. On every real space an
eigenvalue satisfies `l³ = 4l`. -/
theorem which_eigenvalues {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (∀ (T : End ℝ V) (l : ℝ) (v : V), T ^ 3 = 4 * T → v ≠ 0 → T v = l • v →
      l ^ 3 = 4 * l ∧ (l = 0 ∨ l = 2 ∨ l = -2)) ∧
    (Nontrivial V →
      {l : ℝ | ∃ T : End ℝ V, T ^ 3 = 4 * T ∧ ∃ v, v ≠ 0 ∧ T v = l • v} = {0, 2, -2} ∧
      ∀ l ∈ ({0, 2, -2} : Set ℝ), (l • (1 : End ℝ V)) ^ 3 = 4 * (l • 1)) ∧
    (1 : ℝ) ∉ ({0, 2, -2} : Set ℝ) ∧ (4 : ℝ) ∉ ({0, 2, -2} : Set ℝ) := by
  have key : ∀ (T : End ℝ V) (l : ℝ) (v : V), T ^ 3 = 4 * T → v ≠ 0 → T v = l • v →
      l ^ 3 = 4 * l ∧ (l = 0 ∨ l = 2 ∨ l = -2) := by
    intro T l v h hv hl
    have e : (l ^ 3) • v = (4 * l) • v := by
      have := LinearMap.congr_fun h v
      have h4 : (4 : End ℝ V) (l • v) = (4 : ℝ) • l • v := by
        rw [Module.End.ofNat_apply, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, hl, map_smul, smul_smul] at this
      rw [← smul_smul 4 l v, ← h4, map_smul, ← this]
      congr 1; ring
    have e' := smul_left_injective ℝ hv e
    refine ⟨e', ?_⟩
    have : l * ((l - 2) * (l + 2)) = 0 := by linear_combination e'
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · rcases mul_eq_zero.1 h with h | h
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr (by linarith))
  have occ : ∀ l ∈ ({0, 2, -2} : Set ℝ), (l • (1 : End ℝ V)) ^ 3 = 4 * (l • 1) := by
    intro l hl
    have h4 : (4 : End ℝ V) = (4 : ℝ) • 1 := by
      ext v; simp [← Nat.cast_smul_eq_nsmul ℝ]
    have : l ^ 3 = 4 * l := by
      rcases hl with rfl | rfl | rfl <;> norm_num
    rw [smul_pow, one_pow, this, h4, smul_mul_smul_comm, one_mul]
  refine ⟨key, fun _ => ⟨?_, occ⟩, by norm_num, by norm_num⟩
  ext l
  constructor
  · rintro ⟨T, h, v, hv, hl⟩
    simpa using (key T l v h hv hl).2
  · intro hl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨l • 1, occ l hl, v, hv, by simp⟩

/-- `p` is a monic polynomial with `p(T) = 0`, and no polynomial other than `0` that gives `0` at `T`
has a smaller degree. -/
def IsShortest {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V) (p : ℝ[X]) : Prop :=
  p.Monic ∧ aeval T p = 0 ∧ ∀ q : ℝ[X], q ≠ 0 → aeval T q = 0 → p.natDegree ≤ q.natDegree

/-- The shortest equation divides every other one: division with remainder. -/
lemma IsShortest.dvd {V : Type*} [AddCommGroup V] [Module ℝ V] {T : End ℝ V} {p q : ℝ[X]}
    (h : IsShortest T p) (hq : aeval T q = 0) : p ∣ q := by
  rw [← modByMonic_eq_zero_iff_dvd h.1]
  by_contra hr
  have hrT : aeval T (q %ₘ p) = 0 := by
    have := congrArg (aeval T) (modByMonic_add_div q p)
    simpa [h.2.1, hq] using this
  by_cases h1 : p = 1
  · subst h1; simp at hr
  · exact absurd (h.2.2 _ hr hrT) (not_le.2 (natDegree_modByMonic_lt q h.1 h1))

/-- The monic divisors of `(t - 1)(t - 2)` other than `1`. -/
lemma monic_divisors {p : ℝ[X]} (hp : p.Monic) (hd : p ∣ ((X - 1) * (X - 2) : ℝ[X]))
    (hne : p ≠ 1) :
    p = X - 1 ∨ p = X - 2 ∨ p = (X - 1) * (X - 2) := by
  have c1 : (X - 1 : ℝ[X]) = X - C 1 := by simp
  have c2 : (X - 2 : ℝ[X]) = X - C 2 := rfl
  rw [c1, c2] at hd ⊢
  have i1 : Irreducible (X - C 1 : ℝ[X]) := irreducible_X_sub_C 1
  have i2 : Irreducible (X - C 2 : ℝ[X]) := irreducible_X_sub_C 2
  have m1 : (X - C 1 : ℝ[X]).Monic := monic_X_sub_C 1
  have m2 : (X - C 2 : ℝ[X]).Monic := monic_X_sub_C 2
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases i1.dvd_iff.1 ha with ha | ha <;>
    rcases i2.dvd_iff.1 hb with hb | hb
  · exact absurd (hp.eq_one_of_isUnit (ha.mul hb)) hne
  · exact .inr (.inl (eq_of_monic_of_associated hp m2
      ((associated_unit_mul_left b a ha).trans hb.symm)))
  · exact .inl (eq_of_monic_of_associated hp m1 ((associated_mul_unit_left a b hb).trans ha.symm))
  · exact .inr (.inr (eq_of_monic_of_associated hp (m1.mul m2) (ha.symm.mul_mul hb.symm)))

/-- On a space other than `{0}` a polynomial of degree `0` is no equation. -/
lemma pos {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V] (T : End ℝ V) (q : ℝ[X])
    (hq : q ≠ 0) (h : aeval T q = 0) : 1 ≤ q.natDegree := by
  by_contra hd
  have hc := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  rw [hc, aeval_C, FaithfulSMul.algebraMap_eq_zero_iff] at h
  exact hq (by rw [hc, h, C_0])

/-- First part of `two_equations`: no other polynomial can be the shortest. -/
lemma two_equations_only :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V] (T : End ℝ V) (p : ℝ[X]),
      aeval T ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 →
      aeval T ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 → IsShortest T p →
      p ∣ ((X - 1) * (X - 2) : ℝ[X]) ∧ p ≠ 1 ∧ (p = X - 1 ∨ p = X - 2 ∨ p = (X - 1) * (X - 2)) ∧
      p ≠ X - 3 ∧ p ≠ (X - 1) ^ 2) := by
  intro V _ _ _ T p h1 h2 hp
  have hd : p ∣ ((X - 1) * (X - 2) : ℝ[X]) := by
    have e : ((X - 1) * (X - 2) : ℝ[X]) =
        C (1 / 2) * ((X - 1) ^ 2 * (X - 2) - (X - 1) * (X - 2) * (X - 3)) := by
      have : (C (1 / 2) : ℝ[X]) * 2 = 1 := by
        rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num
      linear_combination (-(X - 1) * (X - 2)) * this
    rw [e]
    exact (dvd_sub (hp.dvd h1) (hp.dvd h2)).mul_left _
  have hne : p ≠ 1 := by
    rintro rfl
    simpa using pos T 1 one_ne_zero hp.2.1
  have three := monic_divisors hp.1 hd hne
  refine ⟨hd, hne, three, ?_, ?_⟩
  · rintro rfl
    have := eval_dvd (x := 3) hd
    norm_num at this
  · intro h
    rw [h] at three
    rcases three with h | h | h <;> have := congrArg (eval 3) h <;> norm_num at this

/-- Second part of `two_equations`: the numbers `1` and `2`. -/
lemma two_equations_numbers :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V],
      (aeval (1 : End ℝ V) ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ∧
        aeval (1 : End ℝ V) ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 ∧
        IsShortest (1 : End ℝ V) (X - 1)) ∧
      (aeval (2 : End ℝ V) ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ∧
        aeval (2 : End ℝ V) ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 ∧
        IsShortest (2 : End ℝ V) (X - 2))) := by
  have c1 : (X - 1 : ℝ[X]) = X - C 1 := by simp
  have c2 : (X - 2 : ℝ[X]) = X - C 2 := rfl
  have m1 : (X - 1 : ℝ[X]).Monic := c1 ▸ monic_X_sub_C 1
  have m2 : (X - 2 : ℝ[X]).Monic := c2 ▸ monic_X_sub_C 2
  have d1 : (X - 1 : ℝ[X]).natDegree = 1 := c1 ▸ natDegree_X_sub_C 1
  have d2 : (X - 2 : ℝ[X]).natDegree = 1 := c2 ▸ natDegree_X_sub_C 2
  intro V _ _ _
  have z1 : aeval (1 : End ℝ V) (X - 1 : ℝ[X]) = 0 := by rw [map_sub, aeval_X, map_one, sub_self]
  have z2 : aeval (2 : End ℝ V) (X - 2 : ℝ[X]) = 0 := by
    rw [map_sub, aeval_X, map_ofNat, sub_self]
  refine ⟨⟨?_, ?_, m1, z1, fun q hq h => d1.trans_le (pos _ q hq h)⟩,
    ⟨?_, ?_, m2, z2, fun q hq h => d2.trans_le (pos _ q hq h)⟩⟩
  · rw [map_mul, map_pow, z1, zero_pow two_ne_zero, zero_mul]
  · rw [map_mul, map_mul, z1, zero_mul, zero_mul]
  · rw [map_mul, z2, mul_zero]
  · rw [map_mul, map_mul, z2, mul_zero, zero_mul]

/-- Third part of `two_equations`: the diagonal matrix. -/
lemma two_equations_diagonal :
    (let D : End ℝ (Fin 2 → ℝ) := Matrix.toLinAlgEquiv' !![1, 0; 0, 2];
      aeval D ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ∧
      aeval D ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 ∧
      IsShortest D ((X - 1) * (X - 2))) := by
  have c1 : (X - 1 : ℝ[X]) = X - C 1 := by simp
  have c2 : (X - 2 : ℝ[X]) = X - C 2 := rfl
  have m1 : (X - 1 : ℝ[X]).Monic := c1 ▸ monic_X_sub_C 1
  have m2 : (X - 2 : ℝ[X]).Monic := c2 ▸ monic_X_sub_C 2
  intro D
  have hD : D = Matrix.toLinAlgEquiv' !![1, 0; 0, 2] := rfl
  have e0 : D ![1, 0] = (1 : ℝ) • ![1, 0] := by
    ext i; fin_cases i <;> simp [hD, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
  have e1 : D ![0, 1] = (2 : ℝ) • ![0, 1] := by
    ext i; fin_cases i <;> simp [hD, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
  have zero : aeval D ((X - 1) * (X - 2) : ℝ[X]) = 0 := by
    have h : ∀ q : ℝ[X], aeval D q = Matrix.toLinAlgEquiv' (aeval !![(1 : ℝ), 0; 0, 2] q) :=
      fun q => aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin 2)).toAlgHom _ q
    rw [h]
    have : aeval !![(1 : ℝ), 0; 0, 2] ((X - 1) * (X - 2) : ℝ[X]) = 0 := by
      rw [c1, c2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.algebraMap_matrix_apply]
    rw [this, map_zero]
  refine ⟨?_, ?_, m1.mul m2, zero, fun q hq h => ?_⟩
  · rw [show ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = (X - 1) * ((X - 1) * (X - 2)) by ring, map_mul,
      zero, mul_zero]
  · rw [mul_comm, map_mul, zero, mul_zero]
  · -- both `1` and `2` are roots of `q`
    have r : ∀ (l : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → D v = l • v → q.IsRoot l := by
      intro l v hv hl
      have := Module.End.aeval_apply_of_hasEigenvector (p := q)
        (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hl, hv⟩)
      rw [h, LinearMap.zero_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_right hv
    have r1 := r 1 _ (fun h => by simpa using congrFun h 0) e0
    have r2 := r 2 _ (fun h => by simpa using congrFun h 1) e1
    have cop : IsCoprime (X - 1 : ℝ[X]) (X - 2) := by
      rw [c1, c2]; exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num)
    exact natDegree_le_of_dvd
      (cop.mul_dvd (c1 ▸ dvd_iff_isRoot.2 r1) (c2 ▸ dvd_iff_isRoot.2 r2)) hq

/-- **Two equations.** Let `V` be a real vector space other than `{0}`, and let `(t - 1)²(t - 2)` and
`(t - 1)(t - 2)(t - 3)` give `0` at `T`. The monic polynomial of smallest degree that gives `0` at `T`
divides `(t - 1)(t - 2)` and is `t - 1`, `t - 2` or `(t - 1)(t - 2)`; it is neither `t - 3` nor
`(t - 1)²`. The three occur: for `T = 1` and `T = 2` on every such space, and for the diagonal matrix
with `1` and `2`. -/
theorem two_equations :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V] (T : End ℝ V) (p : ℝ[X]),
      aeval T ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 →
      aeval T ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 → IsShortest T p →
      p ∣ ((X - 1) * (X - 2) : ℝ[X]) ∧ p ≠ 1 ∧ (p = X - 1 ∨ p = X - 2 ∨ p = (X - 1) * (X - 2)) ∧
      p ≠ X - 3 ∧ p ≠ (X - 1) ^ 2) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V],
      (aeval (1 : End ℝ V) ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ∧
        aeval (1 : End ℝ V) ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 ∧
        IsShortest (1 : End ℝ V) (X - 1)) ∧
      (aeval (2 : End ℝ V) ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ∧
        aeval (2 : End ℝ V) ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 ∧
        IsShortest (2 : End ℝ V) (X - 2))) ∧
    (let D : End ℝ (Fin 2 → ℝ) := Matrix.toLinAlgEquiv' !![1, 0; 0, 2];
      aeval D ((X - 1) ^ 2 * (X - 2) : ℝ[X]) = 0 ∧
      aeval D ((X - 1) * (X - 2) * (X - 3) : ℝ[X]) = 0 ∧
      IsShortest D ((X - 1) * (X - 2))) :=
  ⟨two_equations_only, two_equations_numbers, two_equations_diagonal⟩

/-- `d` is the smallest degree of a polynomial `f ≠ 0` with `f(A) = 0`. -/
def SmallestDegree (A : Matrix (Fin 3) (Fin 3) ℝ) (d : ℕ) : Prop :=
  IsLeast {n | ∃ f : ℝ[X], f ≠ 0 ∧ aeval A f = 0 ∧ f.natDegree = n} d

/-- A polynomial whose coefficients below `n` are `0`, and whose degree is below `n`, is `0`. -/
lemma eq_zero_of_low {f : ℝ[X]} {n : ℕ} (hd : f.natDegree < n) (h : ∀ i < n, f.coeff i = 0) :
    f = 0 := by
  ext i
  by_cases hi : i < n
  · simpa using h i hi
  · simpa using coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)

/-- **The degree of the shortest equation** of the three matrices: `2`, `2` and `3`. They satisfy
`(t - 2)(t - 5)`, `(t - 3)²` and `t³ - 1`. The first two are no multiples of the identity. The third
sends the first unit column to the second and that to the third, and these are independent. -/
theorem degree_of_the_shortest :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 2, 0; 0, 0, 5]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![3, 1, 0; 0, 3, 0; 0, 0, 3]
    let C' : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    (SmallestDegree A 2 ∧ SmallestDegree B 2 ∧ SmallestDegree C' 3) ∧
    (aeval A ((X - 2) * (X - 5) : ℝ[X]) = 0 ∧ aeval B ((X - 3) ^ 2 : ℝ[X]) = 0 ∧
      aeval C' (X ^ 3 - 1 : ℝ[X]) = 0) ∧
    ((¬ ∃ c : ℝ, A = c • 1) ∧ ¬ ∃ c : ℝ, B = c • 1) ∧
    C'.mulVec ![1, 0, 0] = ![0, 1, 0] ∧ (C' ^ 2).mulVec ![1, 0, 0] = ![0, 0, 1] ∧
    LinearIndependent ℝ ![(![1, 0, 0] : Fin 3 → ℝ), ![0, 1, 0], ![0, 0, 1]] := by
  intro A B C'
  have c2 : (X - 2 : ℝ[X]) = X - C 2 := rfl
  have c3 : (X - 3 : ℝ[X]) = X - C 3 := rfl
  have c5 : (X - 5 : ℝ[X]) = X - C 5 := rfl
  have zA : aeval A ((X - 2) * (X - 5) : ℝ[X]) = 0 := by
    rw [c2, c5]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply]
  have zB : aeval B ((X - 3) ^ 2 : ℝ[X]) = 0 := by
    rw [c3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply]
  have zC : aeval C' (X ^ 3 - 1 : ℝ[X]) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C', pow_succ]
  have dA : ((X - 2) * (X - 5) : ℝ[X]).natDegree = 2 := by
    rw [c2, c5, (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]; simp
  have dB : ((X - 3) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [c3, (monic_X_sub_C _).natDegree_pow]; simp
  have dC : (X ^ 3 - 1 : ℝ[X]).natDegree = 3 := by
    rw [← C_1, natDegree_X_pow_sub_C]
  refine ⟨⟨⟨⟨_, ?_, zA, dA⟩, ?_⟩, ⟨⟨_, ?_, zB, dB⟩, ?_⟩, ⟨⟨_, ?_, zC, dC⟩, ?_⟩⟩,
    ⟨zA, zB, zC⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · rintro _ ⟨f, hf, h, rfl⟩
    by_contra! hd
    rw [aeval_eq_sum_range' hd] at h
    have e0 := congrFun (congrFun h 0) 0
    have e2 := congrFun (congrFun h 2) 2
    simp [Finset.sum_range_succ, A] at e0 e2
    refine hf (eq_zero_of_low hd fun i hi => ?_)
    interval_cases i <;> linarith
  · exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · rintro _ ⟨f, hf, h, rfl⟩
    by_contra! hd
    rw [aeval_eq_sum_range' hd] at h
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 0) 1
    simp [Finset.sum_range_succ, B] at e0 e1
    refine hf (eq_zero_of_low hd fun i hi => ?_)
    interval_cases i <;> linarith
  · exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · rintro _ ⟨f, hf, h, rfl⟩
    by_contra! hd
    rw [aeval_eq_sum_range' hd] at h
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    have e2 := congrFun (congrFun h 2) 0
    simp [Finset.sum_range_succ, C', pow_two, Matrix.mul_apply, Fin.sum_univ_three] at e0 e1 e2
    refine hf (eq_zero_of_low hd fun i hi => ?_)
    interval_cases i <;> assumption
  · rintro ⟨c, h⟩
    have e0 := congrFun (congrFun h 0) 0
    have e2 := congrFun (congrFun h 2) 2
    simp [A] at e0 e2
    linarith
  · rintro ⟨c, h⟩
    have e1 := congrFun (congrFun h 0) 1
    simp [B] at e1
  · ext i; fin_cases i <;> simp [C', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp [C', pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    have := congrFun h i
    fin_cases i <;> simpa [Fin.sum_univ_three] using this

/-- **What follows from `P² = P`.** On every real vector space `(1 - P)² = 1 - P`, `(2P - 1)² = 1`, and
`Pw = w` for every `w` in the image. The operator `P(x, y) = (x, 0)` on the plane satisfies `P² = P`; it
is neither `0` nor `1`, and it is not injective. The last part: always the image of `1 - P` is the kernel of `P`. Not in the drill: `Pw = w` on the image,
and if `P` is injective, or surjective, then `P = 1`. -/
theorem what_follows :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (P : End ℝ V), P ^ 2 = P →
      (1 - P) ^ 2 = 1 - P ∧ (2 * P - 1) ^ 2 = 1 ∧ ∀ w ∈ LinearMap.range P, P w = w) ∧
    (∃ P : End ℝ (ℝ × ℝ), (∀ x y, P (x, y) = (x, 0)) ∧ P ^ 2 = P ∧ ¬ (P = 0 ∨ P = 1) ∧
      ¬ Function.Injective P) ∧
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (P : End ℝ V), P ^ 2 = P →
      LinearMap.range (1 - P) = LinearMap.ker P ∧
      (Function.Injective P → P = 1) ∧ (Function.Surjective P → P = 1) := by
  refine ⟨?_, ⟨LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro V _ _ P h
    refine ⟨?_, ?_, ?_⟩
    · have : (1 - P) ^ 2 = 1 - 2 * P + P ^ 2 := by noncomm_ring
      rw [this, h, two_mul]; abel
    · have : (2 * P - 1) ^ 2 = 4 * P ^ 2 - 4 * P + 1 := by noncomm_ring
      rw [this, h]; abel
    · rintro _ ⟨v, rfl⟩
      rw [pow_two] at h
      exact LinearMap.congr_fun h v
  · intro x y; simp
  · ext <;> simp [pow_two]
  · rintro (h | h)
    · simpa using congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
    · simpa using congrArg Prod.snd (LinearMap.congr_fun h (0, 1))
  · intro h
    have := @h (0, 1) (0, 0) (by simp)
    simp at this
  · intro V _ _ P h
    rw [pow_two] at h
    have hP : ∀ v, P (P v) = P v := LinearMap.congr_fun h
    refine ⟨?_, fun hi => LinearMap.ext fun v => hi (hP v), fun hs => LinearMap.ext fun w => ?_⟩
    · ext w
      constructor
      · rintro ⟨v, rfl⟩
        simp [hP]
      · intro hw
        exact ⟨w, by simp [LinearMap.mem_ker.1 hw]⟩
    · obtain ⟨v, rfl⟩ := hs w
      exact hP v

/-- **A projection with trace 2 in dimension 5.** Its image has dimension `2`, its kernel has dimension
`3`, and `1 + P` has determinant `4`. In a basis made of one of the image and one of the kernel the
matrix of `P` is diagonal with two ones and three zeros. On every real space of dimension `5` there is
such a `P`. -/
theorem trace_two {V : Type*} [AddCommGroup V] [Module ℝ V] (hV : finrank ℝ V = 5) :
    (∀ P : End ℝ V, P ^ 2 = P → LinearMap.trace ℝ V P = 2 →
      finrank ℝ (LinearMap.range P) = 2 ∧ finrank ℝ (LinearMap.ker P) = 3 ∧
      LinearMap.det (1 + P) = 4 ∧
      ∃ e : Basis (Fin 2 ⊕ Fin 3) ℝ V,
        (∀ i, e (.inl i) ∈ LinearMap.range P) ∧ (∀ j, e (.inr j) ∈ LinearMap.ker P) ∧
        LinearMap.toMatrix e e P = Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => 0)) ∧
    ∃ P : End ℝ V, P ^ 2 = P ∧ LinearMap.trace ℝ V P = 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  constructor
  · intro P h ht
    rw [pow_two] at h
    have hr : finrank ℝ (LinearMap.range P) = 2 := by
      rw [Arche.Lessons.First.L2Annihilate.Examples.trace_eq h] at ht
      exact_mod_cast ht
    have hk : finrank ℝ (LinearMap.ker P) = 3 := by
      have := LinearMap.finrank_range_add_finrank_ker P
      omega
    obtain ⟨e, hl, hr', he⟩ := Arche.Lessons.First.L2Annihilate.Examples.diagonal h
      (finBasisOfFinrankEq ℝ _ hr) (finBasisOfFinrankEq ℝ _ hk)
    refine ⟨hr, hk, ?_, e, fun i => hl i ▸ Subtype.property _, fun j => hr' j ▸ Subtype.property _,
      he⟩
    rw [← LinearMap.det_toMatrix e, map_add, he, LinearMap.toMatrix_one, ← Matrix.diagonal_one,
      Matrix.diagonal_add, Matrix.det_diagonal]
    simp [Fintype.prod_sum_type]
    norm_num
  · let b := finBasisOfFinrankEq ℝ V hV
    let d : Fin 5 → ℝ := ![1, 1, 0, 0, 0]
    refine ⟨Matrix.toLin b b (Matrix.diagonal d), ?_, ?_⟩
    · rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
      congr 2
      ext i; fin_cases i <;> simp [d]
    · rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_toLin, Matrix.trace_diagonal]
      simp [d, Fin.sum_univ_five]
      norm_num

/-- `T` satisfies an equation `a₀ + a₁T + … + aₘTᵐ = 0` in which not all the numbers are `0`. -/
def HasEquation (T : End ℝ ℝ[X]) : Prop :=
  ∃ (m : ℕ) (a : ℕ → ℝ), (∃ i ≤ m, a i ≠ 0) ∧ ∑ i ∈ Finset.range (m + 1), a i • T ^ i = 0

/-- The same with a polynomial `p ≠ 0` in place of its coefficients. -/
lemma hasEquation_iff (T : End ℝ ℝ[X]) : HasEquation T ↔ ∃ p : ℝ[X], p ≠ 0 ∧ aeval T p = 0 := by
  constructor
  · rintro ⟨m, a, ⟨i, hi, ha⟩, h⟩
    refine ⟨∑ i ∈ Finset.range (m + 1), C (a i) * X ^ i, fun h0 => ha ?_, ?_⟩
    · have := congrArg (fun q : ℝ[X] => q.coeff i) h0
      simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Nat.lt_succ_iff, hi] using this
    · simpa [Algebra.smul_def] using h
  · rintro ⟨p, hp, h⟩
    refine ⟨p.natDegree, p.coeff, ⟨p.natDegree, le_rfl, by simpa using hp⟩, ?_⟩
    rw [← aeval_eq_sum_range, h]

/-- `f(x)` goes to `f(-x)`. -/
noncomputable def reflect : End ℝ ℝ[X] := (aeval (-X : ℝ[X])).toLinearMap

/-- `f(x)` goes to the constant `f(0)`. -/
noncomputable def atZero : End ℝ ℝ[X] := monomial 0 ∘ₗ leval 0

/-- `f(x)` goes to `x f(x)`. -/
noncomputable def timesX : End ℝ ℝ[X] := LinearMap.mulLeft ℝ X

/-- `f(x)` goes to `f(x + 1)`. -/
noncomputable def shift : End ℝ ℝ[X] := taylor 1

/-- `L` lowers the degree of each polynomial that is not constant by exactly one, and sends the
constants to `0`. -/
structure Lowers (L : End ℝ ℝ[X]) : Prop where
  const : ∀ f : ℝ[X], f.natDegree ≤ 0 → L f = 0
  deg : ∀ (m : ℕ) (f : ℝ[X]), f.natDegree ≤ m + 1 → (L f).natDegree ≤ m
  top : ∀ (m : ℕ) (f : ℝ[X]), f.natDegree ≤ m + 1 → f.coeff (m + 1) ≠ 0 → (L f).coeff m ≠ 0

/-- An operator that lowers degrees by one satisfies at a polynomial of degree `m` no equation of
degree at most `m`. -/
lemma Lowers.no_equation {L : End ℝ ℝ[X]} (hL : Lowers L) :
    ∀ (m : ℕ) (f h : ℝ[X]), f.natDegree ≤ m → f.coeff m ≠ 0 → h.natDegree ≤ m →
      aeval L h f = 0 → h = 0 := by
  have stay : ∀ (m : ℕ) (g : ℝ[X]), g.natDegree ≤ m → (L g).natDegree ≤ m := by
    rintro (_ | m) g hg
    · simp [hL.const g hg]
    · exact (hL.deg m g hg).trans (Nat.le_succ m)
  have stay' : ∀ (m : ℕ) (g h : ℝ[X]), g.natDegree ≤ m → (aeval L h g).natDegree ≤ m := by
    intro m g h hg
    induction h using Polynomial.induction_on generalizing g with
    | C a =>
      rw [aeval_C, Module.algebraMap_end_apply]
      exact (natDegree_smul_le _ _).trans hg
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact natDegree_add_le_of_degree_le (hp g hg) (hq g hg)
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
      exact ih _ (stay m g hg)
  have split : ∀ h f : ℝ[X], aeval L h f = aeval L h.divX (L f) + h.coeff 0 • f := by
    intro h f
    conv_lhs => rw [← divX_mul_X_add h]
    simp
  intro m
  induction m with
  | zero =>
    intro f h _ hc hh h0
    have e := eq_C_of_natDegree_le_zero hh
    rw [e, aeval_C, Module.algebraMap_end_apply] at h0
    have hf : f ≠ 0 := by rintro rfl; simp at hc
    rw [e, (smul_eq_zero.1 h0).resolve_right hf, C_0]
  | succ m ih =>
    intro f h hf hc hh h0
    rw [split] at h0
    have a0 : h.coeff 0 = 0 := by
      have := congrArg (fun q : ℝ[X] => q.coeff (m + 1)) h0
      have z : (aeval L h.divX (L f)).coeff (m + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (stay' m _ _ (hL.deg m f hf)))
      simpa [z, hc] using this
    rw [a0, zero_smul, add_zero] at h0
    have := ih (L f) h.divX (hL.deg m f hf) (hL.top m f hf hc)
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) h0
    rw [← divX_mul_X_add h, this, a0]; simp

/-- The derivative lowers degrees by one. -/
lemma lowers_derivative : Lowers derivative where
  const f hf := by rw [eq_C_of_natDegree_le_zero hf, derivative_C]
  deg m f hf := (natDegree_derivative_le f).trans (by omega)
  top m f _ hc := by
    rw [coeff_derivative]
    exact mul_ne_zero hc (by positivity)

/-- `f(x + 1) - f(x)` lowers degrees by one. -/
lemma lowers_difference : Lowers (shift - 1) := by
  have co : ∀ (m : ℕ) (f : ℝ[X]), f.natDegree ≤ m + 1 →
      ((shift - 1) f).coeff m = (m + 1) * f.coeff (m + 1) := by
    intro m f hf
    have hd : (hasseDeriv m f).natDegree < 2 :=
      lt_of_le_of_lt (natDegree_hasseDeriv_le f m) (by omega)
    rw [LinearMap.sub_apply, coeff_sub, shift, taylor_coeff, eval_eq_sum_range' hd]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm 1 m]
  refine ⟨fun f hf => ?_, fun m f hf => ?_, fun m f hf hc => ?_⟩
  · rw [eq_C_of_natDegree_le_zero hf]; simp [shift]
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [co N f (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [co m f hf]
    exact mul_ne_zero (by positivity) hc

/-- At a polynomial of degree `m` the shift satisfies no equation of degree at most `m`. -/
lemma shift_no_equation (m : ℕ) (f h : ℝ[X]) (hf : f.natDegree ≤ m) (hc : f.coeff m ≠ 0)
    (hh : h.natDegree ≤ m) (h0 : aeval shift h f = 0) : h = 0 := by
  have e : aeval (shift - 1) (taylor 1 h) = aeval shift h := by
    rw [taylor_apply, aeval_comp]; simp
  have := lowers_difference.no_equation m f (taylor 1 h) hf hc (by rwa [natDegree_taylor])
    (by rw [e, h0])
  exact taylor_injective 1 (by rw [this, map_zero])

/-- `Tⁱ` is the shift by `i`. -/
lemma shift_pow (i : ℕ) (f : ℝ[X]) : (shift ^ i) f = f.comp (X + C (i : ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shift, ← taylor_apply, taylor_taylor, taylor_apply]
    push_cast
    rw [add_comm (1 : ℝ)]

/-- **Which operators on the real polynomials satisfy an equation?** `f(x) ↦ f(-x)` does, with
`T² = 1`, and `f(x) ↦ f(0)` does, with `T² = T`. The derivative, multiplication by `x` and
`f(x) ↦ f(x + 1)` satisfy none.
The reasons are certified too. The powers of multiplication by `x` send `1` to `1, x, x², …`, which are
independent. For every `f` of degree `m` the polynomials `f(x), f(x + 1), …, f(x + m)` are independent.
And numbers `a₀, …, aₘ` with `a₀f(0) + … + aₘf(m) = 0` for every `f` are all `0`. -/
theorem which_have_one :
    ((∀ f, reflect f = f.comp (-X)) ∧ (∀ f, timesX f = X * f) ∧
      (∀ f, atZero f = C (f.eval 0)) ∧ ∀ f, shift f = f.comp (X + 1)) ∧
    (HasEquation reflect ∧ ¬ HasEquation derivative ∧ ¬ HasEquation timesX ∧ HasEquation atZero ∧
      ¬ HasEquation shift) ∧
    (reflect ^ 2 = 1 ∧ atZero ^ 2 = atZero) ∧
    ((∀ i : ℕ, (timesX ^ i) 1 = X ^ i) ∧ LinearIndependent ℝ fun i : ℕ => (X ^ i : ℝ[X])) ∧
    (∀ (m : ℕ) (f : ℝ[X]), f ≠ 0 → f.natDegree = m →
      LinearIndependent ℝ fun i : Fin (m + 1) => f.comp (X + C ((i : ℕ) : ℝ))) ∧
    ∀ (m : ℕ) (a : ℕ → ℝ), (∀ f : ℝ[X], ∑ i ∈ Finset.range (m + 1), a i * f.eval (i : ℝ) = 0) →
      ∀ i ≤ m, a i = 0 := by
  have r2 : reflect ^ 2 = 1 := by
    refine LinearMap.ext fun f => ?_
    change aeval (-X) (aeval (-X) f) = f
    rw [← comp_eq_aeval, ← comp_eq_aeval, comp_assoc]; simp
  have z2 : atZero ^ 2 = atZero := by
    refine LinearMap.ext fun f => ?_
    simp [pow_two, atZero]
  have xi : ∀ i : ℕ, (timesX ^ i) 1 = X ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']; rfl
  have li : LinearIndependent ℝ fun i : ℕ => (X ^ i : ℝ[X]) := by
    simpa [← X_pow_eq_monomial] using (Polynomial.basisMonomials ℝ).linearIndependent
  have top : ∀ p : ℝ[X], (X ^ p.natDegree : ℝ[X]).coeff p.natDegree ≠ 0 := by simp
  refine ⟨⟨fun f => (comp_eq_aeval).symm, fun f => rfl, fun f => rfl, fun f => by
    rw [shift, taylor_apply, C_1]⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨r2, z2⟩, ⟨xi, li⟩, ?_, ?_⟩
  · refine (hasEquation_iff _).2 ⟨X ^ 2 - 1, ?_, by simp [r2]⟩
    exact (monic_X_pow_sub_C (1 : ℝ) two_ne_zero).ne_zero
  · rw [hasEquation_iff]
    rintro ⟨p, hp, h⟩
    exact hp (lowers_derivative.no_equation p.natDegree (X ^ p.natDegree) p (by simp) (top p) le_rfl
      (by rw [h]; rfl))
  · rw [hasEquation_iff]
    rintro ⟨p, hp, h⟩
    have e : aeval timesX p 1 = p := by
      rw [aeval_eq_sum_range, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, xi]
      conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
      simp [smul_eq_C_mul]
    exact hp (by rw [← e, h]; rfl)
  · refine (hasEquation_iff _).2 ⟨X ^ 2 - X, ?_, by simp [z2]⟩
    intro h
    have := congrArg (eval 2) h
    norm_num at this
  · rw [hasEquation_iff]
    rintro ⟨p, hp, h⟩
    exact hp (shift_no_equation p.natDegree (X ^ p.natDegree) p (by simp) (top p) le_rfl
      (by rw [h]; rfl))
  · rintro m f hf rfl
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let h : ℝ[X] := ∑ i : Fin (f.natDegree + 1), C (g i) * X ^ (i : ℕ)
    have hd : h.natDegree ≤ f.natDegree :=
      natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)
    have h0 : aeval shift h f = 0 := by
      simpa [h, shift_pow, LinearMap.sum_apply, ← Algebra.smul_def] using hg
    have := shift_no_equation _ f h le_rfl (by simpa using hf) hd h0
    have := congrArg (fun q : ℝ[X] => q.coeff (i : ℕ)) this
    simpa [h, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  · intro m a h k hk
    have := h (∏ j ∈ (Finset.range (m + 1)).erase k, (X - C (j : ℝ)))
    have hk' : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem k hk'] at this
    · refine (mul_eq_zero.1 this).resolve_right ?_
      rw [eval_prod, ← ne_eq, Finset.prod_ne_zero_iff]
      intro j hj
      simpa [sub_eq_zero] using (Finset.ne_of_mem_erase hj).symm
    · intro i hi hik
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hik, hi⟩) (by simp), mul_zero]

end Arche.Drills.Items.OneMoreThanItself
