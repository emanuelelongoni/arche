import Arche.Lessons.First.L2Annihilate.Submodules
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TimesT

/-!
Certificates for the drills of `library/drills/dev.lin.annihilate.module.times-t.yaml`.

`X` is the variable `t`, and `C c` is the constant `c`. A module over `K[t]` "with constants acting as
usual" is an instance `Module K[X] V` with `C c • v = c • v`. `AEval' T` is the space of `T` as a module
over `K[t]`, on which `t` acts as `T`.
-/

open Polynomial Module Matrix

/-! ### The module of an operator -/

section Structures

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The module structure `i` over `K[t]` belongs to `T`: constants act as usual, and `t v = T v`. -/
def Gives (T : End K V) (_ : Module K[X] V) : Prop :=
  (∀ (c : K) (v : V), (C c : K[X]) • v = c • v) ∧ ∀ v : V, (X : K[X]) • v = T v

/-- If `i` belongs to `T`, then `p v = p(T) v` for every polynomial `p`. -/
theorem Gives.smul {T : End K V} {i : Module K[X] V} (h : Gives T i) (p : K[X]) (v : V) :
    p • v = aeval T p v := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => rw [h.1, aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq => rw [add_smul, hp, hq, map_add, LinearMap.add_apply]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_smul, h.2, ih, map_mul _ _ X, aeval_X, mul_apply_eq_comp]

/-- Every operator is allowed, and it leaves no choice: exactly one module structure belongs to it. -/
theorem existsUnique_gives (T : End K V) : ∃! i : Module K[X] V, Gives T i := by
  refine ⟨inferInstanceAs (Module K[X] (AEval' T)),
    ⟨fun c v => AEval.C_smul T c (AEval'.of T v), fun v => AEval'.X_smul_of T v⟩, fun i hi => ?_⟩
  refine Module.ext' _ _ fun p v => ?_
  exact hi.smul p v

/-- The module structures in which constants act as usual are the same thing as the operators. -/
noncomputable def structures :
    {_i : Module K[X] V // ∀ (c : K) (v : V), (C c : K[X]) • v = c • v} ≃ End K V where
  toFun i :=
    letI := i.1
    { toFun := fun v => (X : K[X]) • v
      map_add' := smul_add _
      map_smul' := fun c v => by
        rw [← i.2, ← mul_smul, X_mul_C, mul_smul, i.2, RingHom.id_apply] }
  invFun T := ⟨(existsUnique_gives T).choose, (existsUnique_gives T).choose_spec.1.1⟩
  left_inv i := Subtype.ext
    (((existsUnique_gives _).choose_spec.2 i.1 ⟨i.2, fun _ => rfl⟩).symm)
  right_inv T := LinearMap.ext (existsUnique_gives T).choose_spec.1.2

end Structures

/-! ### Multiplying by a polynomial -/

/-- **`t (x, y) = (y, -x)` on the real plane.** In every module over `ℝ[t]` on `ℝ²` with this rule and
with constants acting as usual, `(t² + 3t + 2) (1, 0) = (1, -3)`. On the way `t (1, 0) = (0, -1)` and
`t² (1, 0) = (-1, 0)`. There is exactly one such module. -/
theorem calculate_a_product :
    (∀ [Module ℝ[X] (ℝ × ℝ)], (∀ (c : ℝ) (v : ℝ × ℝ), (C c : ℝ[X]) • v = c • v) →
      (∀ x y : ℝ, (X : ℝ[X]) • (x, y) = (y, -x)) →
      (X ^ 2 + 3 * X + 2 : ℝ[X]) • ((1, 0) : ℝ × ℝ) = (1, -3) ∧
      (X : ℝ[X]) • ((1, 0) : ℝ × ℝ) = (0, -1) ∧ (X ^ 2 : ℝ[X]) • ((1, 0) : ℝ × ℝ) = (-1, 0)) ∧
    ∃! _i : Module ℝ[X] (ℝ × ℝ), (∀ (c : ℝ) (v : ℝ × ℝ), (C c : ℝ[X]) • v = c • v) ∧
      ∀ x y : ℝ, (X : ℝ[X]) • (x, y) = (y, -x) := by
  constructor
  · intro _ hC hX
    have h1 : (X : ℝ[X]) • ((1, 0) : ℝ × ℝ) = (0, -1) := hX 1 0
    have h2 : (X ^ 2 : ℝ[X]) • ((1, 0) : ℝ × ℝ) = (-1, 0) := by
      rw [pow_two, mul_smul, h1, hX, neg_zero]
    refine ⟨?_, h1, h2⟩
    rw [add_smul, add_smul, mul_smul, h1, h2, show (3 : ℝ[X]) = C 3 from rfl,
      show (2 : ℝ[X]) = C 2 from rfl, hC, hC]
    norm_num
  · let T : End ℝ (ℝ × ℝ) := (LinearMap.snd ℝ ℝ ℝ).prod (-LinearMap.fst ℝ ℝ ℝ)
    obtain ⟨i, hi, u⟩ := existsUnique_gives T
    exact ⟨i, ⟨hi.1, fun x y => hi.2 (x, y)⟩, fun j hj => u j ⟨hj.1, fun v => hj.2 v.1 v.2⟩⟩

/-- **How many module structures?** Let `K` be a field with two elements. The abelian group `K²` has
exactly 16 module structures over `K[t]` and exactly one over `ℤ`. Constants act as usual in each of the
16, every operator belongs to exactly one of them, and there are 16 matrices of size two. In every module
over `ℤ` the product `n x` is the sum of `n` terms `x`, and `(-n) x` is its negative. -/
theorem how_many_ways :
    (∀ {K : Type*} [Field K], Nat.card K = 2 →
      Nat.card (Module K[X] (Fin 2 → K)) = 16 ∧ Nat.card (Module ℤ (Fin 2 → K)) = 1 ∧
      (∀ [Module K[X] (Fin 2 → K)] (c : K) (v : Fin 2 → K), (C c : K[X]) • v = c • v) ∧
      (∀ T : End K (Fin 2 → K), ∃! i : Module K[X] (Fin 2 → K), Gives T i) ∧
      Nat.card (Matrix (Fin 2) (Fin 2) K) = 16) ∧
    ∀ {M : Type*} [AddCommGroup M] (i : Module ℤ M) (n : ℕ) (x : M),
      i.smul (n : ℤ) x = ∑ _i : Fin n, x ∧ i.smul (-n : ℤ) x = -∑ _i : Fin n, x := by
  constructor
  · intro K _ hK
    have two : ∀ c : K, c = 0 ∨ c = 1 := by
      intro c
      obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 hK
      have h : ∀ z : K, z = a ∨ z = b := fun z => by
        have : z ∈ ({a, b} : Set K) := hab ▸ Set.mem_univ z
        simpa using this
      have := zero_ne_one (α := K)
      rcases h c with h1 | h1 <;> rcases h 0 with h2 | h2 <;> rcases h 1 with h3 | h3 <;> grind
    have const : ∀ (i : Module K[X] (Fin 2 → K)) (c : K) (v : Fin 2 → K),
        (C c : K[X]) • v = c • v := by
      intro i c v
      rcases two c with rfl | rfl
      · rw [C_0, zero_smul, zero_smul]
      · rw [C_1, one_smul, one_smul]
    have mat : Nat.card (Matrix (Fin 2) (Fin 2) K) = 16 := by
      unfold Matrix
      simp [Nat.card_pi, hK]
    refine ⟨?_, ?_, fun {i} => const i, existsUnique_gives, mat⟩
    · rw [← mat, ← Nat.card_congr (Equiv.subtypeUnivEquiv const), Nat.card_congr structures,
        Nat.card_congr (LinearMap.toMatrix' (R := K)).toEquiv]
    · have : Unique (Module ℤ (Fin 2 → K)) := AddCommGroup.uniqueIntModule
      exact Nat.card_unique
  · intro M _ i n x
    obtain rfl : i = AddCommGroup.toIntModule M := AddCommGroup.uniqueIntModule.uniq i
    have h : (n : ℤ) • x = ∑ _i : Fin n, x := by simp
    exact ⟨h, (neg_zsmul x n).trans (congrArg _ h)⟩

/-! ### Submodules and isomorphisms -/

/-- **Submodules for `t (x, y, z) = (y, z, 0)`.** In every module over `ℝ[t]` on `ℝ³` with this rule and
with constants acting as usual, the sets of all `(x, 0, 0)`, of all `(x, y, 0)` and of `(0, 0, 0)` alone
are submodules, and the sets of all `(0, 0, z)` and of all `(x, 0, z)` are not: `t (0, 0, 1) = (0, 1, 0)`
lies in neither. There is exactly one such module. -/
theorem which_submodules :
    (∀ [Module ℝ[X] (ℝ × ℝ × ℝ)], (∀ (c : ℝ) (v : ℝ × ℝ × ℝ), (C c : ℝ[X]) • v = c • v) →
      (∀ x y z : ℝ, (X : ℝ[X]) • (x, y, z) = (y, z, 0)) →
      ((∃ N : Submodule ℝ[X] (ℝ × ℝ × ℝ), (N : Set (ℝ × ℝ × ℝ)) = {v | ∃ x, v = (x, 0, 0)}) ∧
        (∃ N : Submodule ℝ[X] (ℝ × ℝ × ℝ), (N : Set (ℝ × ℝ × ℝ)) = {v | ∃ x y, v = (x, y, 0)}) ∧
        (¬ ∃ N : Submodule ℝ[X] (ℝ × ℝ × ℝ), (N : Set (ℝ × ℝ × ℝ)) = {v | ∃ z, v = (0, 0, z)}) ∧
        (¬ ∃ N : Submodule ℝ[X] (ℝ × ℝ × ℝ), (N : Set (ℝ × ℝ × ℝ)) = {v | ∃ x z, v = (x, 0, z)}) ∧
        ∃ N : Submodule ℝ[X] (ℝ × ℝ × ℝ), (N : Set (ℝ × ℝ × ℝ)) = {(0, 0, 0)}) ∧
      (∀ x : ℝ, (X : ℝ[X]) • (x, (0 : ℝ), (0 : ℝ)) = (0, 0, 0)) ∧
      (∀ x y : ℝ, (X : ℝ[X]) • (x, y, (0 : ℝ)) = (y, 0, 0)) ∧
      (X : ℝ[X]) • ((0, 0, 1) : ℝ × ℝ × ℝ) = (0, 1, 0)) ∧
    ∃! _i : Module ℝ[X] (ℝ × ℝ × ℝ), (∀ (c : ℝ) (v : ℝ × ℝ × ℝ), (C c : ℝ[X]) • v = c • v) ∧
      ∀ x y z : ℝ, (X : ℝ[X]) • (x, y, z) = (y, z, 0) := by
  constructor
  · intro _ hC hX
    -- a subspace that `t` does not leave is a submodule
    have make : ∀ U : Submodule ℝ (ℝ × ℝ × ℝ), (∀ v ∈ U, (X : ℝ[X]) • v ∈ U) →
        ∃ N : Submodule ℝ[X] (ℝ × ℝ × ℝ), (N : Set (ℝ × ℝ × ℝ)) = U := by
      intro U hU
      refine ⟨{ U.toAddSubmonoid with smul_mem' := fun p => ?_ }, rfl⟩
      induction p using Polynomial.induction_on with
      | C a => intro v hv; rw [hC]; exact U.smul_mem a hv
      | add p q hp hq => intro v hv; rw [add_smul]; exact U.add_mem (hp hv) (hq hv)
      | monomial n a ih =>
        intro v hv
        rw [pow_succ, ← mul_assoc, mul_smul]
        exact ih (hU v hv)
    have h1 : (X : ℝ[X]) • ((0, 0, 1) : ℝ × ℝ × ℝ) = (0, 1, 0) := hX 0 0 1
    refine ⟨⟨?_, ?_, ?_, ?_, ⟨⊥, by simp [← Prod.zero_eq_mk]⟩⟩, fun x => hX x 0 0,
      fun x y => hX x y 0, h1⟩
    · obtain ⟨N, hN⟩ := make
        { carrier := {v | ∃ x, v = (x, 0, 0)}
          add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by simp⟩
          zero_mem' := ⟨0, rfl⟩
          smul_mem' := by rintro c _ ⟨x, rfl⟩; exact ⟨c * x, by simp⟩ }
        (by rintro _ ⟨x, rfl⟩; exact ⟨0, hX x 0 0⟩)
      exact ⟨N, hN⟩
    · obtain ⟨N, hN⟩ := make
        { carrier := {v | ∃ x y, v = (x, y, 0)}
          add_mem' := by rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩; exact ⟨x + x', y + y', by simp⟩
          zero_mem' := ⟨0, 0, rfl⟩
          smul_mem' := by rintro c _ ⟨x, y, rfl⟩; exact ⟨c * x, c * y, by simp⟩ }
        (by rintro _ ⟨x, y, rfl⟩; exact ⟨y, 0, hX x y 0⟩)
      exact ⟨N, hN⟩
    · rintro ⟨N, hN⟩
      have m : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ (N : Set (ℝ × ℝ × ℝ)) := hN ▸ ⟨1, rfl⟩
      have := N.smul_mem X m
      rw [h1, ← SetLike.mem_coe, hN] at this
      obtain ⟨z, hz⟩ := this
      simp at hz
    · rintro ⟨N, hN⟩
      have m : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ (N : Set (ℝ × ℝ × ℝ)) := hN ▸ ⟨0, 1, rfl⟩
      have := N.smul_mem X m
      rw [h1, ← SetLike.mem_coe, hN] at this
      obtain ⟨x, z, hz⟩ := this
      simp at hz
  · let T : End ℝ (ℝ × ℝ × ℝ) :=
      { toFun := fun v => (v.2.1, v.2.2, 0)
        map_add' := fun v w => by simp
        map_smul' := fun c v => by simp }
    obtain ⟨i, hi, u⟩ := existsUnique_gives T
    exact ⟨i, ⟨hi.1, fun x y z => hi.2 (x, y, z)⟩,
      fun j hj => u j ⟨hj.1, fun v => hj.2 v.1 v.2.1 v.2.2⟩⟩

/-- The modules of `A` and `B` are isomorphic exactly if `B = P A P⁻¹` for an invertible `P`. -/
theorem isomorphic_iff {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    Nonempty (AEval' A.mulVecLin ≃ₗ[K[X]] AEval' B.mulVecLin) ↔
      ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, B = P * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) K) := by
  rw [(Lessons.First.L2Annihilate.Submodules.submodules A.mulVecLin (W := Fin n → K)).2.2.1 n A B]
  constructor
  · rintro ⟨P, h⟩; exact ⟨P⁻¹, by rw [inv_inv]; exact h⟩
  · rintro ⟨P, h⟩; exact ⟨P⁻¹, by rw [inv_inv]; exact h⟩

/-- Similar matrices have the same determinant, and only the identity is similar to the identity. -/
theorem of_similar {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (h : ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, B = P * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) K)) :
    A.det = B.det ∧ (B = 1 → A = 1) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨(Matrix.det_units_conj P A).symm, fun h => ?_⟩
  have := congrArg (fun M => (↑P⁻¹ : Matrix (Fin n) (Fin n) K) * M * P) h
  simpa [mul_assoc] using this

/-- **Isomorphic modules from matrices of size two.** On `AEval' A.mulVecLin` the variable acts as `A`.
The modules are isomorphic for the second, the third and the fourth pair, and not for the first and the
fifth. Over every field and in every size they are isomorphic exactly if `B = P A P⁻¹`. Only the identity
is similar to the identity, the exchange `S` of the coordinates serves for the second and the third pair,
both matrices of the fourth pair are similar to the diagonal matrix with `1, 2`, and the determinants in
the fifth pair are `1` and `2`, while similar matrices have the same determinant. -/
theorem same_module :
    let Iso := fun A B : Matrix (Fin 2) (Fin 2) ℝ =>
      Nonempty (AEval' A.mulVecLin ≃ₗ[ℝ[X]] AEval' B.mulVecLin)
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (¬ Iso !![1, 1; 0, 1] !![1, 0; 0, 1] ∧ Iso !![1, 0; 0, 2] !![2, 0; 0, 1] ∧
      Iso !![0, -1; 1, 0] !![0, 1; -1, 0] ∧ Iso !![1, 0; 0, 2] !![1, 5; 0, 2] ∧
      ¬ Iso !![1, 1; 0, 1] !![1, 1; 0, 2]) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      (X : ℝ[X]) • AEval'.of A.mulVecLin v = AEval'.of A.mulVecLin (A *ᵥ v)) ∧
    (∀ {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K),
      (Nonempty (AEval' A.mulVecLin ≃ₗ[K[X]] AEval' B.mulVecLin) ↔
        ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, B = P * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) K)) ∧
      ((∃ P : (Matrix (Fin n) (Fin n) K)ˣ, B = P * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) K)) →
        A.det = B.det ∧ (B = 1 → A = 1))) ∧
    (S * S = 1 ∧ !![2, 0; 0, 1] = S * !![1, 0; 0, 2] * S ∧
      !![0, 1; -1, 0] = S * !![0, -1; 1, 0] * S) ∧
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
    (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 2 := by
  intro Iso S
  have hS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have s2 : !![2, 0; 0, 1] = S * !![1, 0; 0, 2] * S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have s3 : !![0, 1; -1, 0] = S * !![0, -1; 1, 0] * S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have d1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by simp [Matrix.det_fin_two]
  have d2 : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 2 := by simp [Matrix.det_fin_two]
  refine ⟨⟨fun h => ?_, (isomorphic_iff _ _).2 ⟨⟨S, S, hS, hS⟩, s2⟩,
    (isomorphic_iff _ _).2 ⟨⟨S, S, hS, hS⟩, s3⟩,
    (isomorphic_iff _ _).2 ⟨⟨!![1, 5; 0, 1], !![1, -5; 0, 1], ?_, ?_⟩, ?_⟩, fun h => ?_⟩,
    fun A v => AEval'.X_smul_of _ v, fun A B => ⟨isomorphic_iff A B, of_similar A B⟩, ⟨hS, s2, s3⟩, d1, d2⟩
  · have := (of_similar _ _ ((isomorphic_iff _ _).1 h)).2 Matrix.one_fin_two.symm
    simpa using congrFun (congrFun this 0) 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · have := (of_similar _ _ ((isomorphic_iff _ _).1 h)).1
    rw [d1, d2] at this
    norm_num at this

/-! ### Polynomials modulo one polynomial -/

section Quotient

variable {K : Type*} [Field K]

/-- Each class modulo `f ≠ 0` contains exactly one polynomial of degree less than the degree of `f`. -/
theorem existsUnique_remainder {f : K[X]} (hf : f ≠ 0) (c : K[X] ⧸ Ideal.span {f}) :
    ∃! r : K[X], r.degree < f.degree ∧ Ideal.Quotient.mk (Ideal.span {f}) r = c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨p % f, ⟨degree_mod_lt p hf, ?_⟩, ?_⟩
  · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-(p / f), by linear_combination EuclideanDomain.div_add_mod p f⟩
  · rintro r ⟨hr, h⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    have d : f ∣ r - p % f := by
      obtain ⟨q, hq⟩ := h
      exact ⟨q + p / f, by linear_combination hq - EuclideanDomain.div_add_mod p f⟩
    exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt d
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hr (degree_mod_lt p hf))))

/-- Modulo `f ≠ 0` the classes of `1, t, …, t^(d-1)` are a basis, where `d` is the degree of `f`. -/
theorem exists_basis {f : K[X]} (hf : f ≠ 0) {d : ℕ} (hd : f.natDegree = d) :
    ∃ b : Basis (Fin d) K (K[X] ⧸ Ideal.span {f}),
      ∀ i, b i = Ideal.Quotient.mk (Ideal.span {f}) (X ^ (i : ℕ)) := by
  subst hd
  refine ⟨(AdjoinRoot.powerBasis hf).basis, fun i => ?_⟩
  exact (AdjoinRoot.powerBasis hf).basis_eq_pow i

/-- Constants pass through the classes. -/
theorem mk_C_mul (f : K[X]) (a : K) (p : K[X]) :
    Ideal.Quotient.mk (Ideal.span {f}) (C a * p) = a • Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← smul_eq_C_mul]
  rfl

end Quotient

/-- **`t³` modulo `t² - 3t + 1`.** The class of `t³` contains `a t + b` exactly for `a = 8` and
`b = -3`. In the quotient `t² = 3t - 1` and `t³ = 3t² - t`. Over every field, each class modulo a
polynomial `f ≠ 0` contains exactly one polynomial of degree less than the degree of `f`. -/
theorem bring_it_down :
    let π := Ideal.Quotient.mk (Ideal.span {(X ^ 2 - 3 * X + 1 : ℝ[X])})
    (∀ a b : ℝ, π (C a * X + C b) = π (X ^ 3) ↔ a = 8 ∧ b = -3) ∧
    π (X ^ 2) = π (3 * X - 1) ∧ π (X ^ 3) = π (3 * X ^ 2 - X) ∧
    ∀ {K : Type*} [Field K] {f : K[X]}, f ≠ 0 → ∀ c : K[X] ⧸ Ideal.span {f},
      ∃! r : K[X], r.degree < f.degree ∧ Ideal.Quotient.mk (Ideal.span {f}) r = c := by
  intro π
  have deg : (X ^ 2 - 3 * X + 1 : ℝ[X]).degree = 2 := by
    rw [show (3 : ℝ[X]) = C 3 from rfl]; compute_degree!
  have h0 : (X ^ 2 - 3 * X + 1 : ℝ[X]) ≠ 0 := fun h => by simp [h] at deg
  have eq : ∀ p q : ℝ[X], (X ^ 2 - 3 * X + 1 : ℝ[X]) ∣ p - q → π p = π q := fun p q h =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)
  have key : π (C 8 * X + C (-3)) = π (X ^ 3) := eq _ _ ⟨-X - 3, by
    rw [C_neg, show (C 3 : ℝ[X]) = 3 from rfl, show (C 8 : ℝ[X]) = 8 from rfl]; ring⟩
  have small : ∀ a b : ℝ, (C a * X + C b).degree < (X ^ 2 - 3 * X + 1 : ℝ[X]).degree := fun a b => by
    rw [deg]; exact lt_of_le_of_lt degree_linear_le (by norm_num)
  refine ⟨fun a b => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact key⟩, eq _ _ ⟨1, by ring⟩,
    eq _ _ ⟨X, by ring⟩, fun hf c => existsUnique_remainder hf c⟩
  have := (existsUnique_remainder h0 (π (X ^ 3))).unique ⟨small a b, h⟩ ⟨small 8 (-3), key⟩
  have e0 := congrArg (eval 0) this
  have e1 := congrArg (eval 1) this
  simp only [eval_add, eval_mul, eval_C, eval_X] at e0 e1
  constructor <;> linarith

/-- **The size of two quotients.** `ℝ[t]/(t³ - t)` has the dimension 3, with the basis `1, t, t²`. For
every field `K` with three elements, `K[t]/(t² + 1)` has 9 elements, with the basis `1, t`. Each class
modulo `t³ - t` contains exactly one `a + bt + ct²`, and each class modulo `t² + 1` exactly one
`a + bt`. -/
theorem how_large :
    (finrank ℝ (ℝ[X] ⧸ Ideal.span {(X ^ 3 - X : ℝ[X])}) = 3 ∧
      (∃ b : Basis (Fin 3) ℝ (ℝ[X] ⧸ Ideal.span {(X ^ 3 - X : ℝ[X])}),
        ∀ i, b i = Ideal.Quotient.mk _ (X ^ (i : ℕ))) ∧
      ∀ q : ℝ[X] ⧸ Ideal.span {(X ^ 3 - X : ℝ[X])}, ∃! v : Fin 3 → ℝ,
        Ideal.Quotient.mk _ (C (v 0) + C (v 1) * X + C (v 2) * X ^ 2) = q) ∧
    ∀ {K : Type*} [Field K], Nat.card K = 3 →
      Nat.card (K[X] ⧸ Ideal.span {(X ^ 2 + 1 : K[X])}) = 9 ∧
      (∃ b : Basis (Fin 2) K (K[X] ⧸ Ideal.span {(X ^ 2 + 1 : K[X])}),
        ∀ i, b i = Ideal.Quotient.mk _ (X ^ (i : ℕ))) ∧
      ∀ q : K[X] ⧸ Ideal.span {(X ^ 2 + 1 : K[X])}, ∃! v : Fin 2 → K,
        Ideal.Quotient.mk _ (C (v 0) + C (v 1) * X) = q := by
  constructor
  · have deg : (X ^ 3 - X : ℝ[X]).natDegree = 3 := by compute_degree!
    have h0 : (X ^ 3 - X : ℝ[X]) ≠ 0 := fun h => by simp [h] at deg
    obtain ⟨b, hb⟩ := exists_basis h0 deg
    refine ⟨by rw [finrank_eq_card_basis b, Fintype.card_fin], ⟨b, hb⟩, fun q => ?_⟩
    have e : ∀ v : Fin 3 → ℝ, Ideal.Quotient.mk (Ideal.span {(X ^ 3 - X : ℝ[X])})
        (C (v 0) + C (v 1) * X + C (v 2) * X ^ 2) = b.equivFun.symm v := fun v => by
      rw [Basis.equivFun_symm_apply, Fin.sum_univ_three, hb, hb, hb, ← mk_C_mul, ← mk_C_mul, ← mk_C_mul]
      simp
    simp only [e]
    exact b.equivFun.symm.bijective.existsUnique q
  · intro K _ hK
    have deg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by compute_degree!
    have h0 : (X ^ 2 + 1 : K[X]) ≠ 0 := fun h => by simp [h] at deg
    obtain ⟨b, hb⟩ := exists_basis h0 deg
    refine ⟨?_, ⟨b, hb⟩, fun q => ?_⟩
    · rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, hK, Nat.card_fin]
      norm_num
    have e : ∀ v : Fin 2 → K, Ideal.Quotient.mk (Ideal.span {(X ^ 2 + 1 : K[X])})
        (C (v 0) + C (v 1) * X) = b.equivFun.symm v := fun v => by
      rw [Basis.equivFun_symm_apply, Fin.sum_univ_two, hb, hb, ← mk_C_mul, ← mk_C_mul]
      simp
    simp only [e]
    exact b.equivFun.symm.bijective.existsUnique q

/-! ### Finite dimension -/

/-- **Which modules over `ℝ[t]` have finite dimension?** `ℝ[t]` has not: `1, t, t², …` are independent.
`ℝ[t]/(t⁵)` has the basis `1, t, …, t⁴`. The real polynomials with `t f = f'` have infinite dimension,
and so they have with every other operator. The pairs from `ℝ[t]/(t - 1)` and `ℝ[t]/(t²)` have the
dimension 3. If a module consists of the multiples of one `v` with `(t² + 1) v = 0`, then each multiple
of `v` is `a v + b (t v)`, and the dimension is finite. `ℝ[t]` itself has one generator. -/
theorem which_are_finite :
    (¬ Module.Finite ℝ ℝ[X] ∧
      Module.Finite ℝ (ℝ[X] ⧸ Ideal.span {(X ^ 5 : ℝ[X])}) ∧
      ¬ Module.Finite ℝ (AEval' (derivative : ℝ[X] →ₗ[ℝ] ℝ[X])) ∧
      Module.Finite ℝ
        ((ℝ[X] ⧸ Ideal.span {(X - 1 : ℝ[X])}) × (ℝ[X] ⧸ Ideal.span {(X ^ 2 : ℝ[X])})) ∧
      ∀ {M : Type*} [AddCommGroup M] [Module ℝ M] [Module ℝ[X] M] [IsScalarTower ℝ ℝ[X] M] (v : M),
        (∀ m : M, ∃ f : ℝ[X], m = f • v) → (X ^ 2 + 1 : ℝ[X]) • v = 0 →
        Module.Finite ℝ M ∧ ∀ f : ℝ[X], ∃ a b : ℝ, f • v = a • v + b • (X : ℝ[X]) • v) ∧
    LinearIndependent ℝ (fun n : ℕ => (X ^ n : ℝ[X])) ∧
    (∃ b : Basis (Fin 5) ℝ (ℝ[X] ⧸ Ideal.span {(X ^ 5 : ℝ[X])}),
      ∀ i, b i = Ideal.Quotient.mk _ (X ^ (i : ℕ))) ∧
    (∀ f : ℝ[X], (X : ℝ[X]) • AEval'.of (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) f =
      AEval'.of (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) (derivative f)) ∧
    (∀ T : End ℝ ℝ[X], ¬ Module.Finite ℝ (AEval' T)) ∧
    (finrank ℝ (ℝ[X] ⧸ Ideal.span {(X - 1 : ℝ[X])}) = 1 ∧
      finrank ℝ (ℝ[X] ⧸ Ideal.span {(X ^ 2 : ℝ[X])}) = 2 ∧
      finrank ℝ
        ((ℝ[X] ⧸ Ideal.span {(X - 1 : ℝ[X])}) × (ℝ[X] ⧸ Ideal.span {(X ^ 2 : ℝ[X])})) = 3) ∧
    ∀ f : ℝ[X], ∃ g : ℝ[X], f = g • (1 : ℝ[X]) := by
  have inf : ¬ Module.Finite ℝ ℝ[X] := Polynomial.not_finite
  have infT : ∀ T : End ℝ ℝ[X], ¬ Module.Finite ℝ (AEval' T) := fun T h =>
    inf (Module.Finite.equiv (AEval'.of T).symm)
  obtain ⟨b5, h5⟩ := exists_basis (f := (X ^ 5 : ℝ[X])) (pow_ne_zero _ X_ne_zero) (natDegree_X_pow 5)
  obtain ⟨b2, -⟩ := exists_basis (f := (X ^ 2 : ℝ[X])) (pow_ne_zero _ X_ne_zero) (natDegree_X_pow 2)
  obtain ⟨b1, -⟩ := exists_basis (f := (X - 1 : ℝ[X])) (X_sub_C_ne_zero 1) (natDegree_X_sub_C 1)
  have := Module.Finite.of_basis b1
  have := Module.Finite.of_basis b2
  have d1 := (finrank_eq_card_basis b1).trans (Fintype.card_fin 1)
  have d2 := (finrank_eq_card_basis b2).trans (Fintype.card_fin 2)
  refine ⟨⟨inf, Module.Finite.of_basis b5, infT _, inferInstance, ?_⟩, ?_, ⟨b5, h5⟩,
    fun f => AEval'.X_smul_of _ f, infT, ⟨d1, d2, by rw [finrank_prod, d1, d2]⟩,
    fun f => ⟨f, by simp⟩⟩
  · intro M _ _ _ _ v gen hv
    have form : ∀ f : ℝ[X], ∃ a b : ℝ, f • v = a • v + b • (X : ℝ[X]) • v := by
      intro f
      have deg : (X ^ 2 + 1 : ℝ[X]).degree = 2 := by compute_degree!
      have h0 : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := fun h => by simp [h] at deg
      have hr : (f % (X ^ 2 + 1)).degree ≤ 1 := by
        have := degree_mod_lt f h0
        rw [deg] at this
        exact Order.le_of_lt_succ this
      refine ⟨(f % (X ^ 2 + 1)).coeff 0, (f % (X ^ 2 + 1)).coeff 1, ?_⟩
      conv_lhs => rw [← EuclideanDomain.mod_add_div f (X ^ 2 + 1), add_smul, mul_comm, mul_smul, hv,
        smul_zero, add_zero, eq_X_add_C_of_degree_le_one hr]
      rw [add_smul, mul_smul, add_comm, ← algebraMap_eq, algebraMap_smul, algebraMap_smul]
    refine ⟨⟨Submodule.fg_def.2 ⟨{v, (X : ℝ[X]) • v}, Set.toFinite _,
      eq_top_iff.2 fun m _ => ?_⟩⟩, form⟩
    obtain ⟨f, rfl⟩ := gen m
    obtain ⟨a, b, h⟩ := form f
    rw [h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [linearIndependent_iff']
    intro s g h i hi
    simpa [coeff_X_pow, hi] using congrArg (fun p : ℝ[X] => p.coeff i) h

end Arche.Drills.Items.TimesT
