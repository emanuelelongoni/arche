import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! The module over `K[t]` that an operator defines: submodules, isomorphisms, similar matrices and
finite dimension. The module `V_T` is Mathlib's `Module.AEval' T`, a copy of `V` on which `f` acts as
`f(T)`; the map `of T : V → V_T` is the identity. -/

namespace Arche.Lessons.First.L2Annihilate.Submodules
open Polynomial Module Module.AEval'

/-- A polynomial of degree less than `d`, evaluated at an element of an algebra. -/
lemma low {K R : Type*} [Field K] [Ring R] [Algebra K R] (x : R) {p : K[X]} {d : ℕ}
    (h : p.degree < d) : aeval x p = ∑ i : Fin d, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_def, eval₂_eq_sum, ← sum_fin _ (by simp) h]
  simp [Algebra.smul_def]

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The action of `f` on `V_T` is `f(T)`. -/
lemma smul_of (T : V →ₗ[K] V) (f : K[X]) (v : V) : f • of T v = of T (aeval T f v) := rfl

/-- Step 1, second half: closed under `T`, then under every `Tⁱ`, then under every `f(T)`. -/
lemma closed (T : V →ₗ[K] V) (U : Submodule K V) (h : ∀ u ∈ U, T u ∈ U) (f : K[X]) {u : V}
    (hu : u ∈ U) : aeval T f u ∈ U := by
  have powers : ∀ i : ℕ, (T ^ i) u ∈ U := by
    intro i
    induction i with
    | zero => simpa using hu
    | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact h _ ih
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact U.sum_mem fun i _ => U.smul_mem _ (powers i)

/-- Step 1. A subset of `V` is a submodule of `V_T` exactly when it is an invariant subspace. -/
lemma submodule_iff (T : V →ₗ[K] V) (U : Set V) :
    (∃ N : Submodule K[X] (AEval' T), ∀ v, of T v ∈ N ↔ v ∈ U) ↔
      ∃ U' : Submodule K V, (U' : Set V) = U ∧ ∀ u ∈ U', T u ∈ U' := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨{ carrier := U, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, rfl, ?_⟩
    · intro a b ha hb
      rw [← hN] at ha hb ⊢
      exact N.add_mem ha hb
    · exact (hN 0).mp N.zero_mem
    · intro c a ha
      rw [← hN] at ha ⊢
      have := N.smul_mem (C c) ha
      rwa [smul_of, aeval_C, Module.algebraMap_end_apply] at this
    · intro a (ha : a ∈ U)
      change T a ∈ U
      rw [← hN] at ha ⊢
      have := N.smul_mem X ha
      rwa [smul_of, aeval_X] at this
  · rintro ⟨U', rfl, h⟩
    exact ⟨{ carrier := {v | (of T).symm v ∈ U'}
             add_mem' := fun ha hb => U'.add_mem ha hb
             zero_mem' := U'.zero_mem
             smul_mem' := fun f _ ha => closed T U' h f ha }, fun _ => Iff.rfl⟩

/-- Step 1, last sentence: the multiples of `v`. -/
lemma multiples (T : V →ₗ[K] V) (v w : V) :
    of T w ∈ Submodule.span K[X] {of T v} ↔ ∃ f : K[X], w = aeval T f v := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun f => ⟨fun h => ((of T).injective h).symm, fun h => congrArg (of T) h.symm⟩

/-- Step 2, after `mod.operator.maps`: the maps linear over `K[t]` are the linear maps over `K` with
`PT = SP`. -/
lemma maps (T : V →ₗ[K] V) (S : W →ₗ[K] W) (P : V → W) :
    (∃ F : AEval' T →ₗ[K[X]] AEval' S, ∀ v, F (of T v) = of S (P v)) ↔
      ∃ P' : V →ₗ[K] W, ⇑P' = P ∧ P' ∘ₗ T = S ∘ₗ P' := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨{ toFun := P, map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, rfl, ?_⟩
    · apply (of S).injective
      rw [← hF, map_add, map_add, hF, hF, map_add]
    · apply (of S).injective
      have := F.map_smul (C c) (of T a)
      rw [smul_of, hF, hF, smul_of] at this
      simpa using this
    · ext a
      apply (of S).injective
      have := F.map_smul X (of T a)
      rw [smul_of, hF, hF, smul_of] at this
      simpa using this
  · rintro ⟨P, rfl, h⟩
    have powers : ∀ (i : ℕ) (v : V), P ((T ^ i) v) = (S ^ i) (P v) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro v
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        exact LinearMap.congr_fun h _
    refine ⟨{ toFun := fun v => of S (P ((of T).symm v)), map_add' := by simp,
              map_smul' := fun f v => congrArg (of S) ?_ }, fun v => rfl⟩
    change P (aeval T f ((of T).symm v)) = aeval S f (P ((of T).symm v))
    simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      powers]

/-- Step 2. Isomorphisms of the modules. -/
lemma isomorphic_iff (T : V →ₗ[K] V) (S : W →ₗ[K] W) :
    Nonempty (AEval' T ≃ₗ[K[X]] AEval' S) ↔
      ∃ P : V →ₗ[K] W, Function.Bijective P ∧ P ∘ₗ T = S ∘ₗ P := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨P, hP, h⟩ := (maps T S fun v => (of S).symm (F (of T v))).mp ⟨F, fun _ => rfl⟩
    refine ⟨P, ?_, h⟩
    rw [hP]
    exact (of S).symm.bijective.comp (F.bijective.comp (of T).bijective)
  · rintro ⟨P, hP, h⟩
    obtain ⟨F, hF⟩ := (maps T S P).mpr ⟨P, rfl, h⟩
    have : Function.Bijective F := by
      have e : ⇑F = of S ∘ P ∘ (of T).symm := funext fun v => hF ((of T).symm v)
      rw [e]
      exact (of S).bijective.comp (hP.comp (of T).symm.bijective)
    exact ⟨LinearEquiv.ofBijective F this⟩

/-- Step 3. The modules of two matrices. The definition of similar is `B = P⁻¹AP`. -/
lemma similar_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    Nonempty (AEval' A.mulVecLin ≃ₗ[K[X]] AEval' B.mulVecLin) ↔
      ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, B = (↑P⁻¹ : Matrix (Fin n) (Fin n) K) * A * P := by
  rw [isomorphic_iff]
  constructor
  · rintro ⟨P, hP, h⟩
    -- the matrix of `P` is invertible, with the matrix of the inverse map
    let e := LinearEquiv.ofBijective P hP
    let M := LinearMap.toMatrix' P
    let N := LinearMap.toMatrix' (e.symm : (Fin n → K) →ₗ[K] Fin n → K)
    have hMN : M * N = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      exact congrArg _ (LinearMap.ext fun v => e.apply_symm_apply v)
    have hNM : N * M = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      exact congrArg _ (LinearMap.ext fun v => e.symm_apply_apply v)
    have hM : M * A = B * M := by
      have := congrArg LinearMap.toMatrix' h
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin,
        Matrix.toMatrix'_mulVecLin] at this
    refine ⟨⟨N, M, hNM, hMN⟩, ?_⟩
    change B = M * A * N
    rw [hM, mul_assoc, hMN, mul_one]
  · rintro ⟨P, h⟩
    -- here `P⁻¹` intertwines, because `P⁻¹A = BP⁻¹`
    have hB : (↑P⁻¹ : Matrix (Fin n) (Fin n) K) * A = B * (↑P⁻¹ : Matrix (Fin n) (Fin n) K) := by
      rw [h, mul_assoc, P.mul_inv, mul_one]
    refine ⟨(↑P⁻¹ : Matrix (Fin n) (Fin n) K).mulVecLin, ?_, ?_⟩
    · refine Function.bijective_iff_has_inverse.mpr ⟨(P : Matrix _ _ K).mulVecLin, ?_, ?_⟩ <;>
        intro v <;> simp [Matrix.mulVec_mulVec]
    · rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hB]

/-- Step 4, first half: in finite dimension some `f ≠ 0` has `f(T) = 0`. -/
lemma equation [FiniteDimensional K V] (T : V →ₗ[K] V) : ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0 := by
  by_contra! h
  have inj : Function.Injective (aeval (R := K) T).toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun f hf => by_contra fun h0 => h f h0 hf
  exact Polynomial.not_finite (R := K) (Module.Finite.of_injective _ inj)

/-- Step 4, second half: if `v₁, …, v_m` generate `V_T` and `f(T) = 0`, then the `md` vectors
`Tⁱ v_j` with `i < d = deg f` span `V`. -/
lemma spanning (T : V →ₗ[K] V) {m : ℕ} (v : Fin m → V)
    (hv : Submodule.span K[X] (Set.range fun j => of T (v j)) = ⊤)
    {f : K[X]} (hf : f ≠ 0) (h : aeval T f = 0) :
    Submodule.span K (Set.range fun p : Fin m × Fin f.natDegree => (T ^ (p.2 : ℕ)) (v p.1)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp
    (hv ▸ Submodule.mem_top : of T w ∈ _)
  have hw : w = ∑ j, aeval T (g j) (v j) := by
    apply (of T).injective
    rw [← hg, map_sum]
    rfl
  rw [hw]
  refine Submodule.sum_mem _ fun j _ => ?_
  -- replace `g j` by its remainder
  have remainder : aeval T (g j) = aeval T (g j % f) := by
    conv_lhs => rw [← EuclideanDomain.div_add_mod (g j) f, map_add, map_mul, h, zero_mul, zero_add]
  have small : (g j % f).degree < f.natDegree := by
    rw [← degree_eq_natDegree hf]; exact degree_mod_lt _ hf
  rw [remainder, low T small, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)

/-- Step 4. -/
lemma finite_iff (T : V →ₗ[K] V) : FiniteDimensional K V ↔
    Module.Finite K[X] (AEval' T) ∧ ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0 := by
  constructor
  · intro _
    refine ⟨⟨?_⟩, equation T⟩
    -- a basis generates
    let b := finBasis K V
    rw [Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨_, fun i => of T (b i), eq_top_iff.mpr fun w _ => ?_⟩
    have hw : w = ∑ i, (C (b.repr ((of T).symm w) i) : K[X]) • of T (b i) := by
      apply (of T).symm.injective
      conv_lhs => rw [← b.sum_repr ((of T).symm w)]
      simp
    rw [hw]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨⟨hfin⟩, f, hf, h⟩
    obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfin
    exact ⟨spanning T (fun j => (of T).symm (v j)) hv hf h ▸
      Submodule.fg_span (Set.finite_range _)⟩

/-- `lin.annihilate.submodules.proof`: parts (a), (b), (c) and (d) of `lin.annihilate.submodules`. -/
theorem submodules (T : V →ₗ[K] V) :
    ((∀ U : Set V, (∃ N : Submodule K[X] (AEval' T), ∀ v, of T v ∈ N ↔ v ∈ U) ↔
        ∃ U' : Submodule K V, (U' : Set V) = U ∧ ∀ u ∈ U', T u ∈ U') ∧
      ∀ v w : V, of T w ∈ Submodule.span K[X] {of T v} ↔ w ∈ {w | ∃ f : K[X], w = aeval T f v}) ∧
    (∀ S : W →ₗ[K] W, Nonempty (AEval' T ≃ₗ[K[X]] AEval' S) ↔
      ∃ P : V →ₗ[K] W, Function.Bijective P ∧ P ∘ₗ T = S ∘ₗ P) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      Nonempty (AEval' A.mulVecLin ≃ₗ[K[X]] AEval' B.mulVecLin) ↔
        ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, B = (↑P⁻¹ : Matrix (Fin n) (Fin n) K) * A * P) ∧
    (FiniteDimensional K V ↔
      Module.Finite K[X] (AEval' T) ∧ ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0) :=
  ⟨⟨submodule_iff T, multiples T⟩, isomorphic_iff T, fun _ => similar_iff, finite_iff T⟩

end Arche.Lessons.First.L2Annihilate.Submodules
