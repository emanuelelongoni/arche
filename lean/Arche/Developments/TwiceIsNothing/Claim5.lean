import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

namespace Arche.Developments.TwiceIsNothing.Claim5

open Module.End Polynomial

/-!
Certificate for the claim `m5` of `dev.lin.invariant.diagonal.twice-is-nothing`: the proof from
memory "A sum of eigenvectors". The proof is the one of the page: `Lagrange.basis Finset.univ c i`
is the polynomial `L_i`, with the value `1` at `c i` and `0` at the other numbers.
-/

/-- The polynomial `(t - c_i) L_i` is a constant multiple of `(t - c_1) ... (t - c_k)`. -/
theorem mul_basis {K : Type*} [Field K] {k : ℕ} (c : Fin k → K) (i : Fin k) :
    ∃ a : K, (X - C (c i)) * Lagrange.basis Finset.univ c i = C a * ∏ j, (X - C (c j)) := by
  refine ⟨∏ j ∈ Finset.univ.erase i, (c i - c j)⁻¹, ?_⟩
  rw [Lagrange.basis]
  simp only [Lagrange.basisDivisor]
  rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    map_prod]
  ring

/-- If `T u = a u`, then `f(T) u = f(a) u` for every polynomial `f`. -/
theorem aeval_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {T : Module.End K V}
    {a : K} {u : V} (h : T u = a • u) (f : K[X]) : aeval T f u = f.eval a • u := by
  by_cases hu : u = 0
  · simp [hu]
  · exact aeval_apply_of_hasEigenvector ⟨mem_eigenspace_iff.2 h, hu⟩

/-- The claim `m5`. The product `(T - c_1) ... (T - c_k)` is taken in this order. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V)
    (k : ℕ) (c : Fin k → K) (hc : Function.Injective c)
    (hT : (List.ofFn fun i => T - algebraMap K (Module.End K V) (c i)).prod = 0) :
    (∀ v : V, ∃! u : Fin k → V, v = ∑ i, u i ∧ ∀ i, T (u i) = c i • u i) ∧
    (FiniteDimensional K V → ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ j, ∃ i, HasEigenvector T (c i) (b j)) := by
  have hT' : aeval T (∏ j, (X - C (c j))) = 0 := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn, ← hT]
    congr 2
    funext i
    simp
  have hsum : ∀ v : V, ∑ i, aeval T (Lagrange.basis Finset.univ c i) v = v := by
    intro v
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · have h1 : (1 : Module.End K V) = 0 := by simpa using hT'
      have h2 := LinearMap.congr_fun h1 v
      simpa using h2.symm
    · rw [← LinearMap.sum_apply, ← map_sum,
        Lagrange.sum_basis hc.injOn Finset.univ_nonempty, map_one, one_apply_eq_self]
  have heig : ∀ (v : V) (i : Fin k), T (aeval T (Lagrange.basis Finset.univ c i) v) =
      c i • aeval T (Lagrange.basis Finset.univ c i) v := by
    intro v i
    obtain ⟨a, ha⟩ := mul_basis c i
    have h := LinearMap.congr_fun (congrArg (aeval T) ha) v
    rw [map_mul, map_mul, hT', mul_zero, map_sub, aeval_X, aeval_C] at h
    exact sub_eq_zero.1 h
  constructor
  · intro v
    refine ⟨fun i => aeval T (Lagrange.basis Finset.univ c i) v, ⟨(hsum v).symm, heig v⟩, ?_⟩
    rintro u ⟨rfl, hu⟩
    funext i
    simp only [map_sum, aeval_apply (hu _)]
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i), one_smul]
    · intro j _ hj
      rw [Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro _
    let s : Set V := {v | ∃ i, HasEigenvector T (c i) v}
    have hs : ⊤ ≤ Submodule.span K s := by
      intro v _
      rw [← hsum v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h : aeval T (Lagrange.basis Finset.univ c i) v = 0
      · rw [h]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨i, mem_eigenspace_iff.2 (heig v i), h⟩
    let b := Module.Basis.ofSpan hs
    have hfin := Module.Finite.finite_basis b
    refine ⟨b.reindex (Finite.equivFinOfCardEq (Module.finrank_eq_nat_card_basis b).symm), fun j => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hs (Set.mem_range_self _)

end Arche.Developments.TwiceIsNothing.Claim5
