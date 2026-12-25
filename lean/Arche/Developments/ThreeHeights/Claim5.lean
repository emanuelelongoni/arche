import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.dual.basis.three-heights`: the dual vectors of a basis
that may be infinite.

For a basis `b` the dual vector of `b i` is `b.coord i`, the coordinate at `b i`.
-/

open Module Polynomial

section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A combination of dual vectors is 0 at all but finitely many members of the basis. -/
theorem finite_support (b : Basis ι K V) {f : Dual K V}
    (hf : f ∈ Submodule.span K (Set.range b.coord)) : {i | f (b i) ≠ 0}.Finite := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    refine (Set.finite_singleton j).subset fun i hi => ?_
    by_contra hij
    exact hi (by simp [show i ≠ j from hij])
  | zero => simp
  | add f g _ _ hf hg =>
    refine (hf.union hg).subset fun i hi => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hi (by simp [hcon.1, hcon.2])
  | smul a f _ hf =>
    refine hf.subset fun i hi h => hi (by simp [h])

/-- A functional with the value 1 at every member of an infinite basis is no combination of the
dual vectors. -/
theorem not_mem_span [Infinite ι] (b : Basis ι K V) {s : Dual K V} (hs : ∀ i, s (b i) = 1) :
    s ∉ Submodule.span K (Set.range b.coord) := fun h => by
  have h1 := finite_support b h
  simp only [hs, ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true] at h1
  exact Set.infinite_univ h1

/-- For every choice of values on a basis there is exactly one functional. -/
theorem existsUnique_functional (b : Basis ι K V) (a : ι → K) :
    ∃! f : Dual K V, ∀ i, f (b i) = a i :=
  ⟨b.constr K a, fun i => b.constr_basis K a i,
    fun _ hf => b.ext fun i => (hf i).trans (b.constr_basis K a i).symm⟩

/-- The dual vectors span exactly if the basis is finite. -/
theorem span_eq_top_iff (b : Basis ι K V) :
    Submodule.span K (Set.range b.coord) = ⊤ ↔ Finite ι := by
  classical
  constructor
  · intro h
    by_contra hcon
    have : Infinite ι := not_finite_iff_infinite.1 hcon
    obtain ⟨s, hs, -⟩ := existsUnique_functional b fun _ => 1
    exact not_mem_span b hs (h ▸ Submodule.mem_top)
  · intro h
    rw [← b.coe_dualBasis]
    exact b.dualBasis.span_eq

end

/-- The claim `m5`. -/
theorem certificate :
    (∀ (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V),
      -- the dual vectors are independent, whether the basis is finite or not
      LinearIndependent K b.coord ∧
      -- if the basis is infinite, there is exactly one functional with the value 1 at every
      -- member, and it is not in the span of the dual vectors
      (Infinite ι → (∃! s : Dual K V, ∀ i, s (b i) = 1) ∧
        ∀ s : Dual K V, (∀ i, s (b i) = 1) → s ∉ Submodule.span K (Set.range b.coord)) ∧
      -- the dual vectors span the dual space exactly if the basis is finite
      (Submodule.span K (Set.range b.coord) = ⊤ ↔ Finite ι)) ∧
    -- real polynomials with the basis of the powers of `x`; the dual vectors are the coefficients
    (∃ b : Basis ℕ ℝ ℝ[X], (∀ n, b n = X ^ n) ∧ (∀ n p, b.coord n p = p.coeff n) ∧
      -- the height at 1 is a functional with the value 1 at each power, and no combination
      ∃ s : Dual ℝ ℝ[X], (∀ p, s p = p.eval 1) ∧ (∀ n, s (b n) = 1) ∧
        s ∉ Submodule.span ℝ (Set.range b.coord)) ∧
    -- for every sequence there is exactly one functional with these values at the powers
    (∀ a : ℕ → ℝ, ∃! f : Dual ℝ ℝ[X], ∀ n, f (X ^ n) = a n) := by
  have hb : ∀ n, basisMonomials ℝ n = X ^ n := fun n => by
    rw [coe_basisMonomials, X_pow_eq_monomial]
  refine ⟨fun K V ι _ _ _ b => ⟨b.linearIndependent_coord, fun _ =>
      ⟨existsUnique_functional b _, fun s hs => not_mem_span b hs⟩, span_eq_top_iff b⟩,
    ⟨basisMonomials ℝ, hb, fun n p => rfl, leval 1, fun p => rfl, fun n => ?_,
      not_mem_span _ fun n => ?_⟩, fun a => ?_⟩
  · simp [hb, leval_apply]
  · simp [hb, leval_apply]
  · simpa only [hb] using existsUnique_functional (basisMonomials ℝ) a

end Arche.Developments.ThreeHeights.Claim5
