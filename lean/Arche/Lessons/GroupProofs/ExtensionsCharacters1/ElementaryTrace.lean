import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.ElementaryTrace
open Matrix Finset Module

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]

/-- `tr(AB) = tr(BA)`: write out both double sums and use that scalars commute. -/
lemma mul_comm_rect (A : Matrix m n F) (B : Matrix n m F) : (A * B).trace = (B * A).trace := by
  calc (A * B).trace = ∑ i, ∑ j, A i j * B j i := by simp [Matrix.trace, Matrix.mul_apply]
    _ = ∑ j, ∑ i, B j i * A i j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _
    _ = (B * A).trace := by simp [Matrix.trace, Matrix.mul_apply]

/-- The two factors `SA` and `S⁻¹`. -/
lemma conj_invariant [DecidableEq n] (S : (Matrix n n F)ˣ) (A : Matrix n n F) :
    (S.val * A * S⁻¹.val).trace = A.trace := by
  rw [mul_comm_rect, ← mul_assoc, Units.inv_mul, one_mul]

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The change-of-basis formula, with the change-of-basis matrix as the invertible matrix. -/
lemma change_basis [DecidableEq n] (b c : Basis n F V) (f : V →ₗ[F] V) :
    ∃ S : (Matrix n n F)ˣ,
      LinearMap.toMatrix c c f = S.val * LinearMap.toMatrix b b f * S⁻¹.val :=
  ⟨⟨c.toMatrix b, b.toMatrix c, c.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip c⟩,
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c b c b f).symm⟩

/-- Certifies `grp.extensions.elementary-trace-identities.proof-sum-diagonal-entries`.
The matrices may have any finite index sets, the empty one included. -/
theorem trace_identities [DecidableEq n] :
    (∀ A : Matrix n n F, A.trace = ∑ i, A i i) ∧
    (∀ (c : F) (A B : Matrix n n F),
      (A + B).trace = A.trace + B.trace ∧ (c • A).trace = c * A.trace) ∧
    (∀ (A : Matrix m n F) (B : Matrix n m F), (A * B).trace = (B * A).trace) ∧
    (∀ (S : (Matrix n n F)ˣ) (A : Matrix n n F), (S.val * A * S⁻¹.val).trace = A.trace) ∧
    (∀ (b c : Basis n F V) (f : V →ₗ[F] V),
      (LinearMap.toMatrix b b f).trace = (LinearMap.toMatrix c c f).trace) ∧
    (∀ (b : Basis n F V) (f : V →ₗ[F] V) (d : n → F), LinearMap.toMatrix b b f = diagonal d →
      (∀ i, f (b i) = d i • b i) ∧
      (LinearMap.toMatrix b b f).charpoly.roots = univ.val.map d ∧
      (LinearMap.toMatrix b b f).trace = ((LinearMap.toMatrix b b f).charpoly.roots).sum ∧
      (LinearMap.toMatrix b b f).trace = ∑ i, d i) := by
  refine ⟨fun _ => rfl, fun c A B => ⟨?_, ?_⟩, mul_comm_rect, conj_invariant, ?_, ?_⟩
  · simp [Matrix.trace, sum_add_distrib]
  · simp [Matrix.trace, mul_sum]
  · intro b c f
    obtain ⟨S, h⟩ := change_basis b c f
    rw [h, conj_invariant]
  · intro b f d h
    have e : (diagonal d).charpoly.roots = univ.val.map d := by
      rw [charpoly_diagonal, prod_eq_multiset_prod, ← Function.comp_def (fun a => Polynomial.X - Polynomial.C a),
        ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
    have t : (diagonal d).trace = ∑ i, d i := by simp [Matrix.trace]
    refine ⟨fun i => ?_, h ▸ e, ?_, h ▸ t⟩
    · have := b.sum_repr (f (b i))
      rw [← this]
      have q (j : n) : b.repr (f (b i)) j = diagonal d j i := by
        rw [← h, LinearMap.toMatrix_apply]
      simp [q, diagonal_apply]
    · rw [h, e, t]; rfl

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.ElementaryTrace
