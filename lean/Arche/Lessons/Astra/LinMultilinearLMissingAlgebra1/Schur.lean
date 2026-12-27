import Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Expansion
import Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Split
import Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Tensor
import Mathlib
namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Schur
open Arche.Lessons.Symmetric.Shared Arche.Lessons.Symmetric.Submodule
open Arche.Lessons.TableauxAndPaths.Tableaux (Shape f)
open Arche.Lessons.TableauxAndPaths.SchurDefinition
open Module Tensor
open scoped TensorProduct Classical
noncomputable section

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {n m : ℕ}

abbrev Functor (K V : Type) [Field K] [AddCommGroup V] [Module K V] (a : Shape n) :=
  Split.Hom (τ K V n) a

def induced (a : Shape n) (g : End K V) : End K (Functor K V a) :=
  Split.post (τ K V n) (D n g) a

theorem trace_formula (dim : finrank K V = m) (hm : 1 ≤ m) (a : Shape n)
    (g : End K V) (x : Fin m → K)
    (roots : g.charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i))) :
    LinearMap.trace K _ (induced a g) = MvPolynomial.eval x (schur K a.val m) := by
  refine congrFun (Expansion.compare K
    (fun b : Shape n => LinearMap.trace K _ (induced b g))
    (fun b => MvPolynomial.eval x (schur K b.val m)) ?_) a
  intro p
  exact (Split.mixed (τ K V n) p (D n g)).symm.trans
    ((Tensor.trace p g x dim roots).trans (Expansion.evaluated K hm x p))

lemma count (dim : finrank K V = m) (hm : 1 ≤ m) (a : Shape n) :
    finrank K (Functor K V a) = Fintype.card (Tableau a.val m) := by
  have h := trace_formula dim hm a (1 : End K V) (fun _ => 1)
    (by simp [LinearMap.charpoly_one,dim])
  have one : induced a (1 : End K V) = 1 := by
    apply LinearMap.ext
    intro α
    ext s
    change (D n (1 : End K V)).toLinearMap (α s) = α s
    rw [D_one]; rfl
  rw [one, LinearMap.trace_one] at h
  simpa [schur,monomialOf] using h

/-- The finite direct sum is represented by its product of blocks.
Equivariance holds even for noninvertible endomorphisms. -/
theorem certificate (dim : finrank K V = m) (hm : 1 ≤ m) (n : ℕ) (_hn : 1 ≤ n) :
    (∀ a : Shape n, finrank K (Functor K V a) = Fintype.card (Tableau a.val m) ∧
      (Subsingleton (Functor K V a) ↔ m < a.val.rowLens.length)) ∧
    (∀ (a : Shape n) (g : End K V) (x : Fin m → K),
      g.charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i)) →
      LinearMap.trace K _ (induced a g) = MvPolynomial.eval x (schur K a.val m)) ∧
    (∃ E : Split.Parts (τ K V n) ≃ₗ[K] T K V n,
      (∀ (a : Shape n) (s : Sp K a) (α : Functor K V a),
        E (Pi.single a (s ⊗ₜ[K] α)) = α s) ∧
      ∀ (p : G n) (g : End K V) (v : Split.Parts (τ K V n)),
        E (fun a => TensorProduct.map (srep K a p) (induced a g) (v a)) =
          τ K V n p (D n g (E v))) ∧
    m^n = ∑ a : Shape n, f a * finrank K (Functor K V a) := by
  refine ⟨fun a => ⟨count dim hm a,?_⟩, trace_formula dim hm,
    ⟨Split.evalEquiv _, Split.single _, fun p g => Split.action _ p (D n g)⟩,
    (Tensor.rank n dim).symm.trans (Split.dimension (τ K V n))⟩
  rw [← Module.finrank_zero_iff (R := K), count dim hm, ← not_le, ← Sorting.one a,
    ← Fintype.card_pos_iff]
  omega

end
end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Schur
