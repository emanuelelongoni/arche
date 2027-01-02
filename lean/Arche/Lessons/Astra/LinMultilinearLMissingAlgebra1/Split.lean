import Arche.Lessons.Symmetric.Classification

namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Split

open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Classification
open Arche.Lessons.TableauxAndPaths.Tableaux (Shape f)
open Arche.Lessons.Induction.Support
open Module Representation
open scoped TensorProduct Classical

noncomputable section

variable {n : ℕ} {K U : Type} [Field K] [AddCommGroup U] [Module K U]
  (τ : Representation K (G n) U)

abbrev Hom (a : Shape n) := (srep K a).IntertwiningMap τ
abbrev Block (a : Shape n) := Sp K a ⊗[K] Hom τ a
abbrev Parts := ∀ a : Shape n, Block τ a

def post (D : τ.IntertwiningMap τ) (a : Shape n) : Module.End K (Hom τ a) where
  toFun α := D.comp α
  map_add' α β := by ext s; exact map_add D _ _
  map_smul' r α := by ext s; exact map_smul D r _

@[simp] lemma post_apply (D : τ.IntertwiningMap τ) (a : Shape n) (α : Hom τ a) (s : Sp K a) :
    post τ D a α s = D (α s) := rfl

def piece (a : Shape n) : Block τ a →ₗ[K] U :=
  TensorProduct.lift (LinearMap.flip (IntertwiningMap.toLinearMapl (srep K a) τ))

@[simp] lemma piece_apply (a : Shape n) (s : Sp K a) (α : Hom τ a) :
    piece τ a (s ⊗ₜ[K] α) = α s := rfl

def evaluate : Parts τ →ₗ[K] U where
  toFun v := ∑ a, piece τ a (v a)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum]

lemma evaluate_single (a : Shape n) (v : Block τ a) :
    evaluate τ (Pi.single a v) = piece τ a v := by
  change (∑ b, piece τ b ((Pi.single a v : Parts τ) b)) = _
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ h
    rw [Pi.single_eq_of_ne h, map_zero]
  · simp

variable [CharZero K] [FiniteDimensional K U]

theorem dimension : finrank K U = ∑ a : Shape n, f a * finrank K (Hom τ a) := by
  have h := Symmetric.Multiplicity.expand (fun a : Shape n => srep K a)
    (irreducible K) (end_one K) (fun _ _ => distinct K) (exhausted K) τ 1
  simp only [char_one, dim K, mul_comm (finrank K _ : K)] at h
  exact_mod_cast h

theorem onto : Function.Surjective (evaluate τ) := by
  obtain ⟨m,T,p,j,hT,_,sum⟩ := splitSimple τ
  intro u
  rw [← sum u]
  change ∑ i, j i (p i u) ∈ LinearMap.range (evaluate τ)
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a,⟨e⟩⟩ := exhausted K (T i).toRepresentation (hT i)
  refine ⟨Pi.single a ((e.symm (p i u)) ⊗ₜ[K] ((j i).comp e.toIntertwiningMap)), ?_⟩
  rw [evaluate_single, piece_apply, IntertwiningMap.comp_apply]
  exact congrArg (j i) (e.apply_symm_apply _)

/-- Evaluation is onto by Maschke and classification. The character identity at
the identity counts its source using the scalar endomorphism theorem. -/
def evalEquiv : Parts τ ≃ₗ[K] U := by
  have eq : finrank K (Parts τ) = finrank K U := by
    unfold Parts
    rw [finrank_pi_fintype, dimension τ]
    simp only [Block, finrank_tensorProduct, dim K]
  exact LinearEquiv.ofBijective (evaluate τ)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr (onto τ), onto τ⟩

theorem single (a : Shape n) (s : Sp K a) (α : Hom τ a) :
    evalEquiv τ (Pi.single a (s ⊗ₜ[K] α)) = α s :=
  (evaluate_single τ a _).trans (piece_apply τ a s α)

variable (p : G n) (D : τ.IntertwiningMap τ)

omit [CharZero K] [FiniteDimensional K U] in
lemma piece_action (a : Shape n) (v : Block τ a) :
    piece τ a (TensorProduct.map (srep K a p) (post τ D a) v) = τ p (D (piece τ a v)) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s α =>
    rw [TensorProduct.map_tmul, piece_apply, piece_apply]
    exact IntertwiningMap.isIntertwining (srep K a) τ (D.comp α) p s

theorem action (v : Parts τ) :
    evalEquiv τ (fun a => TensorProduct.map (srep K a p) (post τ D a) (v a)) =
      τ p (D (evalEquiv τ v)) := by
  change (∑ a, piece τ a (TensorProduct.map (srep K a p) (post τ D a) (v a))) =
    τ p (D (∑ a, piece τ a (v a)))
  simp only [map_sum, piece_action]

theorem mixed : LinearMap.trace K U (τ p * D.toLinearMap) =
    ∑ a : Shape n, LinearMap.trace K (Hom τ a) (post τ D a) * (srep K a).character p := by
  let pr (a : Shape n) : U →ₗ[K] Block τ a :=
    (LinearMap.proj a).comp (evalEquiv τ).symm.toLinearMap
  have h (x : U) : ∑ a, piece τ a (pr a x) = x := (evalEquiv τ).apply_symm_apply x
  rw [splitTrace pr (piece τ) h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq : (pr a).comp ((τ p * D.toLinearMap).comp (piece τ a)) =
      TensorProduct.map (srep K a p) (post τ D a) := by
    apply LinearMap.ext
    intro v
    let z := TensorProduct.map (srep K a p) (post τ D a) v
    change (evalEquiv τ).symm (τ p (D (piece τ a v))) a = z
    rw [← piece_action, show piece τ a z = evalEquiv τ (Pi.single a z) from
      (evaluate_single τ a z).symm, LinearEquiv.symm_apply_apply, Pi.single_eq_same]
  rw [eq,LinearMap.trace_tensorProduct',mul_comm]
  rfl

end
end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Split
