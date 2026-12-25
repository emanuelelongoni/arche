import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.invariant.lines.ten-times`, stated in the section
"Different numbers, independent vectors".
-/

/-- Let `T` be an operator on a space of finite dimension `n` over a field, and let `c 0, ...,
c (n - 1)` be `n` different eigenvalues of `T`. Then there is a basis whose vectors are eigenvectors
for these eigenvalues. Moreover any choice of one eigenvector for each of them is a basis. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Module.End K V) (n : ℕ) (hn : Module.finrank K V = n) (c : Fin n → K)
    (hc : Function.Injective c) (hT : ∀ i, Module.End.HasEigenvalue T (c i)) :
    (∃ b : Module.Basis (Fin n) K V, ∀ i, Module.End.HasEigenvector T (c i) (b i)) ∧
    ∀ v : Fin n → V, (∀ i, Module.End.HasEigenvector T (c i) (v i)) →
      ∃ b : Module.Basis (Fin n) K V, ⇑b = v := by
  have key : ∀ v : Fin n → V, (∀ i, Module.End.HasEigenvector T (c i) (v i)) →
      ∃ b : Module.Basis (Fin n) K V, ⇑b = v := by
    intro v hv
    have hli : LinearIndependent K v := Module.End.eigenvectors_linearIndependent' T c hc v hv
    have hspan : ⊤ ≤ Submodule.span K (Set.range v) :=
      (hli.span_eq_top_of_card_eq_finrank' (by simp [hn])).ge
    exact ⟨Module.Basis.mk hli hspan, Module.Basis.coe_mk hli hspan⟩
  refine ⟨?_, key⟩
  choose v hv using fun i => (hT i).exists_hasEigenvector
  obtain ⟨b, hb⟩ := key v hv
  exact ⟨b, fun i => hb ▸ hv i⟩

end Arche.Developments.TenTimes.Claim4
