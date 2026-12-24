import Arche.Lessons.ModularForms.JOrder

open UpperHalfPlane Function.Periodic Polynomial
open scoped MatrixGroups Manifold
noncomputable section
namespace Arche.Lessons.ModularForms.J
open JValues JPolynomial JCount
local notation "𝕢" => qParam 1

/-- nt.modforms.j.proof. The first three clauses are the description of j before part (a):
j is holomorphic and invariant, and qj is a holomorphic function of q in the unit disc that
begins 1 + 744q + ⋯. Then come the parts (a), (b) and (c). -/
theorem j_function :
    MDiff j ∧ (∀ (γ : SL(2, ℤ)) z, j (γ • z) = j z) ∧
    (∃ J : ℂ → ℂ, DifferentiableOn ℂ J (Metric.ball 0 1) ∧ J 0 = 1 ∧ deriv J 0 = 744 ∧
      ∀ z : ℍ, J (𝕢 z) = 𝕢 z * j z) ∧
    ((∀ c, ∃ z, j z = c) ∧ ∀ z w, j z = j w → ∃ γ : SL(2, ℤ), w = γ • z) ∧
    (∀ (F : ℍ → ℂ) (N : ℕ), MDiff F → (∀ (γ : SL(2, ℤ)) z, F (γ • z) = F z) →
      PoleAtMost N F → ∃ P : ℂ[X], P.natDegree ≤ N ∧ ∀ z, F z = P.eval (j z)) ∧
    ∀ z : ℍ, analyticOrderAt (fun x => j (ofComplex x) - j z) z = e z :=
  ⟨j_holomorphic, invariant, ⟨Js, Js_diff, Js_start.1, Js_start.2, Js_eq⟩,
    ⟨onto, separation⟩, fun F N hF hi hp => polynomial N F hF hi hp, JOrder.order⟩

end Arche.Lessons.ModularForms.J
