import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Sign

/-- False denotes e, true denotes t. Only the product of two t's contributes k. -/
def table {n : ℕ} (k : ZMod n) (p q : ZMod n × Bool) : ZMod n × Bool :=
  (if p.2 then p.1 - q.1 + (if q.2 then k else 0) else p.1 + q.1, xor p.2 q.2)

theorem opening :
    (∀ p : ZMod 3 × Bool, table 1 (0, false) p = p ∧ table 1 p (0, false) = p) ∧
    (∀ p : ZMod 3 × Bool, Function.Bijective (table 1 p) ∧
      Function.Bijective (fun q => table 1 q p)) ∧
    (let u : ZMod 3 × Bool := (0, true)
     table 1 (table 1 u u) u = (1, true) ∧ table 1 u (table 1 u u) = (2, true)) := by
  refine ⟨by decide, ?_, by decide⟩
  have h : ∀ p q r : ZMod 3 × Bool,
      (table 1 p q = table 1 p r → q = r) ∧
      (table 1 q p = table 1 r p → q = r) := by decide
  intro p
  exact ⟨Finite.injective_iff_bijective.mp (fun {q r} => (h p q r).1),
    Finite.injective_iff_bijective.mp (fun {q r} => (h p q r).2)⟩

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Sign
