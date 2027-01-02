import Arche.Lessons.Next.N1Circle.Ideals

namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Lists

open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle (Symm)
open Arche.Lessons.Next.N1Circle.Ideals (I)
open scoped ComplexConjugate

/-- The order conditions, the bijection with nonzero ideals, and list arithmetic. -/
theorem m3 :
    (∀ D : Multiset ℂ, ∀ f : Trig,
      f ∈ I D ↔ f = 0 ∨ ∀ a, a ≠ 0 → D.count a ≤ ord a f) ∧
    (∀ D, Symm D → I D ≠ ⊥) ∧
    (∀ J : Ideal Trig, J ≠ ⊥ → ∃! D, Symm D ∧ I D = J) ∧
    (∀ D E, Symm D → Symm E → I D * I E = I (D + E) ∧ I D ⊔ I E = I (D ∩ E)) ∧
    (∀ f : Trig, f ≠ 0 → ∀ D, IsZeros f D → Ideal.span {f} = I D) := by
  refine ⟨fun _ _ => Ideals.mem_I, Ideals.ideals.1.1, Ideals.ideals.1.2,
    Ideals.ideals.2.1, ?_⟩
  intro f hf D hD
  rw [hD.unique (isZeros hf)]
  exact Ideals.span_eq_I hf

/-- Prime lists, unique factorisation, and the parity test for a single generator. -/
theorem m5 :
    (∀ P : Ideal Trig, P ≠ ⊥ → (P.IsPrime ↔
      (∃ a, ‖a‖ = 1 ∧ P = I {a}) ∨ ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ P = I {a, 1 / conj a})) ∧
    (∀ J : Ideal Trig, J ≠ ⊥ →
      ∃! M : Multiset (Ideal Trig), (∀ P ∈ M, P.IsPrime ∧ P ≠ ⊥) ∧ M.prod = J) ∧
    (∀ D, Symm D → ((∃ f, I D = Ideal.span {f}) ↔ Even (circ D).card)) ∧
    (∀ J K : Ideal Trig, (¬ ∃ f, J = Ideal.span {f}) → (¬ ∃ f, K = Ideal.span {f}) →
      ∃ f, J * K = Ideal.span {f}) := by
  obtain ⟨hp, rest⟩ := Ideals.ideals.2.2.2
  refine ⟨?_, rest⟩
  intro P hP
  rw [hp P hP]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a, ha, hn, h⟩
    exact ⟨a, ha, fun e => hn ((refl_eq_iff ha).mpr e).symm, h⟩
  · rintro ⟨a, ha, hn, h⟩
    exact ⟨a, ha, fun e => hn ((refl_eq_iff ha).mp e.symm), h⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Lists
