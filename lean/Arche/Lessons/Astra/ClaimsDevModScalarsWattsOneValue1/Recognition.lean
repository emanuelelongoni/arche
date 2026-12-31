import Arche.Lessons.Next.N9Scalars.Recognise

namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Recognition

open Arche.Lessons.Next.N9Scalars.NearMisses
open Arche.Lessons.Next.N9Scalars.Recognise

/-- The two positive cases use natural isomorphisms, with ℤ/6 written as
the quotient of ℤ by its principal ideal (6). In each negative case the
obstruction rules out all possible tensor factors. -/
theorem certificate :
    TensorForm ConA (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)})) ∧
    ¬ IsTensor ConB ∧
    ¬ IsTensor ConC ∧
    TensorForm (ConHom (Fin 3 → ℤ)) (Fin 3 → ℤ) ∧
    ¬ IsTensor (ConHom ℚ) := by
  obtain ⟨a,d,_,b,c,e⟩ := recognise
  exact ⟨a,b.1,c.1,d,e.1⟩

end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Recognition
