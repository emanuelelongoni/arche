import Arche.Developments.Treatises.Table3
import TauCeti.RepresentationTheory.OfMulAction.Trace
import TauCeti.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.Complex.Basic

namespace Arche.Developments.Treatises.Table5
open MulAction Pointwise Table Table3
attribute [local instance] starRingOfComm

/-- "A representation of a finite group is determined by its character": two representations of finite
dimension over the complex numbers are equivalent exactly when every element has the same trace. -/
theorem determined {G : Type*} [Group G] [Finite G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (∀ g, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ W (σ g)) ↔ Nonempty (ρ.Equiv σ) := by
  constructor
  · intro h
    exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ σ
      (funext h)
  · rintro ⟨e⟩ g
    exact congrFun (Representation.char_iso e) g

/-- "Over the complex numbers the two sets give the same representation": the spaces with the things of
the two sets as basis, on which the turns act by moving the basis. -/
theorem same_representation :
    Nonempty ((Representation.ofMulAction ℂ Turn Left).Equiv
      (Representation.ofMulAction ℂ Turn Right)) := by
  rw [← determined]
  intro g
  rw [Representation.trace_ofMulAction, Representation.trace_ofMulAction]
  exact_mod_cast seven.2.2.1 g

end Arche.Developments.Treatises.Table5
