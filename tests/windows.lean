import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Filter Topology
universe u
variable {X : Type u} [TopologicalSpace X]

example :
    (∀ x : X, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsConnected V ∧ V ⊆ N) ↔
    (∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ O : Set X, IsOpen O ∧
      connectedComponentIn U x = U ∩ O) := Arche.Windows.criterion

#print axioms Arche.Windows.criterion

open Arche.Windows

example (h : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ O : Set X, IsOpen O ∧
      connectedComponentIn U x = U ∩ O) :
    ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsConnected V ∧ V ⊆ N :=
  basis h

example :
    (∀ x : X, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPathConnected V ∧ V ⊆ N) ↔
    (∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ O : Set X, IsOpen O ∧
      pathComponentIn U x = U ∩ O) := pathTest

example (h : ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPathConnected V ∧ V ⊆ N) :
    (∀ x : X, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsConnected V ∧ V ⊆ N) ∧
    (∀ U : Set X, IsOpen U → ∀ x ∈ U, pathComponentIn U x = connectedComponentIn U x) ∧
    (∀ x : X, pathComponent x = connectedComponent x) ∧
    (IsPreconnected (univ : Set X) → ∀ x y : X, Joined x y) :=
  ⟨forget h, agree h, book h, journeys h⟩

#print axioms Arche.Windows.move
#print axioms Arche.Windows.enlarge
#print axioms Arche.Windows.basis
#print axioms Arche.Windows.whole
#print axioms Arche.Windows.pathTest
#print axioms Arche.Windows.pathBasis
#print axioms Arche.Windows.forget
#print axioms Arche.Windows.agree
#print axioms Arche.Windows.book
#print axioms Arche.Windows.journeys

open Arche.Windows.Lamp

example :
    IsPreconnected (univ : Set Lamp) ∧ (∀ x : Lamp, connectedComponentIn univ x = univ) ∧
    (∀ x : Lamp, IsOpen (connectedComponentIn univ x)) ∧ IsOpen panel ∧
    (∀ x ∈ panel, connectedComponentIn panel x = {x}) ∧
    (∀ n, ∃ O, IsOpen O ∧ connectedComponentIn panel (dot n) = panel ∩ O) ∧
    (∀ O : Set Lamp, IsOpen O → limit ∈ panel ∩ O → ∃ k, ∀ n ≥ k, dot n ∈ panel ∩ O) ∧
    (¬ ∃ O : Set Lamp, IsOpen O ∧ connectedComponentIn panel limit = panel ∩ O) ∧
    ¬ Local (IsConnected (α := Lamp)) := globalFailure

example :
    Local (IsConnected (α := ↥pair)) ∧ ¬ IsPreconnected (univ : Set ↥pair) := pairFailure

#print axioms Arche.Windows.byPaths
#print axioms Arche.Windows.board
#print axioms Arche.Windows.split
#print axioms Arche.Windows.single
#print axioms Arche.Windows.globalFailure
#print axioms Arche.Windows.pairFailure
#print axioms Arche.Windows.valid
#print axioms Arche.Windows.windowAnswer
#print axioms Arche.Windows.pathsAnswer
#print axioms Arche.Windows.switchAnswer
