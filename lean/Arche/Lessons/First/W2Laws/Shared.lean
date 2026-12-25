import Arche.Lessons.First.W2Structures.Basic

/-! # Free algebras and generated subalgebras

Definitions used by the certificates of the cluster `alg-laws`. -/

namespace Arche.Lessons.First.W2Laws.Shared
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
universe s u v x

variable {σ : Signature.{s}}

/-- `alg.laws.free-algebra`. The algebra `F` with `i : X → F` is free in the class `K` on `X`. -/
def IsFree (K : Alg.{s,u} σ → Prop) {X : Type x} (F : Alg.{s,u} σ) (i : X → F) : Prop :=
  K F ∧ ∀ A, K A → ∀ a : X → A, ∃! f : Hom F A, ∀ y, f (i y) = a y

/-- The intersection of all subalgebras that contain `S`. -/
def gen {A : Alg.{s,u} σ} (S : Set A) : Subalg A :=
  interAlg fun U : {U : Subalg A // S ⊆ U.set} => U.1

end Arche.Lessons.First.W2Laws.Shared
