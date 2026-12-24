import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic

/-! Locally trivial maps, the open box in a cube and the relative lifting of cubes.
All files of this folder use these definitions. -/

namespace Arche.Lessons.Fibrations.Shared
open Set Topology
open scoped unitInterval

variable {E B X : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]

/-- top.fibrations.bundles. A continuous map is locally trivial with the fibre `F` if each point
of the base has an open neighbourhood `U` with a homeomorphism `p⁻¹(U) → U × F` over `U`. -/
structure LocallyTrivial (F : Type*) [TopologicalSpace F] (p : E → B) : Prop where
  continuous : Continuous p
  chart : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ h : ↥(p ⁻¹' U) ≃ₜ ↥U × F, ∀ x, ((h x).1 : B) = p x

/-- The set `J = I^N × {0} ∪ ∂I^N × I`, bottom and sides of the cube `I^N × I`. -/
def box (N : Type*) : Set ((N → I) × I) := {z | z.2 = 0 ∨ z.1 ∈ Cube.boundary N}

/-- Maps of the cube `I^N × I` to the base can be lifted with a given lift on the box. -/
def LiftsCube (N : Type*) (p : E → B) : Prop :=
  ∀ (H : C((N → I) × I, B)) (g : C(box N, E)), (∀ z, p (g z) = H z) →
    ∃ G : C((N → I) × I, E), (∀ z, p (G z) = H z) ∧ ∀ z : box N, G z = g z

/-- The same with a partial lift that is a function on the cube, continuous on the box. -/
lemma LiftsCube.on {N : Type*} {p : E → B} (hp : LiftsCube N p) (H : C((N → I) × I, B))
    {g : (N → I) × I → E} (cg : ContinuousOn g (box N)) (hg : ∀ z ∈ box N, p (g z) = H z) :
    ∃ G : C((N → I) × I, E), (∀ z, p (G z) = H z) ∧ ∀ z ∈ box N, G z = g z := by
  obtain ⟨G, h, k⟩ := hp H ⟨(box N).domRestrict g, cg.domRestrict⟩ (fun z => hg z z.2)
  exact ⟨G, h, fun z hz => k ⟨z, hz⟩⟩

lemma isClosed_boundary (N : Type*) [Finite N] : IsClosed (Cube.boundary N) := by
  have : Cube.boundary N = ⋃ i, {y : N → I | y i = 0 ∨ y i = 1} := by
    ext y; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

lemma isClosed_box (N : Type*) [Finite N] : IsClosed (box N) :=
  (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_boundary N).preimage continuous_fst)

/-- A function that agrees with continuous ones on two closed sets is continuous on the union. -/
lemma glue {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) {g a b : X → E}
    (ha : ContinuousOn a s) (hb : ContinuousOn b t) (ea : EqOn g a s) (eb : EqOn g b t) :
    ContinuousOn g (s ∪ t) :=
  (ha.congr ea).union_of_isClosed (hb.congr eb) hs ht

end Arche.Lessons.Fibrations.Shared
