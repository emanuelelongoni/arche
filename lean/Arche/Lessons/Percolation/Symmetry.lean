import Mathlib
import Arche.Lessons.Percolation.Shared

/-! Auxiliary for `Crossing`, `Uniqueness` and `NoInfinite`: an isomorphism of graphs maps independent
edges to independent edges and clusters to clusters, and exchanging open and closed edges exchanges
`p` and `1 - p`. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Symmetry
open Arche.Lessons.Percolation.Shared

/-- If all edges are open with the probability `p`, they are closed with the probability `1 - p`. -/
lemma map_not {E : Type*} (p : I) : (law E p).map (fun ω e => !ω e) = law E (σ p) := by
  unfold law
  refine (Measure.infinitePi_map_pi (fun _ : E => coin p) fun _ => measurable_of_countable not).trans
    (congrArg _ (funext fun _ => Measure.ext_of_singleton fun b => ?_))
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  cases b with
  | true =>
    have : not ⁻¹' {true} = {false} := by ext x; cases x <;> simp
    rw [this, coin_true, coin_false]; rfl
  | false =>
    have : not ⁻¹' {false} = {true} := by ext x; cases x <;> simp
    rw [this, coin_true, coin_false]; simp

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The configuration on `G` that belongs to a configuration on the isomorphic graph `H`. -/
def pull (φ : G ≃g H) (ω : H.edgeSet → Bool) : G.edgeSet → Bool := fun e => ω (φ.mapEdgeSet e)

lemma measurable_pull (φ : G ≃g H) : Measurable (pull φ) := by unfold pull; fun_prop

lemma map_pull (φ : G ≃g H) (p : I) : (law H.edgeSet p).map (pull φ) = law G.edgeSet p :=
  map_reindex φ.mapEdgeSet.injective

lemma law_pull (φ : G ≃g H) (p : I) {A : Set (G.edgeSet → Bool)} (mA : MeasurableSet A) :
    law H.edgeSet p {ω | pull φ ω ∈ A} = law G.edgeSet p A := by
  rw [← map_pull φ p, Measure.map_apply (measurable_pull φ) mA]; rfl

lemma adj_pull (φ : G ≃g H) (ω : H.edgeSet → Bool) (u v : V) :
    (openGraph ω).Adj (φ u) (φ v) ↔ (openGraph (pull φ ω)).Adj u v :=
  ⟨fun ⟨h, a⟩ => ⟨φ.map_adj_iff.mp h, a⟩, fun ⟨h, a⟩ => ⟨φ.map_adj_iff.mpr h, a⟩⟩

/-- An isomorphism maps the open edges to the open edges. -/
def openIso (φ : G ≃g H) (ω : H.edgeSet → Bool) : openGraph (pull φ ω) ≃g openGraph ω where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {u v} => adj_pull φ ω u v

lemma reachable_pull (φ : G ≃g H) (ω : H.edgeSet → Bool) (u v : V) :
    (openGraph (pull φ ω)).Reachable u v ↔ (openGraph ω).Reachable (φ u) (φ v) :=
  (openIso φ ω).reachable_iff.symm

lemma cluster_pull (φ : G ≃g H) (ω : H.edgeSet → Bool) (v : V) :
    cluster (pull φ ω) v = φ ⁻¹' cluster ω (φ v) := Set.ext fun w => reachable_pull φ ω v w

lemma infinite_pull (φ : G ≃g H) (ω : H.edgeSet → Bool) (v : V) :
    (cluster (pull φ ω) v).Infinite ↔ (cluster ω (φ v)).Infinite := by
  rw [cluster_pull]
  exact ⟨fun h f => h (f.preimage φ.injective.injOn), fun h f => h (by
    have := f.image φ
    rwa [Set.image_preimage_eq _ φ.surjective] at this)⟩

end Arche.Lessons.Percolation.Symmetry
