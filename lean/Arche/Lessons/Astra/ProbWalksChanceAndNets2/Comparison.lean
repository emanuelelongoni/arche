import Arche.Lessons.Astra.ProbWalksChanceAndNets2.Shared
import Arche.Lessons.Astra.ProbWalksChanceAndNets4.PlacesAlike

/-! The corrected comparison explicitly requires a bijection preserving both edges and nonedges. -/

noncomputable section
namespace Arche.Lessons.Astra.ProbWalksChanceAndNets2.Comparison

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
open Arche.Lessons.Next.N12Walks.GraphWalk
open Arche.Lessons.Astra
open Arche.Lessons.Astra.ProbWalksChanceAndNets2 Arche.Lessons.Astra.ProbWalksChanceAndNets2.Shared


open ProbWalksChanceAndNets4
variable {S : Type*} {G : SimpleGraph S}

def alike (G : SimpleGraph S) : Prop :=
  ∀ a b, ∃ f : S → S, Function.Bijective f ∧ f a = b ∧
    (∀ x y, G.Adj x y → G.Adj (f x) (f y)) ∧ (∀ x y, ¬ G.Adj x y → ¬ G.Adj (f x) (f y))

theorem iff_homogeneous : alike G ↔ ProductWalk.Homogeneous G := by
  constructor
  · intro h a b
    obtain ⟨f,bij,eq,edge,nonedge⟩ := h a b
    let e : G ≃g G :=
      { toEquiv := Equiv.ofBijective f bij
        map_rel_iff' := fun {x y} => ⟨fun k => Classical.byContradiction fun n => nonedge x y n k,
          edge x y⟩ }
    exact ⟨e,eq⟩
  · intro h a b
    obtain ⟨e,eq⟩ := h a b
    exact ⟨e,e.toEquiv.bijective,eq,fun _ _ => e.map_adj_iff.mpr,
      fun _ _ n h => n (e.map_adj_iff.mp h)⟩

local instance : MeasurableSpace S := ⊤

theorem positive [Infinite S] [LF G] (conn : G.Connected) (symmetry : alike G)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : S} {X Y : ℕ → Ω → S}
    (hx : IsWalk G a μ X) (hy : IsWalk G a μ Y)
    (hi : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ)
    (recurs : ∀ᵐ ω ∂μ, ω ∈ returns X a) :
    ∀ᵐ ω ∂μ, {n | X n ω = Y n ω}.Infinite :=
  ((PlacesAlike.solution conn (iff_homogeneous.mp symmetry) hx hy hi).2.1 recurs).2.2

end Arche.Lessons.Astra.ProbWalksChanceAndNets2.Comparison
