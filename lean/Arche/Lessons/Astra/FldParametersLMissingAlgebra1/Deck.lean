import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Regular
import Arche.Lessons.Coverings.Deck
import Arche.Lessons.RiemannSurfaces.MonodromyLists

namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Deck
open Set Arche.Lessons.Coverings.Deck

variable {G : Type*} [Group G] {k : ℕ}

/-- For right-regular monodromy the stabilizers all coincide. The deck
transformations act by left translations in the same numbering. -/
theorem translations {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace E] [LocallyPathConnectedSpace B] {p : E → B} {b : B}
    (hp : IsCoveringMap p) (ν : Fib p b ≃ G)
    (right : ∀ g : Loops b, ∃ z : G, ∀ x, ν (go hp x g) = ν x * z) :
    Nonempty (deck p ≃* G) ∧ ∀ x y : Fib p b, ∃ d : deck p, move d x = y := by
  have tr (x y : Fib p b) : ∃ d : deck p, move d x = y := by
    apply realize hp x y
    intro g
    obtain ⟨z,hz⟩ := right g
    rw [← ν.injective.eq_iff, hz, ← ν.injective.eq_iff (a := go hp y g), hz]
    simp
  let o := ν.symm 1
  have ho : ν o = 1 := ν.apply_symm_apply _
  let m (d : deck p) := ν (move d o)
  have left (d : deck p) (x : Fib p b) : ν (move d x) = m d * ν x := by
    obtain ⟨g,rfl⟩ := orbit hp o x
    obtain ⟨z,hz⟩ := right g
    rw [← commute hp o g d, hz, hz, ho, one_mul]
  have bij : Function.Bijective m := by
    refine ⟨fun _ _ h => unique hp o (ν.injective h),fun z => ?_⟩
    obtain ⟨d,hd⟩ := tr o (ν.symm z)
    exact ⟨d, (congrArg ν hd).trans (ν.apply_symm_apply z)⟩
  exact ⟨⟨{ Equiv.ofBijective m bij with map_mul' := fun d e => left d (move e o) }⟩,tr⟩

open Arche.Lessons.RiemannSurfaces MonodromyPlace MonodromyStandard MonodromyAction
  MonodromyRestrict MonodromyLists
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {s : Fin (k + 1) → Sph} {b : ↥(range s)ᶜ}
  {γ : Fin (k + 1) → FundamentalGroup ↥(range s)ᶜ b} {f : X → Sph}

theorem certificate (a : Fin k → G) (ha : Subgroup.closure (range a) = ⊤)
    (e : G ≃ Fin (Nat.card G)) (hγ : Standard s b γ) (hf : Ramified (range s) (Nat.card G) f)
    (desc : Describes γ f (fun i => e.permCongr (Regular.perms a i))) :
    Nonempty (deck ((range s)ᶜ.restrictPreimage f) ≃* G) ∧
      ∀ x y : Fib ((range s)ᶜ.restrictPreimage f) b, ∃ d, move d x = y := by
  have := path_connected (finite_range s) hf
  have := (complement_local (finite_range s)).1
  obtain ⟨hp,ν,hν⟩ := desc
  let μ := ν.trans e.symm
  let π := μ.permCongrHom.toMonoidHom.comp (hp.monodromyPerm b)
  have acts (i) : π (γ i) = Regular.perms a i := by
    ext1 y
    change e.symm (ν (hp.monodromyPerm b (γ i) (ν.symm (e y)))) = _
    rw [hν,ν.apply_symm_apply]
    simp [Equiv.permCongr_apply]
  have eq := (Regular.regular a ha γ (generated hγ.free) π acts).1
  apply translations hp μ
  intro g
  obtain ⟨z,hz⟩ := (show π g.unop ∈ (Regular.rho G).range by rw [← eq]; exact ⟨_,rfl⟩)
  refine ⟨z⁻¹, fun x => ?_⟩
  have t := congrArg (fun h : Equiv.Perm G => h (μ x)) hz
  change μ x * z⁻¹ = μ (hp.monodromyPerm b g.unop (μ.symm (μ x))) at t
  rw [μ.symm_apply_apply] at t
  exact t.symm

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Deck
