import Mathlib

namespace Arche.Lessons.Coverings.UniqueLift
open Set Filter Topology
open scoped unitInterval
noncomputable section

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} {g h : Y → E}

/-- top.coverings.unique-lift.proof. Compare the two sheet labels locally. -/
theorem uniqueLift [ConnectedSpace Y] (hp : IsCoveringMap p) (hg : Continuous g)
    (hh : Continuous h) (he : p ∘ g = p ∘ h) (a : Y) (ha : g a = h a) : g = h := by
  have cmp (y : Y) : ∀ᶠ z in 𝓝 y, g z = h z ↔ g y = h y := by
    have : Nonempty ↥(p ⁻¹' {p (g y)}) := ⟨⟨g y,rfl⟩⟩
    have H := hp (p (g y))
    have := H.discreteTopology_fiber
    let t := H.toTrivialization
    have gy : g y ∈ t.source := t.mem_source.mpr H.mem_toTrivialization_baseSet
    have hy : h y ∈ t.source := t.mem_source.mpr (by
      rw [← show p (g y) = p (h y) from congrFun he y]
      exact H.mem_toTrivialization_baseSet)
    let V := fun e => t.source ∩ (Prod.snd ∘ t) ⁻¹' {(t e).2}
    have op (e : E) : IsOpen (V e) :=
      t.continuousOn_toFun.isOpen_inter_preimage t.open_source
        (continuous_snd.isOpen_preimage {_} (isOpen_discrete _))
    have same (z : Y) (u : g z ∈ t.source) (v : h z ∈ t.source) :
        g z = h z ↔ (t (g z)).2 = (t (h z)).2 := by
      refine ⟨fun e => by rw [e], fun e => t.injOn u v (Prod.ext ?_ e)⟩
      rw [t.proj_toFun _ u,t.proj_toFun _ v]
      exact congrFun he z
    filter_upwards [(hg.continuousAt (x := y)) ((op (g y)).mem_nhds ⟨gy,rfl⟩),
      (hh.continuousAt (x := y)) ((op (h y)).mem_nhds ⟨hy,rfl⟩)] with z u v
    rw [same z u.1 v.1, same y gy hy, show (t (g z)).2 = (t (g y)).2 from u.2,
      show (t (h z)).2 = (t (h y)).2 from v.2]
  let A := {y | g y = h y}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun y hy =>
    (cmp y).mono fun _ hz => hz.mpr hy
  have hc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun y hy =>
    (cmp y).mono fun _ hz => mt hz.mp hy
  have hall : A = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨a,ha⟩
  funext y
  exact show y ∈ A from hall.symm ▸ (mem_univ y)
end
end Arche.Lessons.Coverings.UniqueLift
