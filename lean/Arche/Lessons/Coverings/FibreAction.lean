import Mathlib

namespace Arche.Lessons.Coverings.FibreAction
open Set Filter Topology
open scoped unitInterval
noncomputable section

open FundamentalGroup CategoryTheory PathConnectedSpace
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (hp : IsCoveringMap p) {x : X}

abbrev Fiber (p : E → X) (x : X) := ↥(p ⁻¹' {x})

def follow (e : Fiber p x) (g : FundamentalGroup X x) := hp.monodromy g.toPath e

/-- top.coverings.fibre-action.proof. The quotient endpoint is the lifted endpoint. -/
theorem endpoint (e : Fiber p x) (γ : Path x x) :
    (follow hp e (fromPath (.mk γ))).val =
      hp.liftPath γ.toContinuousMap e (γ.source.trans e.property.symm) 1 := rfl

/-- top.coverings.fibre-action.proof. The prose product gh is h * g in Mathlib. -/
theorem action (e : Fiber p x) (g h : FundamentalGroup X x) :
    follow hp (follow hp e g) h = follow hp e (h * g) ∧ follow hp e 1 = e := by
  constructor
  · obtain ⟨⟨γ⟩⟩ := g
    obtain ⟨⟨δ⟩⟩ := h
    apply Eq.symm
    exact Subtype.ext (congr($(hp.liftPath_trans e.property.symm γ δ) 1).trans (Path.target _))
  · exact Subtype.ext congr($(hp.liftPath_const e.property.symm) 1)

abbrev proj : C(E,X) := ⟨p,hp.continuous⟩

/-- top.coverings.fibre-action.proof. A loop in the kernel lifts a null homotopy. -/
theorem injective (e : E) : Function.Injective (FundamentalGroup.map (proj hp) e) := by
  apply (injective_iff_map_eq_one _).2
  rintro ⟨⟨α⟩⟩ h
  rw [End.ext_iff] at h
  change Path.Homotopic.Quotient.mk (α.map hp.continuous) =
    Path.Homotopic.Quotient.mk ((Path.refl e).map hp.continuous) at h
  have hh := Path.Homotopic.Quotient.eq.mp h
  apply End.ext
  change Path.Homotopic.Quotient.mk α = Path.Homotopic.Quotient.mk (Path.refl e)
  apply Path.Homotopic.Quotient.eq.mpr
  exact (hp.homotopicRel_iff_comp (f₀ := α.toContinuousMap) (f₁ := (Path.refl e).toContinuousMap)
    (S := {0,1}) ⟨0,.inl rfl,α.source⟩).mpr hh

/-- top.coverings.fibre-action.proof. A fixed endpoint gives the required loop upstairs. -/
theorem fixed (e : E) (g : FundamentalGroup X (p e)) :
    follow hp ⟨e,rfl⟩ g = ⟨e,rfl⟩ ↔ g ∈ (FundamentalGroup.map (proj hp) e).range := by
  constructor
  · obtain ⟨⟨γ⟩⟩ := g
    intro h
    let α : Path e e := ⟨hp.liftPath γ.toContinuousMap e γ.source,hp.liftPath_zero ..,congrArg Subtype.val h⟩
    refine ⟨fromPath (.mk α), ?_⟩
    change fromPath (.mk (α.map hp.continuous)) = fromPath (.mk γ)
    have hα : α.map hp.continuous = γ := by
      ext1
      exact hp.liftPath_lifts γ.toContinuousMap e γ.source
    rw [hα]
  · rintro ⟨a,rfl⟩
    exact hp.monodromy_map a.toPath

/-- top.coverings.fibre-action.proof. Project a joining path. -/
theorem transitive [PathConnectedSpace E] (e d : Fiber p x) :
    ∃ g, follow hp e g = d := by
  let α := somePath e.val d.val
  let γ : Path x x := (α.map hp.continuous).cast e.property.symm d.property.symm
  refine ⟨fromPath (.mk γ),Subtype.ext ?_⟩
  exact (hp.monodromy_eq_apply_one (γ := γ) (e := e) (Γ := α.toContinuousMap)
    rfl α.source).trans α.target

/-- top.coverings.fibre-action.proof. Cosets as a type, including infinite index. -/
theorem cosets [PathConnectedSpace E] (e : E) :
    Nonempty (Fiber p (p e) ≃ FundamentalGroup X (p e) ⧸
      (FundamentalGroup.map (proj hp) e).range) ∧
    Nat.card (Fiber p (p e)) = (FundamentalGroup.map (proj hp) e).range.index := by
  let G := FundamentalGroup X (p e)
  let a : Fiber p (p e) := ⟨e,rfl⟩
  let _ : MulAction G (Fiber p (p e)) :=
    { smul := fun g d => follow hp d g
      one_smul := fun d => (action hp d 1 1).2
      mul_smul := fun g h d => (action hp d h g).1.symm }
  have hs : MulAction.stabilizer G a = (FundamentalGroup.map (proj hp) e).range :=
    SetLike.ext fun g => fixed hp e g
  have ho : MulAction.orbit G a = univ := eq_univ_iff_forall.mpr fun d => transitive hp a d
  have eqv := MulAction.orbitEquivQuotientStabilizer G a
  rw [hs,ho] at eqv
  let b := (Equiv.Set.univ _).symm.trans eqv
  exact ⟨⟨b⟩,Nat.card_congr b⟩
end
end Arche.Lessons.Coverings.FibreAction
