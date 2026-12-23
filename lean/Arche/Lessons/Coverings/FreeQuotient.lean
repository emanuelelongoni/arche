import Mathlib

namespace Arche.Lessons.Coverings.FreeQuotient
open Set Topology FundamentalGroup PathConnectedSpace MulOpposite
noncomputable section
variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [Group G] [MulAction G E] {q : E → X} (h : IsQuotientCoveringMap q G)
include h

/-- top.coverings.free-quotient.proof (a). Construct sheets on each orbit chart. -/
theorem covering : IsCoveringMap q := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let := h.toContinuousConstSMul
  intro x
  obtain ⟨e,rfl⟩ := h.surjective x
  obtain ⟨W,hw,sep⟩ := h.disjoint e
  let V := interior W
  have he : e ∈ V := mem_interior_iff_mem_nhds.mpr hw
  have dis (g : G) (hg : ((g • ·) '' V ∩ V).Nonempty) : g = 1 :=
    sep g (hg.mono (inter_subset_inter (image_mono interior_subset) interior_subset))
  have sat (U : Set E) : q ⁻¹' (q '' U) = ⋃ g : G, (g • ·) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z,hz,eq⟩
      obtain ⟨g,rfl⟩ := h.apply_eq_iff_mem_orbit.mp eq
      exact mem_iUnion.mpr ⟨g,hz⟩
    · intro hy
      obtain ⟨g,hg⟩ := mem_iUnion.mp hy
      exact ⟨_,hg,h.map_smul g⟩
  have opn : IsOpenMap q := by
    intro U hu
    rw [← h.isOpen_preimage, sat]
    exact isOpen_iUnion fun g => hu.preimage (continuous_const_smul g)
  have openU := opn V isOpen_interior
  have unique (g k : G) (y : E) (a : g • y ∈ V) (b : k • y ∈ V) : g = k :=
    mul_inv_eq_one.mp (dis (g*k⁻¹) ⟨_,⟨_,b,by simp [mul_smul]⟩,a⟩)
  have inj (g : G) : InjOn q ((g • ·) ⁻¹' V) := by
    intro y hy z hz eq
    obtain ⟨k,rfl⟩ := h.apply_eq_iff_mem_orbit.mp eq
    have := unique (g*k) g z (by rw [mul_smul]; exact hy) hz
    simp [mul_eq_left.mp this]
  have onto (g : G) : SurjOn q ((g • ·) ⁻¹' V) (q '' V) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨g⁻¹ • y,by simpa using hy,h.map_smul _⟩
  let : Nonempty (X → E) := ⟨Function.surjInv h.surjective⟩
  let t := IsOpen.trivializationDiscrete (f := q) (fun g : G => (g • ·) ⁻¹' V) (q '' V)
    openU (fun g U sub => ⟨fun ho => (ho.preimage h.continuous).inter
      (isOpen_interior.preimage (continuous_const_smul g)), fun ho => by
        convert opn _ ho using 1
        ext x
        constructor
        · intro hx
          obtain ⟨y,hy,rfl⟩ := onto g (sub hx)
          exact ⟨y,⟨hx,hy⟩,rfl⟩
        · rintro ⟨y,⟨hy,_⟩,rfl⟩
          exact hy⟩)
    inj onto (fun {g k} ne => disjoint_left.mpr fun y a b => ne (unique g k y a b))
    (sat V).subset
  exact (IsEvenlyCovered.of_trivialization (t := t) (show q e ∈ t.baseSet from
    ⟨e,he,rfl⟩)).to_isEvenlyCovered_preimage

/-- top.coverings.free-quotient.proof (b). Opposite multiplication reads paths in travel order. -/
theorem endpointIso [SimplyConnectedSpace E] (e : E) :
    ∃ φ : (FundamentalGroup X (q e))ᵐᵒᵖ ≃* G, ∀ γ : FundamentalGroup X (q e),
      ((covering h).monodromy γ.toPath ⟨e,rfl⟩).val = φ (op γ) • e := by
  let c := covering h
  let a : ↥(q ⁻¹' {q e}) := ⟨e,rfl⟩
  let endpt (γ : FundamentalGroup X (q e)) := c.monodromy γ.toPath a
  let f (γ : FundamentalGroup X (q e)) := h.fiberEquivGroup a (endpt γ)
  have spec (γ) : (endpt γ).val = f γ • e := (h.fiberEquivGroup_smul_self a).symm
  have prod (γ δ : FundamentalGroup X (q e)) : f (δ * γ) = f γ * f δ := by
    apply (h.fiberEquivGroup_eq_iff a _ _).mpr
    change (c.monodromy (γ.toPath.trans δ.toPath) a).val = _
    rw [c.monodromy_trans_apply, mul_smul, ← spec δ]
    have eq : endpt γ = h.toPermFiber _ (f γ) a := Subtype.ext (spec γ)
    change (c.monodromy δ.toPath (endpt γ)).val = _
    rw [eq, h.monodromy_toPermFiber]
    rfl
  let φ : (FundamentalGroup X (q e))ᵐᵒᵖ →* G :=
    { toFun := fun γ => f γ.unop
      map_one' := by
        change h.fiberEquivGroup a (c.monodromy (.refl _) a) = _
        rw [c.monodromy_refl]
        exact h.fiberEquivGroup_self a
      map_mul' := fun γ δ => prod γ.unop δ.unop }
  have sur : Function.Surjective φ := by
    intro g
    let α := somePath e (g • e)
    let γ := (α.map c.continuous).cast rfl (h.map_smul g).symm
    refine ⟨op (fromPath (.mk γ)), (h.fiberEquivGroup_eq_iff a _ g).mpr ?_⟩
    exact (c.monodromy_eq_apply_one (γ := γ) (e := a) (Γ := α.toContinuousMap)
      rfl α.source).trans α.target
  have inj : Function.Injective φ := by
    apply (injective_iff_map_eq_one φ).mpr
    rintro ⟨⟨⟨γ⟩⟩⟩ hg
    have he := (h.fiberEquivGroup_eq_iff a (endpt (fromPath (.mk γ))) 1).mp hg
    rw [one_smul] at he
    let α : Path e e := ⟨c.liftPath γ.toContinuousMap e γ.source,c.liftPath_zero ..,he⟩
    have eq : α.map c.continuous = γ := by
      ext1
      exact c.liftPath_lifts γ.toContinuousMap e γ.source
    have hn := congrArg (FundamentalGroup.map ⟨q,c.continuous⟩ e)
      (Subsingleton.elim (fromPath (.mk α)) 1)
    rw [map_one] at hn
    change fromPath (.mk (α.map c.continuous)) = 1 at hn
    rw [eq] at hn
    exact congrArg op hn
  exact ⟨MulEquiv.ofBijective φ ⟨inj,sur⟩,spec⟩
end
end Arche.Lessons.Coverings.FreeQuotient
