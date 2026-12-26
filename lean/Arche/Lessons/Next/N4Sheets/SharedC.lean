import Arche.Lessons.Coverings.Classification
import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Coverings.FreeQuotient

/-!
The coverings of an orbit space `X = E/G`, for a simply connected `E` and a group `G` that moves small
neighbourhoods off themselves. For a subgroup `Λ` of `G` the space `E/Λ` lies over `X` with one sheet for
each coset of `Λ`, and the loops that stay closed are those of `Λ`. So the path connected coverings with
`n ≥ 1` sheets are, up to isomorphism, the `E/Λ` with `Λ` of index `n`. Used for the torus and the Klein
bottle.
-/

namespace Arche.Lessons.Next.N4Sheets.SharedC
open Set Topology MulOpposite
open Arche.Lessons.Coverings

universe u

/-- A covering with path connected space above and `n` sheets: every fibre has `n` points. -/
structure Sheeted {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) (n : ℕ) :
    Prop where
  cover : IsCoveringMap p
  conn : PathConnectedSpace E
  count : ∀ x, Nat.card ↥(p ⁻¹' {x}) = n

/-- Isomorphic coverings of one space. -/
def Iso {E D X : Type*} [TopologicalSpace E] [TopologicalSpace D] (p : E → X) (r : D → X) : Prop :=
  ∃ F : E ≃ₜ D, r ∘ F = p

section Iso
variable {E D C X : Type*} [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace C]
  [TopologicalSpace X]
omit [TopologicalSpace X] in
lemma Iso.symm {p : E → X} {r : D → X} : Iso p r → Iso r p := by
  rintro ⟨F, rfl⟩
  exact ⟨F.symm, by ext; simp⟩
omit [TopologicalSpace X] in
lemma Iso.trans {p : E → X} {r : D → X} {s : C → X} : Iso p r → Iso r s → Iso p s := by
  rintro ⟨F, rfl⟩ ⟨K, rfl⟩
  exact ⟨F.trans K, rfl⟩
lemma Sheeted.of_iso {p : E → X} {r : D → X} {n : ℕ} (h : Sheeted r n) : Iso p r → Sheeted p n := by
  rintro ⟨F, rfl⟩
  have := h.conn
  refine ⟨h.cover.comp_homeomorph F, F.symm.surjective.pathConnectedSpace F.symm.continuous,
    fun x => ?_⟩
  rw [← h.count x]
  exact Nat.card_congr (F.toEquiv.subtypeEquiv fun _ => Iff.rfl)
end Iso

section Orbits
variable {E : Type*} {X : Type u} {G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G]
  [MulAction G E] {q : E → X} (h : IsQuotientCoveringMap q G) (Λ : Subgroup G)

/-- The space `E/Λ`. -/
abbrev Orb (E : Type*) [MulAction G E] (Λ : Subgroup G) := Quotient (MulAction.orbitRel Λ E)

omit [TopologicalSpace E] in
lemma mk_eq (a b : E) : (⟦a⟧ : Orb E Λ) = ⟦b⟧ ↔ ∃ g ∈ Λ, g • b = a :=
  Quotient.eq.trans ⟨fun ⟨g, e⟩ => ⟨g, g.2, e⟩, fun ⟨g, m, e⟩ => ⟨⟨g, m⟩, e⟩⟩

/-- The map `E/Λ → E/G`. -/
def down : Orb E Λ → X := Quotient.lift q (by
  rintro _ b ⟨g, rfl⟩
  exact h.map_smul g.1)

lemma down_mk (a : E) : down h Λ ⟦a⟧ = q a := rfl

/-- Over the image of a small `V` lie the images of the sets `gV`, one for each coset. -/
theorem cover : IsCoveringMap (down h Λ) := by
  have := h.toContinuousConstSMul
  have : ContinuousConstSMul Λ E := ⟨fun g => continuous_const_smul g.1⟩
  have opq := h.isCoveringMap.isOpenMap
  have opm : IsOpenMap (Quotient.mk (MulAction.orbitRel Λ E)) := isOpenMap_quotient_mk'_mul
  have opd : IsOpenMap (down h Λ) := by
    intro S o
    have : down h Λ '' S = q '' (Quotient.mk _ ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨⟨a⟩, m, rfl⟩; exact ⟨a, m, rfl⟩
      · rintro ⟨a, m, rfl⟩; exact ⟨_, m, rfl⟩
    rw [this]
    exact opq _ (o.preimage continuous_quotient_mk')
  intro x
  obtain ⟨e, rfl⟩ := h.surjective x
  obtain ⟨W, hw, sep⟩ := h.disjoint e
  let V := interior W
  have he : e ∈ V := mem_interior_iff_mem_nhds.mpr hw
  have one {g : G} {a : E} (ha : a ∈ V) (hb : g • a ∈ V) : g = 1 :=
    sep g ⟨_, ⟨a, interior_subset ha, rfl⟩, interior_subset hb⟩
  let sheet (g : G) : Set (Orb E Λ) := Quotient.mk _ '' ((g • ·) '' V)
  refine Classification.partitionCover (U := q '' V) (h.continuous.quotient_lift _) opd
    (opq _ isOpen_interior) ⟨e, he, rfl⟩ (range sheet) ⟨_, 1, rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact opm _ (isOpenMap_smul g _ isOpen_interior)
  · rintro _ ⟨g, rfl⟩ _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ eq
    have eq : q (g • a) = q (g • b) := eq
    rw [h.map_smul, h.map_smul] at eq
    obtain ⟨k, rfl⟩ := h.apply_eq_iff_mem_orbit.mp eq
    obtain rfl := one hb ha
    simp
  · rintro _ ⟨g, rfl⟩ _ ⟨a, ha, rfl⟩
    exact ⟨⟦g • a⟧, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h.map_smul g⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩ _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, eq⟩
    obtain ⟨l, hl, eq⟩ := (mk_eq Λ _ _).mp eq
    have : l * g = k := by
      have : (k⁻¹ * (l * g)) • a = b := by
        rw [mul_smul, mul_smul]; exact inv_smul_eq_iff.mpr eq
      exact (inv_mul_eq_one.mp (one ha (this ▸ hb))).symm
    subst this
    ext y
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (mk_eq Λ _ _).mpr ⟨l, hl, (mul_smul ..).symm⟩⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, ((mk_eq Λ _ _).mpr ⟨l, hl, (mul_smul ..).symm⟩).symm⟩
  · rintro ⟨a⟩ ⟨b, hb, eq⟩
    obtain ⟨g, rfl⟩ := h.apply_eq_iff_mem_orbit.mp eq.symm
    exact ⟨_, ⟨g, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

include h in
/-- `E → E/Λ` is a covering of the same kind, for the group `Λ`. -/
theorem restrict : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Λ E)) Λ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := h.toContinuousConstSMul.continuous_const_smul g.1
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint a := by
    obtain ⟨U, hU, sep⟩ := h.disjoint a
    exact ⟨U, hU, fun g hg => Subtype.ext (sep g.1 hg)⟩

/-- The class of `e` as a point over `q e`. -/
def base (e : E) : Classification.Fiber (down h Λ) (q e) := ⟨⟦e⟧, rfl⟩

lemma index_op {K : Type*} [Group K] (H : Subgroup K) : H.op.index = H.index := by
  rw [← Subgroup.index_comap_of_surjective H.op (f := (MulEquiv.inv' K).toMonoidHom)
    (MulEquiv.inv' K).surjective]
  congr 1
  ext g
  simp [Subgroup.mem_op]

variable [SimplyConnectedSpace E]

omit [SimplyConnectedSpace E] in
/-- The loop that belongs to `g` ends, from the class of `e`, at the class of `g • e`. So it is closed
exactly for `g ∈ Λ`. -/
theorem closed (e : E) (φ : (FundamentalGroup X (q e))ᵐᵒᵖ ≃* G)
    (hφ : ∀ γ : FundamentalGroup X (q e),
      ((FreeQuotient.covering h).monodromy γ.toPath ⟨e, rfl⟩).val = φ (op γ) • e)
    (γ : FundamentalGroup X (q e)) :
    γ ∈ Classification.induced (cover h Λ) (base h Λ e) ↔ φ (op γ) ∈ Λ := by
  rw [Classification.fixed]
  have ends : ((cover h Λ).monodromyPerm (q e) γ (base h Λ e)).val = ⟦φ (op γ) • e⟧ := by
    rw [← hφ]
    obtain ⟨⟨γ⟩⟩ := γ
    let c := FreeQuotient.covering h
    let α := c.liftPath γ.toContinuousMap e γ.source
    refine (cover h Λ).monodromy_eq_apply_one (γ := γ) (e := base h Λ e)
      (Γ := ⟨fun t => ⟦α t⟧, continuous_quotient_mk'.comp α.continuous⟩) ?_ ?_
    · exact c.liftPath_lifts γ.toContinuousMap e γ.source
    · exact congrArg _ (c.liftPath_zero ..)
  have free := h.isCancelSMul
  rw [Subtype.ext_iff, ends]
  refine (mk_eq Λ _ _).trans ?_
  constructor
  · rintro ⟨g, hg, eq⟩
    exact IsCancelSMul.right_cancel _ _ e eq ▸ hg
  · exact fun m => ⟨_, m, rfl⟩

/-- The number of sheets is the index of the subgroup. -/
lemma card_fibre {D : Type*} [TopologicalSpace D] [PathConnectedSpace D] {r : D → X}
    (hr : IsCoveringMap r) {x : X} (d : Classification.Fiber r x) :
    Nat.card (Classification.Fiber r x) = (Classification.induced hr d).index := by
  obtain ⟨d, rfl⟩ := d
  refine (FibreAction.cosets hr d).2.trans (congrArg Subgroup.index ?_)
  ext g
  rw [Classification.fixed]
  exact (FibreAction.fixed hr d g).symm

/-- `E/Λ` as a covering, with the index of `Λ` as number of sheets. -/
theorem sheeted : Sheeted (down h Λ) Λ.index := by
  have conn : PathConnectedSpace (Orb E Λ) :=
    Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  refine ⟨cover h Λ, conn, fun x => ?_⟩
  obtain ⟨e, rfl⟩ := h.surjective x
  obtain ⟨φ, hφ⟩ := FreeQuotient.endpointIso h e
  have : (Classification.induced (cover h Λ) (base h Λ e)).op = Λ.comap φ.toMonoidHom := by
    ext γ
    exact closed h Λ e φ hφ γ.unop
  refine (card_fibre (cover h Λ) (base h Λ e)).trans ?_
  rw [← index_op, this, Subgroup.index_comap_of_surjective _ φ.surjective]

variable [LocallyPathConnectedSpace X]

/-- Every path connected covering with `n ≥ 1` sheets is some `E/Λ`, with `Λ` of index `n`. -/
theorem every {D : Type*} [TopologicalSpace D] {r : D → X} {n : ℕ} (hn : n ≠ 0)
    (hr : Sheeted r n) : ∃ Λ : Subgroup G, Λ.index = n ∧ Iso r (down h Λ) := by
  have := hr.conn
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨φ, hφ⟩ := FreeQuotient.endpointIso h e
  obtain ⟨d⟩ : Nonempty (Classification.Fiber r (q e)) :=
    (Nat.card_ne_zero.mp ((hr.count (q e)).trans_ne hn)).1
  let H := Classification.induced hr.cover d
  let Λ : Subgroup G := H.op.comap φ.symm.toMonoidHom
  have := (sheeted h Λ).conn
  refine ⟨Λ, ?_, (Classification.classify hr.cover (cover h Λ) d (base h Λ e)).mpr
    ⟨1, fun k => ?_⟩⟩
  · rw [Subgroup.index_comap_of_surjective _ φ.symm.surjective, index_op,
      ← card_fibre hr.cover d]
    exact hr.count _
  · rw [closed h Λ e φ hφ]
    simp [Λ, H, Subgroup.mem_op]

/-- For normal subgroups different subgroups give coverings that are not isomorphic. -/
theorem same (Λ' : Subgroup G) [Λ'.Normal] : Iso (down h Λ) (down h Λ') ↔ Λ = Λ' := by
  refine ⟨fun iso => ?_, fun e => e ▸ ⟨.refl _, rfl⟩⟩
  have := (sheeted h Λ).conn
  have := (sheeted h Λ').conn
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨φ, hφ⟩ := FreeQuotient.endpointIso h e
  obtain ⟨g, hg⟩ := (Classification.classify (cover h Λ) (cover h Λ') (base h Λ e) (base h Λ' e)).mp iso
  ext k
  obtain ⟨⟨k⟩, rfl⟩ := φ.surjective k
  have := hg k
  rw [closed h Λ e φ hφ, closed h Λ' e φ hφ] at this
  refine this.trans ?_
  have e : φ (op (g⁻¹ * k * g)) = φ (op g) * φ (op k) * (φ (op g))⁻¹ := by
    simp [mul_assoc]
  rw [e]
  exact (‹Λ'.Normal›.mem_comm_iff.trans (by rw [inv_mul_cancel_left]; rfl))

omit [LocallyPathConnectedSpace X] in
/-- The group of `E/G` is `G`. -/
theorem group (h : IsQuotientCoveringMap q G) (x : X) : Nonempty (FundamentalGroup X x ≃* G) := by
  obtain ⟨e, rfl⟩ := h.surjective x
  obtain ⟨φ, -⟩ := FreeQuotient.endpointIso h e
  exact ⟨(MulEquiv.inv' _).trans φ⟩

end Orbits

/-- If every element except the identity moves every point by at least `1`, then every ball of radius
`1/3` is moved off itself, and the map to the orbits is a covering. -/
theorem moved {E X G : Type*} [PseudoMetricSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
    {q : E → X} (hq : IsQuotientMap q) (hc : ContinuousConstSMul G E)
    (orb : ∀ {a b}, q a = q b ↔ a ∈ MulAction.orbit G b)
    (far : ∀ g : G, g ≠ 1 → ∀ a : E, 1 ≤ dist (g • a) a) : IsQuotientCoveringMap q G where
  toIsQuotientMap := hq
  toContinuousConstSMul := hc
  apply_eq_iff_mem_orbit := orb
  disjoint e := by
    refine ⟨Metric.ball e (1 / 3), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
    rintro g ⟨_, ⟨a, ha, rfl⟩, hb⟩
    by_contra hg
    have := far g hg a
    have := dist_triangle_right (g • a) a e
    rw [Metric.mem_ball] at ha hb
    dsimp only at hb
    linarith

/-- Two quotients of one space with the same fibres are homeomorphic. -/
theorem glue {E Y Z : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : E → Y} {g : E → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (same : ∀ a b, f a = f b ↔ g a = g b) : ∃ F : Y ≃ₜ Z, ∀ a, F (f a) = g a := by
  let s := Function.surjInv hf.surjective
  let t := Function.surjInv hg.surjective
  have hs (a) : g (s (f a)) = g a := (same _ _).mp (Function.surjInv_eq hf.surjective _)
  have ht (a) : f (t (g a)) = f a := (same _ _).mpr (Function.surjInv_eq hg.surjective _)
  refine ⟨⟨⟨g ∘ s, f ∘ t, ?_, ?_⟩, ?_, ?_⟩, hs⟩
  · intro y
    obtain ⟨a, rfl⟩ := hf.surjective y
    exact (congrArg (f ∘ t) (hs a)).trans (ht a)
  · intro z
    obtain ⟨a, rfl⟩ := hg.surjective z
    exact (congrArg (g ∘ s) (ht a)).trans (hs a)
  · exact hf.continuous_iff.mpr (hg.continuous.congr fun a => (hs a).symm)
  · exact hg.continuous_iff.mpr (hf.continuous.congr fun a => (ht a).symm)

end Arche.Lessons.Next.N4Sheets.SharedC
