import Arche.Lessons.RiemannSurfaces.MonodromyStandard
import Arche.Lessons.RiemannSurfaces.Punctures
import Arche.Lessons.RiemannSurfaces.RiemannHurwitz

/-! Between ramified maps and coverings, used in step 2 of `geo.riemann-surfaces.monodromy.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyRestrict
noncomputable section
open Set Topology Filter Metric Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesUnique Arche.Lessons.RiemannSurfaces.PuncturesChart
  Arche.Lessons.Coverings.Classification RiemannHurwitzCount RiemannHurwitz MonodromyTwo
  Arche.Lessons.RiemannSurfaces.Canonical
open scoped Manifold ContDiff unitInterval
set_option linter.unusedSectionVars false

section Surface
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

instance infinite_surface : Infinite X := by
  obtain ⟨p⟩ : Nonempty X := inferInstance
  have := punctured p
  by_contra h
  have := not_infinite_iff_finite.mp h
  have fin : ({p}ᶜ : Set X).Finite := toFinite _
  have : ({p} : Set X) ∈ 𝓝 p := by
    have := fin.isClosed.isOpen_compl.mem_nhds (x := p) (by simp)
    rwa [compl_compl] at this
  obtain ⟨y, h1, h2⟩ := (punctured p).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds this) self_mem_nhdsWithin)
  exact h2 h1

/-- A connected surface stays connected without finitely many points. -/
lemma complement_connected {F : Set X} (hF : F.Finite) : ConnectedSpace ↥Fᶜ := by
  have ne : Nonempty ↥Fᶜ := hF.infinite_compl.nonempty.to_subtype
  have oF := hF.isClosed.isOpen_compl
  have good (p : X) : ∃ M ∈ 𝓝 p, M \ {p} ⊆ Fᶜ ∧ IsPreconnected (M \ {p}) := by
    obtain ⟨M, h1, h2, h3⟩ := punctured_nhd p
      ((hF.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds (x := p) (by simp))
    exact ⟨M, h1, fun x hx hx' => h2 hx.1 ⟨hx', hx.2⟩, h3⟩
  choose M h1 h2 h3 using good
  suffices ∀ U V : Set X, IsOpen U → IsOpen V → Fᶜ ⊆ U ∪ V → Disjoint U V →
      (Fᶜ ∩ U).Nonempty → (Fᶜ ∩ V).Nonempty → False by
    refine isConnected_iff_connectedSpace.mp ⟨hF.infinite_compl.nonempty, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U V oU oV sub dis
    by_contra hn
    rw [not_or, not_subset, not_subset] at hn
    obtain ⟨⟨x, hx, hxU⟩, ⟨y, hy, hyV⟩⟩ := hn
    refine this (Fᶜ ∩ U) (Fᶜ ∩ V) (oF.inter oU) (oF.inter oV) (fun z hz => ?_) ?_
      ⟨y, hy, hy, (sub hy).resolve_right hyV⟩ ⟨x, hx, hx, (sub hx).resolve_left hxU⟩
    · exact (sub hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
    · rw [disjoint_iff_inter_eq_empty, ← dis]; ext z; simp; tauto
  intro U V oU oV sub dis ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  let W (U : Set X) : Set X := {p | M p \ {p} ⊆ U}
  have oW {U : Set X} (oU : IsOpen U) : IsOpen (W U ∪ U) := by
    rw [isOpen_iff_mem_nhds]
    rintro p (hp | hp)
    · filter_upwards [h1 p] with z hz
      by_cases e : z = p
      · exact .inl (e ▸ hp)
      · exact .inr (hp ⟨hz, e⟩)
    · exact mem_of_superset (oU.mem_nhds hp) subset_union_right
  have cover (p : X) : p ∈ W U ∨ p ∈ W V := by
    have := h3 p
    rw [isPreconnected_iff_subset_of_disjoint] at this
    exact this U V oU oV ((h2 p).trans sub) (by rw [dis.inter_eq, inter_empty])
  have nonempty (p : X) {N : Set X} (hN : N ∈ 𝓝 p) : ((M p \ {p}) ∩ N).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := (punctured p).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem (h1 p) hN)) self_mem_nhdsWithin)
    exact ⟨z, ⟨hz.1, hz'⟩, hz.2⟩
  have clash (p : X) : p ∈ W U ∪ U → p ∈ W V ∪ V → False := by
    rintro (h | h) (h' | h')
    · obtain ⟨z, hz, -⟩ := nonempty p univ_mem
      exact dis.le_bot ⟨h hz, h' hz⟩
    · obtain ⟨z, hz, hz'⟩ := nonempty p (oV.mem_nhds h')
      exact dis.le_bot ⟨h hz, hz'⟩
    · obtain ⟨z, hz, hz'⟩ := nonempty p (oU.mem_nhds h)
      exact dis.le_bot ⟨hz', h' hz⟩
    · exact dis.le_bot ⟨h, h'⟩
  obtain ⟨z, -, h, h'⟩ := (isPreconnected_univ (α := X)) (W U ∪ U) (W V ∪ V) (oW oU) (oW oV)
    (fun p _ => (cover p).imp .inl .inl) ⟨x, trivial, .inr hxU⟩ ⟨y, trivial, .inr hyV⟩
  exact clash z h h'

/-- A surface without finitely many points can be used in the classification of coverings. -/
lemma complement_local {S : Set X} (hS : S.Finite) :
    LocallyPathConnectedSpace ↥Sᶜ ∧ Semi ↥Sᶜ := by
  have oS := hS.isClosed.isOpen_compl
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ _
  refine ⟨oS.locallyPathConnectedSpace, fun y => ?_⟩
  obtain ⟨c, -, mc, -, tc, sc⟩ := unit_chart y.1 (oS.mem_nhds y.2)
  let U : Set ↥Sᶜ := Subtype.val ⁻¹' c.source
  have hU : IsSimplyConnected U := by
    let e : U ≃ₜ c.source :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, sc z.2⟩, z.2⟩
        left_inv := fun z => rfl
        right_inv := fun z => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : ContractibleSpace c.target := by
      rw [tc]; exact (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace U :=
      (e.trans c.toHomeomorphSourceTarget).contractibleSpace
    exact (inferInstance : SimplyConnectedSpace U)
  refine ⟨U, (c.open_source.preimage continuous_subtypeVal).mem_nhds mc, fun {z} γ hγ => ?_⟩
  have hz : z ∈ U := hγ ⟨0, γ.source⟩
  exact Path.Homotopic.Quotient.exact (Within.unique hU ⟨γ, fun t => hγ ⟨t, rfl⟩, rfl⟩
    ⟨.refl z, fun t => hz, rfl⟩)

end Surface

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {f : X → Y} {d : ℕ} {S : Set Y}

/-- A holomorphic map of degree `d` whose ramified points lie over `S`. -/
structure Ramified (S : Set Y) (d : ℕ) (f : X → Y) : Prop where
  holo : Holo f
  degree : IsDegree f d
  vals : ∀ p, 1 < ram f p → f p ∈ S

variable (hS : S.Finite) (h : Ramified S d f)
include hS h

lemma cov : IsCoveringMap (Sᶜ.restrictPreimage f) :=
  (off_finite h.holo (not_constant h.degree) h.degree hS h.vals).1

lemma filled : Filled (Sᶜ.restrictPreimage f) (Subtype.val : f ⁻¹' Sᶜ → X) f where
  emb := (hS.isClosed.isOpen_compl.preimage h.holo.continuous).isOpenEmbedding_subtypeVal
  cofinite := by
    rw [Subtype.range_val, ← preimage_compl, compl_compl]
    exact hS.preimage' fun y _ => (h.degree y).1
  holo := h.holo
  agrees _ := rfl

/-- The fibre of the covering is the fibre of the map. -/
def fibre (_ : Ramified S d f) (y : ↥Sᶜ) : Sᶜ.restrictPreimage f ⁻¹' {y} ≃ f ⁻¹' {y.1} where
  toFun e := ⟨e.1.1, congrArg Subtype.val e.2⟩
  invFun x := ⟨⟨x.1, by have : f x.1 = y.1 := x.2; rw [mem_preimage, this]; exact y.2⟩, Subtype.ext x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma fin_card (y : ↥Sᶜ) : Finite (Sᶜ.restrictPreimage f ⁻¹' {y}) ∧
    Nat.card (Sᶜ.restrictPreimage f ⁻¹' {y}) = d := by
  have := (h.degree y.1).1.to_subtype
  refine ⟨.of_equiv _ (fibre h y).symm, ?_⟩
  rw [Nat.card_congr (fibre h y), Nat.card_coe_set_eq]
  exact (off_finite h.holo (not_constant h.degree) h.degree hS h.vals).2 _ y.2

/-- The covering space is path connected. -/
lemma path_connected : PathConnectedSpace (f ⁻¹' Sᶜ) := by
  have : ConnectedSpace (f ⁻¹' Sᶜ) := by
    rw [preimage_compl]
    exact complement_connected (hS.preimage' fun y _ => (h.degree y).1)
  have := (complement_local hS).1
  have := localSpace (cov hS h)
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

end
end Arche.Lessons.RiemannSurfaces.MonodromyRestrict
