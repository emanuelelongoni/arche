import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Target
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Regular
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Station

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Canonical
open Atlas Topology Set FiniteOrbit Station
open Arche.Lessons.Linear SU2CoversSO3
noncomputable section

section
variable {G X : Type} [Group G] [TopologicalSpace X] (a : G → X ≃ₜ X)

structure Laws : Prop where
  unit : ∀ x, a 1 x = x
  mul : ∀ g h x, a (g*h) x = a g (a h x)

def rel (h : Laws a) : Setoid X where
  r x y := ∃ g, a g x = y
  iseqv := by
    refine ⟨fun x => ⟨1,h.unit x⟩,?_,?_⟩
    · rintro x y ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [← h.mul,inv_mul_cancel,h.unit]⟩
    · rintro x y z ⟨g,rfl⟩ ⟨k,rfl⟩
      exact ⟨k*g,h.mul _ _ _⟩

lemma sep [Finite G] [T2Space X] (h : Laws a) : T2Space (Quotient (rel a h)) := by
  let q := Quotient.mk (rel a h)
  have qt : IsQuotientMap q := isQuotientMap_quotient_mk'
  have eq (x y) : q x = q y ↔ ∃ g, a g x = y := Quotient.eq
  have op : IsOpenMap q := by
    intro U hu
    rw [← qt.isOpen_preimage]
    have e : q ⁻¹' (q '' U) = ⋃ g, a g '' U := by
      ext x
      simp only [mem_preimage,mem_image,mem_iUnion,eq]
      aesop
    rw [e]
    exact isOpen_iUnion fun g => (a g).isOpenMap _ hu
  have prod := (op.prodMap op).isQuotientMap (qt.continuous.prodMap qt.continuous)
    (qt.surjective.prodMap qt.surjective)
  rw [t2_iff_isClosed_diagonal,← prod.isClosed_preimage]
  have e : Prod.map q q ⁻¹' diagonal _ = ⋃ g, {p : X × X | a g p.1 = p.2} := by
    ext p
    rw [mem_iUnion]; exact eq _ _
  rw [e]
  exact isClosed_iUnion_of_finite fun g => isClosed_eq ((a g).continuous.comp continuous_fst) continuous_snd
end

lemma compact {B Y : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace Y]
    {G : Type} (O : Orbit G B Y) : LocallyCompactSpace B := by
  have : WeaklyLocallyCompactSpace L := by
    constructor
    intro z
    obtain ⟨u,hu,p,rfl⟩ : ∃ u, Frame.Chart u ∧ ∃ p, u p = z := by
      rcases Frame.cover z with h|h
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,h⟩
    obtain ⟨K,hk,mem⟩ := exists_compact_mem_nhds p
    exact ⟨_,hk.image hu.openEmbedding.continuous,hu.openEmbedding.isOpenMap.image_mem_nhds mem⟩
  have : WeaklyLocallyCompactSpace B :=
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap O.openMap O.top).weaklyLocallyCompactSpace
  infer_instance

variable (G : Subgroup Q)
def a (g : G) := Frame.changeBasis (rot g.val)
def b (g : G) := Target.change (rot g.val)

lemma rotUnit (x : Frame.V) : rot 1 x = x := by
  change (psi 1).mulVec x = x
  rw [psi_one,Matrix.one_mulVec]

lemma rotMul (g h : Q) (x : Frame.V) : rot (g*h) x = rot g (rot h x) := by
  change (psi (g.val*h.val)).mulVec x = (psi g.val).mulVec ((psi h.val).mulVec x)
  rw [psi_mul,Matrix.mulVec_mulVec]

lemma lawsA : Laws (a G) := by
  constructor
  · intro x
    obtain ⟨w,u,hu,rfl⟩ := Frame.all_make x
    rw [a, Frame.changeBasis_make _ _ _ hu,Subgroup.coe_one,rotUnit]
  · intro g h x
    obtain ⟨w,u,hu,rfl⟩ := Frame.all_make x
    unfold a
    rw [Frame.changeBasis_make _ _ _ hu, Frame.changeBasis_make _ _ _ hu,
        Frame.changeBasis_make _ _ _ ((map_ne_zero_iff _ (rot h.val).injective).mpr hu),
        Subgroup.coe_mul,rotMul]

lemma lawsB : Laws (b G) := by
  constructor
  · intro x
    obtain ⟨p,rfl⟩ := Cyclic.onto 2 (by decide) x
    rw [b,Target.change_project,Subgroup.coe_one,rotUnit]
    rfl
  · intro g h x
    obtain ⟨p,rfl⟩ := Cyclic.onto 2 (by decide) x
    unfold b
    rw [Target.change_project,Target.change_project,Target.change_project,
      Target.vec_eta,Subgroup.coe_mul,rotMul]

abbrev Base := Quotient (rel _ (lawsA G))
abbrev Space := Quotient (rel _ (lawsB G))

def orbit : Orbit G (Base G) (Space G) where
  ρ := Quotient.mk _
  σ := Quotient.mk _
  a := a G
  b := b G
  top := isQuotientMap_quotient_mk'
  target := isQuotientMap_quotient_mk'
  orbit _ _ := Quotient.eq
  orbits _ _ := Quotient.eq
  commute g := Target.commute (rot g.val)
  zero_fixed g := Target.zero_fixed (rot g.val)

instance [Finite G] : T2Space (Base G) := sep _ (lawsA G)
instance [Finite G] : T2Space (Space G) := sep _ (lawsB G)
instance [Finite G] : LocallyCompactSpace (Base G) := compact (orbit G)

def π (p : P) : Space G := (orbit G).σ (Cyclic.project 2 p)

lemma quotient : IsQuotientMap (π G) :=
  (orbit G).target.comp ((Cyclic.proper 2 (by decide)).isClosedMap.isQuotientMap
    (Cyclic.project 2).continuous (Cyclic.onto 2 (by decide)))

lemma fibres (minus : (-1 : Q) ∈ G) (p q : P) :
    π G p = π G q ↔ ∃ g : G, rot g.val ![p.1,p.2] = ![q.1,q.2] := by
  rw [π,π,(orbit G).orbits]
  constructor
  · rintro ⟨g,hg⟩
    change Target.change _ _ = _ at hg
    rw [Target.change_project,← Cyclic.fibres 2 (by decide)] at hg
    obtain ⟨i,hi,e⟩ := hg
    interval_cases i
    · refine ⟨g,?_⟩
      rw [e]
      simp [Target.vec_eta]
    have neg : Cyclic.eta 2 = -1 := by
      unfold Cyclic.eta
      push_cast
      rw [show (2:ℂ)*Real.pi*Complex.I / 2 = Real.pi*Complex.I by ring,Complex.exp_pi_mul_I]
    refine ⟨⟨-1,minus⟩*g,?_⟩
    rw [e,Subgroup.coe_mul,rotMul]
    change (psi (-1)).mulVec _ = _
    simp only [map_neg,psi_one,Matrix.neg_mulVec,Matrix.one_mulVec,pow_one,neg,
      inv_neg,inv_one,neg_one_mul]
    funext j
    fin_cases j <;> rfl
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    change Target.change (rot g.val) _ = _
    rw [Target.change_project,hg]
    rfl

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Canonical
