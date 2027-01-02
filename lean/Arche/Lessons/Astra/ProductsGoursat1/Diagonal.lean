import Arche.Lessons.Products.Goursat

namespace Arche.Lessons.Astra.ProductsGoursat1.Diagonal

open Arche.Lessons.Products.Goursat

abbrev Normals (G : Type*) [Group G] := {N : Subgroup G // N.Normal}
abbrev Over (G : Type*) [Group G] := {L : Subgroup (G × G) // goursatDiagonal ≤ L}

variable {G : Type*} [Group G]

/-- An order isomorphism specifies both directions of inclusion preservation.
The two membership tests identify its maps, including the choice of axis. -/
def Correspondence (G : Type*) [Group G] : Prop :=
  ∃ e : Normals G ≃o Over G,
    (∀ N : Normals G, ∀ g h : G, (g,h) ∈ (e N).val ↔ g⁻¹ * h ∈ N.val) ∧
    (∀ N : Normals G, let _ := N.property
      ∀ g h : G, (g,h) ∈ (e N).val ↔ QuotientGroup.mk' N.val g = QuotientGroup.mk' N.val h) ∧
    ∀ L : Over G, ∀ h : G, h ∈ (e.symm L).val ↔ (1,h) ∈ L.val

theorem shear (G : Type*) [Group G] :
    Correspondence G ∧ diagonalOvergroup (⊥ : Subgroup G) = goursatDiagonal ∧
    ((goursatDiagonal (G:=G)).Normal ↔ IsMulCommutative G) ∧
    (IsCoatom (goursatDiagonal (G:=G)) ↔ IsSimpleGroup G) := by
  refine ⟨?_,bottomDiagonalOvergroup,diagonalNormalExactlyAbelian,diagonalMaximalExactlySimple⟩
  let e : Normals G ≃o Over G := {
    toEquiv := diagonalOvergroupsByNormalSubgroups
    map_rel_iff' := by
      intro N M
      let _ := N.property
      let _ := M.property
      exact diagonalOvergroupInclusion N.val M.val }
  refine ⟨e,fun _ _ _ => Iff.rfl,?_,fun _ _ => Iff.rfl⟩
  intro N
  let _ := N.property
  exact diagonalOvergroupByCosets N.val

lemma full (L : Over G) : GoursatSubdirect L.val :=
  ⟨fun g => ⟨⟨(g,g),L.property rfl⟩,rfl⟩, fun g => ⟨⟨(g,g),L.property rfl⟩,rfl⟩⟩

-- Diagonal pairs give the same coset on the two sides. The quotient
-- isomorphism is injective, so these two kernels agree.
lemma axes (L : Over G) : ambientAxisA L.val = ambientAxisB L.val :=
  diagonalForcesEqualAmbientAxes L.val L.property

-- The Goursat data with identity quotient map give the fibre product
-- of two copies of the quotient projection.
def fibre (N : Normals G) : Over G :=
  let _ := N.property
  let q := QuotientGroup.mk' N.val
  ⟨goursatFibreProduct q q, fun _ h => congrArg q h⟩

lemma fibre_eq (N : Normals G) : let _ := N.property
    (fibre N).val = diagonalOvergroup N.val := by
  let _ := N.property
  exact SetLike.ext (fun x => (diagonalOvergroupByCosets N.val x.1 x.2).symm)

theorem goursat (G : Type*) [Group G] : Correspondence G := by
  let b : Over G → Normals G := fun L =>
    ⟨ambientAxisB L.val,ambientAxisB_normal_of_subdirect L.val (full L)⟩
  have left : Function.LeftInverse b fibre := by
    intro N
    let _ := N.property
    let q := QuotientGroup.mk' N.val
    exact Subtype.ext ((fibreProductAxisParts q q).2.1.trans (QuotientGroup.ker_mk' N.val))
  have right : Function.RightInverse b fibre := by
    intro L
    let a : Normals G := ⟨ambientAxisA L.val,ambientAxisA_normal_of_subdirect L.val (full L)⟩
    have same : a = b L := Subtype.ext (axes L)
    have h : (fibre a).val = L.val := by
      rw [same]
      exact (fibre_eq (b L)).trans (diagonalOvergroupByGoursatData L.val L.property).symm
    rw [← same]
    exact Subtype.ext h
  let e : Normals G ≃o Over G := {
    toEquiv := ⟨fibre,b,left,right⟩
    map_rel_iff' := by
      intro N M
      let _ := N.property
      let _ := M.property
      change (fibre N).val ≤ (fibre M).val ↔ N.val ≤ M.val
      rw [fibre_eq N,fibre_eq M,diagonalOvergroupInclusion] }
  refine ⟨e,?_,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  intro N g h
  let _ := N.property
  exact (diagonalOvergroupByCosets N.val g h).symm

end Arche.Lessons.Astra.ProductsGoursat1.Diagonal
