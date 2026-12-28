import Arche.Lessons.Catalogue.Actions.SolidEdges
import Arche.Lessons.Linear.RotationGroupsOfSolids
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-! The rotation groups of the five regular solids have twice as many elements as the solid has
edges; the axes of the dodecahedron and the rotations about them. -/

namespace Arche.Lessons.Catalogue.Actions.SolidRotationOrders

open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids SolidEdges
open Arche.Lessons.Zoo.IcosahedronRotations
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
attribute [local instance] vectorAction
attribute [local instance] cellAction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ
local notation "G" => (Rot ico)

/-- The centre of a face or of an edge: the mean of its vertices. -/
def centroid (s : Set V) : V := (s.ncard : ℝ)⁻¹ • ∑ᶠ x ∈ s, x

/-- Axes through the centres of opposite faces. An axis is recorded as the pair of these points. -/
def faceAxes (X : Set V) : Set (Set V) := (fun x => {x, -x}) '' (centroid '' faces X)
/-- Axes through opposite vertices. -/
def vertexAxes (X : Set V) : Set (Set V) := (fun x => {x, -x}) '' X
/-- Axes through the midpoints of opposite edges. -/
def edgeAxes (X : Set V) : Set (Set V) := (fun x => {x, -x}) '' (centroid '' edges X)

/-- The rotations in `K` that fix the axis pointwise. -/
def turnsAbout (K : Subgroup S) (a : Set V) : Subgroup S := K ⊓ fixingSubgroup S a

/-- The rotations of `K`, other than the identity, about one of the axes in `A`. -/
def turns (K : Subgroup S) (A : Set (Set V)) : Set S := {g | g ≠ 1 ∧ ∃ a ∈ A, g ∈ turnsAbout K a}

/-! ### Three families of points with stabilisers of prime order -/

theorem shellScale {P : Set V} {p : ℕ} (h : Shell P p) {k : ℝ} (hk : k ≠ 0) :
    Shell ((fun x => k • x) '' P) p := by
  have ne {x : V} (hx : x ∈ P) : k • x ≠ -(k • x) := by
    rw [← smul_neg]
    exact fun e => h.antipodal hx (smul_right_injective _ hk e)
  refine ⟨h.fin.image _, ?_, ?_, ?_, ?_, h.prime⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, h.neg hx, smul_neg _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ne hx
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    simp only [smul_dotProduct, dotProduct_smul, h.equal hx hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← h.size hx]
    congr 1
    have same : stabilizer G (k • x) = stabilizer G x := by
      ext g
      change g.val.val *ᵥ (k • x) = k • x ↔ g.val.val *ᵥ x = x
      rw [mulVec_smul]
      exact (smul_right_injective _ hk).eq_iff
    exact congrArg (fun K : Subgroup G => ↥K) same

theorem shellSubset {P R : Set V} {p : ℕ} (h : Shell P p) (sub : R ⊆ P)
    (neg : ∀ x ∈ R, -x ∈ R) : Shell R p :=
  ⟨h.fin.subset sub, fun hx => neg _ hx, fun hx => h.antipodal (sub hx),
    fun hx hy => h.equal (sub hx) (sub hy), fun hx => h.size (sub hx), h.prime⟩

/-- The centre of a pentagon is a multiple of the vertex of the dual icosahedron. -/
theorem centreSum : ∀ m, ∑ j ∈ pentagon m, vD j = qs (2,1) (vI m) := by decide +kernel

theorem facetCentre (m : Fin 12) : centroid (facet m) = (re (2,1) / 5) • pt (vI m) := by
  have inj := injective distinctD
  have size : (facet m).ncard = 5 := by
    rw [facet, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, five]
  have sum : ∑ᶠ x ∈ facet m, x = re (2,1) • pt (vI m) := by
    rw [facet, finsum_mem_image inj.injOn, finsum_mem_coe_finset, ← pt_smul, ← centreSum]
    exact (map_sum ptHom vD (pentagon m)).symm
  rw [centroid, size, sum, smul_smul]
  congr 1
  push_cast; ring

theorem faceCentres : centroid '' faces dod = (fun x => (re (2,1) / 5) • x) '' ico := by
  rw [facesOfDodecahedron, ← rangeI, ← Set.range_comp, ← Set.range_comp]
  exact congrArg Set.range (funext facetCentre)

theorem factorPos : 0 < re (2,1) / 5 := div_pos (re_pos (by decide)) (by norm_num)

theorem faceShell : Shell (centroid '' faces dod) 5 := by
  rw [faceCentres]
  exact shellScale vertexShell factorPos.ne'

theorem vertexShellD : Shell dod 3 := by
  have pos : (0 : ℝ) < 3 / Real.goldenRatio ^ 2 := by have := Real.goldenRatio_pos; positivity
  refine shellSubset (shellScale (cellShell (Or.inr rfl)) pos.ne') ?_ ?_
  · intro z hz
    obtain ⟨x, hx, y, hy, t, ht, a, b, c, sum⟩ := faceSums z hz
    have cell : ({x, y, t} : Set V) ∈ cells 3 := by
      refine ⟨by rintro _ (rfl | rfl | rfl) <;> assumption, Set.ncard_eq_three.mpr
        ⟨x, y, t, apart a, apart c, apart b, rfl⟩, ?_⟩
      rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) ne <;>
        first | exact (ne rfl).elim | exact a | exact b | exact c | exact swapEdge a
              | exact swapEdge b | exact swapEdge c
    refine ⟨centre 3 {x, y, t}, ⟨_, cell, rfl⟩, ?_⟩
    have ca : x ∉ ({y, t} : Set V) := by
      rintro (h | h)
      · exact apart a h
      · exact apart c h
    have cb : y ∉ ({t} : Set V) := apart b
    have s : ∑ᶠ v ∈ ({x, y, t} : Set V), v = x + y + t := by
      rw [finsum_mem_insert _ ca (Set.toFinite _), finsum_mem_insert _ cb (Set.toFinite _),
        finsum_mem_singleton, add_assoc]
    change (3 / Real.goldenRatio ^ 2) • centre 3 {x, y, t} = z
    rw [centre, s, sum, smul_smul, smul_smul]
    have : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
    convert one_smul ℝ z using 2
    push_cast; field_simp
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · rw [neg_neg]; exact Or.inl ⟨i, rfl⟩

/-- Pairs of adjacent vertices of the dodecahedron. -/
abbrev E : Finset (Fin 20 × Fin 20) := pairs vD (8,-4)
/-- Labels of the edges of the dual icosahedron. -/
abbrev E' : Finset (Fin 12 × Fin 12) := pairs vI (4,0)

/-- Each edge of the dodecahedron has the same midpoint as an edge of the dual icosahedron. -/
theorem sameMidpoint : ∀ e ∈ E, ∃ f ∈ E', vI f.1 + vI f.2 = vD e.1 + vD e.2 := by decide +kernel
theorem oppositeEdge : ∀ e ∈ E, ∃ f ∈ E, vD f.1 + vD f.2 = -(vD e.1 + vD e.2) := by decide +kernel
theorem apartMidpoints : ∀ e ∈ E, ∀ f ∈ E, e = f ∨
    Pos (qd (vD e.1 + vD e.2 - (vD f.1 + vD f.2)) (vD e.1 + vD e.2 - (vD f.1 + vD f.2))) := by
  decide +kernel

theorem pairCentre {x y : V} (h : x ≠ y) : centroid {x, y} = (1/2 : ℝ) • (x + y) := by
  rw [centroid, Set.ncard_pair h, finsum_mem_pair h]
  norm_num

theorem edgeCentres : centroid '' edges dod =
    (fun e : Fin 20 × Fin 20 => (1/2 : ℝ) • pt (vD e.1 + vD e.2)) '' (E : Set _) := by
  rw [← rangeD, edgesOf distinctD goodD, Set.image_image]
  refine Set.image_congr fun e he => ?_
  have l := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1
  rw [pairCentre (fun h => l.ne (injective distinctD h)), pt_add]

theorem edgeShell : Shell (centroid '' edges dod) 2 := by
  refine shellSubset (cellShell (Or.inl rfl)) ?_ ?_
  · rw [edgeCentres]
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨f, hf, eq⟩ := sameMidpoint e he
    have near : edge (pt (vI f.1)) (pt (vI f.2)) := by
      rw [edge, ← pt_sub, pt_dot, (Finset.mem_filter.mp hf).2.2]
      simp [re]
    have mem (i) : pt (vI i) ∈ ico := rangeI ▸ ⟨i, rfl⟩
    refine ⟨_, pairCell (mem f.1) (mem f.2) near, ?_⟩
    rw [midpoint near, ← pt_add, eq]
  · rw [edgeCentres]
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨f, hf, eq⟩ := oppositeEdge e he
    refine ⟨f, hf, ?_⟩
    simp only [eq, pt_neg, smul_neg]

/-! ### Counting axes and rotations -/

theorem axesOf {P : Set V} {p : ℕ} (h : Shell P p) (a : Set V)
    (ha : a ∈ (fun x : V => ({x, -x} : Set V)) '' P) :
    IsCyclic (turnsAbout G a) ∧ Nat.card (turnsAbout G a) = p := by
  obtain ⟨x, hx, rfl⟩ := ha
  have eqv : turnsAbout G {x, -x} ≃ stabilizer G x :=
    { toFun := fun g => ⟨⟨g.val, g.property.1⟩,
        (mem_fixingSubgroup_iff S).mp g.property.2 x (Or.inl rfl)⟩
      invFun := fun g => ⟨g.val.val, g.val.property, (mem_fixingSubgroup_iff S).mpr (by
        have hg : g.val.val.val *ᵥ x = x := g.property
        rintro _ (rfl | rfl)
        · exact hg
        · exact (mulVec_neg x g.val.val.val).trans (congrArg Neg.neg hg))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have size : Nat.card (turnsAbout G {x, -x}) = p := (Nat.card_congr eqv).trans (h.size hx)
  have : Fact p.Prime := ⟨h.prime⟩
  exact ⟨isCyclic_of_prime_card size, size⟩

theorem turnsOf (P : Set V) :
    turns G ((fun x : V => ({x, -x} : Set V)) '' P) = Subtype.val '' rotations P := by
  ext g
  constructor
  · rintro ⟨ne, a, ha, hg⟩
    refine ⟨⟨g, hg.1⟩, Set.mem_biUnion ha ⟨fun h => ne (congrArg Subtype.val h), ?_⟩, rfl⟩
    exact fun x hx => (mem_fixingSubgroup_iff S).mp hg.2 x hx
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨a, ha, ne, fix⟩ := Set.mem_iUnion₂.mp hk
    exact ⟨fun h => ne (Subtype.ext h), a, ha, k.property,
      (mem_fixingSubgroup_iff S).mpr fun x hx => fix x hx⟩

/-- The numbers of face centres, vertices and edge midpoints of the dodecahedron. -/
theorem sizes : (centroid '' faces dod).ncard = 12 ∧ dod.ncard = 20 ∧
    (centroid '' edges dod).ncard = 30 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [faceCentres, Set.ncard_image_of_injective _ (smul_right_injective V factorPos.ne'),
      vertices]
  · rw [← rangeD, Set.ncard_range_of_injective (injective distinctD), Nat.card_fin]
  · rw [edgeCentres, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    · decide +kernel
    · intro e he f hf eq
      refine (apartMidpoints e he f hf).resolve_right fun p => pt_ne p ?_
      exact smul_right_injective V (by norm_num : (1/2 : ℝ) ≠ 0) eq

/-- The axes of the dodecahedron: six face axes, ten vertex axes and fifteen edge axes, with
cyclic groups of rotations of orders 5, 3 and 2; these contain 24, 20 and 15 rotations other than
the identity, and no others exist. -/
def DodecahedronAxes : Prop :=
  ((faceAxes dod).ncard = 6 ∧ (vertexAxes dod).ncard = 10 ∧ (edgeAxes dod).ncard = 15) ∧
  (∀ a ∈ faceAxes dod, IsCyclic (turnsAbout (Rot dod) a) ∧ Nat.card (turnsAbout (Rot dod) a) = 5) ∧
  (∀ a ∈ vertexAxes dod,
    IsCyclic (turnsAbout (Rot dod) a) ∧ Nat.card (turnsAbout (Rot dod) a) = 3) ∧
  (∀ a ∈ edgeAxes dod, IsCyclic (turnsAbout (Rot dod) a) ∧ Nat.card (turnsAbout (Rot dod) a) = 2) ∧
  ((turns (Rot dod) (faceAxes dod)).ncard = 24 ∧ (turns (Rot dod) (vertexAxes dod)).ncard = 20 ∧
    (turns (Rot dod) (edgeAxes dod)).ncard = 15) ∧
  turns (Rot dod) (faceAxes dod) ∪ turns (Rot dod) (vertexAxes dod) ∪
    turns (Rot dod) (edgeAxes dod) = (Rot dod : Set S) \ {1}

theorem dodecahedronAxes (dual : Rot ico = Rot dod) : DodecahedronAxes := by
  have f := faceShell
  have v := vertexShellD
  have e := edgeShell
  have a := axisCount f
  have b := axisCount v
  have c := axisCount e
  rw [sizes.1] at a
  rw [sizes.2.1] at b
  rw [sizes.2.2] at c
  have ra := shellCount f
  have rb := shellCount v
  have rc := shellCount e
  have na : (line '' (centroid '' faces dod)).ncard = 6 := by omega
  have nb : (line '' dod).ncard = 10 := by omega
  have nc : (line '' (centroid '' edges dod)).ncard = 15 := by omega
  rw [na] at ra
  rw [nb] at rb
  rw [nc] at rc
  have all : rotations (centroid '' faces dod) ∪ rotations dod ∪ rotations (centroid '' edges dod)
      = (Set.univ : Set G) \ {1} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro g ((h | h) | h) <;> exact ⟨Set.mem_univ _, (rotates.mp h).1⟩
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
          ⟨separate f e (by decide), separate v e (by decide)⟩),
      Set.ncard_union_eq (separate f v (by decide)), ra, rb, rc,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, groupOrder]
  rw [DodecahedronAxes, ← dual]
  unfold faceAxes vertexAxes edgeAxes
  refine ⟨⟨na, nb, nc⟩, axesOf f, axesOf v, axesOf e, ?_, ?_⟩
  · simp only [turnsOf, Set.ncard_image_of_injective _ Subtype.val_injective, ra, rb, rc]
    exact ⟨by trivial, by trivial, by trivial⟩
  · simp only [turnsOf, ← Set.image_union, all]
    ext g
    constructor
    · rintro ⟨k, ⟨-, ne⟩, rfl⟩
      exact ⟨k.property, fun h => ne (Subtype.ext h)⟩
    · rintro ⟨hg, ne⟩
      exact ⟨⟨g, hg⟩, ⟨trivial, fun h => ne (congrArg Subtype.val h)⟩, rfl⟩

/-- Atom: `grp.actions.rotation-group-orders.proof-use-duality-and-the-three-rotation-models`.
The orders come from the faithful permutation models of the tetrahedron, the cube and the
icosahedron, and pass to the octahedron and the dodecahedron because dual solids have the same
rotations. Each order is twice the number of edges. -/
theorem rotationGroupOrders :
    (Nat.card (Rot tetra) = 12 ∧ Nat.card (Rot cube) = 24 ∧ Nat.card (Rot oct) = 24 ∧
      Nat.card (Rot dod) = 60 ∧ Nat.card (Rot ico) = 60) ∧
    (∀ X ∈ ({tetra, cube, oct, dod, ico} : Set (Set V)),
      Nat.card (Rot X) = 2 * (edges X).ncard) ∧
    DodecahedronAxes := by
  -- the three permutation models
  obtain ⟨t, c, i, _, _, spectrum⟩ := catalogue
  -- duality
  have o : Nat.card (Rot oct) = 24 := cubeStep.1 ▸ c
  have dual : Rot ico = Rot dod := equal i spectrum (RotationGroupsOfSolids.dual (generators i))
  have d : Nat.card (Rot dod) = 60 := dual ▸ i
  obtain ⟨et, ec, eo, ed, ei⟩ := edgeCounts
  refine ⟨⟨t, c, o, d, i⟩, ?_, dodecahedronAxes dual⟩
  rintro X (rfl | rfl | rfl | rfl | rfl)
  · rw [t, et]
  · rw [c, ec]
  · rw [o, eo]
  · rw [d, ed]
  · rw [i, ei]

end
end Arche.Lessons.Catalogue.Actions.SolidRotationOrders
