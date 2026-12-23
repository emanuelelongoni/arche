import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

namespace Arche.Lessons.Rigidity.Dissection
open Set MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed half plane `⟨n, x⟩ ≤ c`. -/
def half (n : Plane) (c : ℝ) : Set Plane := {x | inner ℝ n x ≤ c}

def IsHalfPlane (H : Set Plane) : Prop := ∃ n c, n ≠ 0 ∧ H = half n c

/-- geo.rigidity.dissection: a piece is bounded, has inner points, and is the intersection
of finitely many closed half planes. -/
def IsPiece (P : Set Plane) : Prop :=
  Bornology.IsBounded P ∧ (interior P).Nonempty ∧
    ∃ F : Set (Set Plane), F.Finite ∧ (∀ H ∈ F, IsHalfPlane H) ∧ P = ⋂₀ F

/-- geo.rigidity.dissection: two sets do not overlap if they have no common inner point. -/
def NonOverlap (P Q : Set Plane) : Prop := Disjoint (interior P) (interior Q)

/-- `P` is the union of the pieces `p i`, no two of which overlap. -/
def Cut {ι : Type} (P : Set Plane) (p : ι → Set Plane) : Prop :=
  (∀ i, IsPiece (p i)) ∧ (∀ i j, i ≠ j → NonOverlap (p i) (p j)) ∧ P = ⋃ i, p i

/-- geo.rigidity.dissection: a polygonal set is a union of finitely many pieces, no two of
which overlap. -/
def IsPolygonal (P : Set Plane) : Prop := ∃ (k : ℕ) (p : Fin k → Set Plane), Cut P p

/-- geo.rigidity.dissection: equidecomposable sets. -/
def Equidec (P Q : Set Plane) : Prop :=
  ∃ (k : ℕ) (p : Fin k → Set Plane) (g : Fin k → Plane ≃ᵢ Plane), Cut P p ∧
    (∀ i j, i ≠ j → NonOverlap (g i '' p i) (g j '' p j)) ∧ Q = ⋃ i, g i '' p i

/-- The inner points of a half plane are those of the open half plane. -/
lemma interiorHalf {n : Plane} (hn : n ≠ 0) (c : ℝ) :
    interior (half n c) = {x | inner ℝ n x < c} := by
  have sur : Function.Surjective (innerSL ℝ n) := fun y =>
    ⟨(y / inner ℝ n n) • n, by
      have : inner ℝ n n ≠ 0 := inner_self_ne_zero.mpr hn
      simp only [innerSL_apply_apply, inner_smul_right]; field_simp⟩
  have op := (innerSL ℝ n).isOpenMap sur
  have := op.preimage_interior_eq_interior_preimage (innerSL ℝ n).continuous (Iic c)
  rw [interior_Iic] at this
  exact this.symm

/-- The inner points of a piece are those of the open half planes with the same boundary
lines. -/
lemma interiorPiece {F : Set (Set Plane)} (hF : F.Finite) :
    interior (⋂₀ F) = ⋂ H ∈ F, interior H := by
  rw [sInter_eq_biInter]
  exact hF.interior_biInter _

lemma halfClosedConvex {H : Set Plane} (h : IsHalfPlane H) : IsClosed H ∧ Convex ℝ H := by
  obtain ⟨n, c, -, rfl⟩ := h
  exact ⟨isClosed_le (by fun_prop) continuous_const,
    convex_halfSpace_le (innerSL ℝ n).isLinear c⟩

lemma IsPiece.isClosed {P : Set Plane} (h : IsPiece P) : IsClosed P := by
  obtain ⟨-, -, F, -, hF, rfl⟩ := h
  exact isClosed_sInter fun H hH => (halfClosedConvex (hF H hH)).1

lemma IsPiece.convex {P : Set Plane} (h : IsPiece P) : Convex ℝ P := by
  obtain ⟨-, -, F, -, hF, rfl⟩ := h
  exact convex_sInter fun H hH => (halfClosedConvex (hF H hH)).2

/-- Every point of a piece is a limit of inner points. -/
lemma IsPiece.subsetClosure {P : Set Plane} (h : IsPiece P) : P ⊆ closure (interior P) := by
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.2.1]
  exact subset_closure

/-- The common part of two pieces is a piece if it has inner points. -/
lemma IsPiece.inter {P Q : Set Plane} (hP : IsPiece P) (hQ : IsPiece Q)
    (h : (interior (P ∩ Q)).Nonempty) : IsPiece (P ∩ Q) := by
  refine ⟨hP.1.subset inter_subset_left, h, ?_⟩
  obtain ⟨-, -, F, fF, hF, rfl⟩ := hP
  obtain ⟨-, -, G, fG, hG, rfl⟩ := hQ
  exact ⟨F ∪ G, fF.union fG, fun H hH => hH.elim (hF H) (hG H), (sInter_union F G).symm⟩

/-- An isometry maps half planes to half planes. -/
lemma halfImage (g : Plane ≃ᵢ Plane) {H : Set Plane} (h : IsHalfPlane H) :
    IsHalfPlane (g '' H) := by
  obtain ⟨n, c, hn, rfl⟩ := h
  let L := (g.symm.toRealAffineIsometryEquiv).linearIsometryEquiv
  have key (y : Plane) : g.symm y = L y + g.symm 0 := by
    have := g.symm.toRealAffineIsometryEquiv.map_vadd 0 y
    simpa using this
  refine ⟨L.symm n, c - inner ℝ n (g.symm 0), by simpa using hn, ?_⟩
  ext y
  rw [← IsometryEquiv.preimage_symm]
  have : inner ℝ n (L y) = inner ℝ (L.symm n) y := by
    rw [← L.inner_map_map (L.symm n) y, L.apply_symm_apply]
  change inner ℝ n (g.symm y) ≤ c ↔ inner ℝ (L.symm n) y ≤ _
  rw [key, inner_add_right, this, le_sub_iff_add_le]

lemma interiorImage (g : Plane ≃ᵢ Plane) (P : Set Plane) :
    interior (g '' P) = g '' interior P := (g.toHomeomorph.image_interior P).symm

lemma IsPiece.image {P : Set Plane} (h : IsPiece P) (g : Plane ≃ᵢ Plane) :
    IsPiece (g '' P) := by
  obtain ⟨b, i, F, fF, hF, rfl⟩ := h
  refine ⟨g.isometry.lipschitzWith.isBounded_image b, ?_, (g '' ·) '' F, fF.image _, ?_, ?_⟩
  · rw [interiorImage]; exact i.image _
  · rintro _ ⟨H, hH, rfl⟩; exact halfImage g (hF H hH)
  · rw [sInter_image, sInter_eq_biInter, image_iInter₂ g.bijective]

lemma NonOverlap.symm {P Q : Set Plane} (h : NonOverlap P Q) : NonOverlap Q P :=
  Disjoint.symm h

lemma NonOverlap.mono {P Q P' Q' : Set Plane} (h : NonOverlap P Q) (hP : P' ⊆ P)
    (hQ : Q' ⊆ Q) : NonOverlap P' Q' :=
  Disjoint.mono (interior_mono hP) (interior_mono hQ) h

lemma NonOverlap.image {P Q : Set Plane} (h : NonOverlap P Q) (g : Plane ≃ᵢ Plane) :
    NonOverlap (g '' P) (g '' Q) := by
  rw [NonOverlap, interiorImage, interiorImage]
  exact (disjoint_image_iff g.injective).mpr h

lemma Cut.image {ι : Type} {P : Set Plane} {p : ι → Set Plane} (h : Cut P p)
    (g : Plane ≃ᵢ Plane) : Cut (g '' P) fun i => g '' p i :=
  ⟨fun i => (h.1 i).image g, fun i j ij => (h.2.1 i j ij).image g,
    by rw [h.2.2, image_iUnion]⟩

lemma imageRefl (P : Set Plane) : IsometryEquiv.refl Plane '' P = P := image_id P

/-- The pieces may be numbered by any finite set. -/
lemma equidecOf {ι : Type} [Finite ι] {P Q : Set Plane} {p : ι → Set Plane}
    (g : ι → Plane ≃ᵢ Plane) (h : Cut P p)
    (n : ∀ i j, i ≠ j → NonOverlap (g i '' p i) (g j '' p j)) (u : Q = ⋃ i, g i '' p i) :
    Equidec P Q := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨k, p ∘ e.symm, g ∘ e.symm, ⟨fun i => h.1 _, fun i j ij => h.2.1 _ _ (by simpa),
    ?_⟩, fun i j ij => n _ _ (by simpa), ?_⟩
  · rw [h.2.2]; exact (e.symm.surjective.iUnion_comp p).symm
  · rw [u]; exact (e.symm.surjective.iUnion_comp fun i => g i '' p i).symm

lemma polygonalOf {ι : Type} [Finite ι] {P : Set Plane} {p : ι → Set Plane} (h : Cut P p) :
    IsPolygonal P := by
  obtain ⟨k, p, g, h, -⟩ := equidecOf (fun _ => IsometryEquiv.refl Plane) h
    (by simpa only [imageRefl] using h.2.1) (by simpa only [imageRefl] using h.2.2)
  exact ⟨k, p, h⟩

lemma refl {P : Set Plane} (h : IsPolygonal P) : Equidec P P := by
  obtain ⟨k, p, h⟩ := h
  exact ⟨k, p, fun _ => IsometryEquiv.refl _, h, by simpa only [imageRefl] using h.2.1,
    by simpa only [imageRefl] using h.2.2⟩

lemma symm {P Q : Set Plane} (h : Equidec P Q) : Equidec Q P := by
  obtain ⟨k, p, g, h, n, u⟩ := h
  have back (i : Fin k) : (g i).symm '' (g i '' p i) = p i := by
    rw [← image_comp]; simp
  exact ⟨k, fun i => g i '' p i, fun i => (g i).symm, ⟨fun i => (h.1 i).image _, n, u⟩,
    by simpa only [back] using h.2.1, by simpa only [back] using h.2.2⟩

/-- Let a piece `A` be covered by finitely many pieces. Then those of the sets `A ∩ q j` that
have inner points cover `A`: a point of `A` is the limit of inner points of `A` on no
boundary, and one `j` occurs infinitely often. -/
lemma cover {ι : Type} [Finite ι] {A : Set Plane} (hA : IsPiece A) {q : ι → Set Plane}
    (hq : ∀ j, IsPiece (q j)) (sub : A ⊆ ⋃ j, q j) {x : Plane} (hx : x ∈ A) :
    ∃ j, (interior (A ∩ q j)).Nonempty ∧ x ∈ A ∩ q j := by
  -- the points on no boundary are dense
  have dense : Dense (⋂ j, (frontier (q j))ᶜ) := by
    refine dense_iInter_of_isOpen (fun j => isClosed_frontier.isOpen_compl) fun j => ?_
    rw [← interior_eq_empty_iff_dense_compl]
    exact interior_frontier (hq j).isClosed
  have lim : x ∈ closure (interior A ∩ ⋂ j, (frontier (q j))ᶜ) :=
    closure_minimal (dense.open_subset_closure_inter isOpen_interior) isClosed_closure
      (hA.subsetClosure hx)
  -- each of these points is an inner point of some `q j`
  have inner : interior A ∩ ⋂ j, (frontier (q j))ᶜ ⊆ ⋃ j, interior (A ∩ q j) := by
    rintro y ⟨yA, yn⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (sub (interior_subset yA))
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [interior_inter]
    refine ⟨yA, ?_⟩
    by_contra no
    exact mem_iInter.mp yn j ⟨subset_closure hj, no⟩
  have := closure_mono inner lim
  rw [closure_iUnion_of_finite] at this
  obtain ⟨j, hj⟩ := mem_iUnion.mp this
  exact ⟨j, closure_nonempty_iff.mp ⟨x, hj⟩, closure_minimal interior_subset
    (hA.isClosed.inter (hq j).isClosed) hj⟩

/-- Step 1, transitivity: the common refinement of two divisions of `Q`. -/
lemma trans {P Q R : Set Plane} (hPQ : Equidec P Q) (hQR : Equidec Q R) : Equidec P R := by
  obtain ⟨k, p, g, hp, n, u⟩ := hPQ
  obtain ⟨m, q, h, hq, n', u'⟩ := hQR
  let a := fun i => g i '' p i
  have ha : ∀ i, IsPiece (a i) := fun i => (hp.1 i).image _
  let ι := {x : Fin k × Fin m // (interior (a x.1 ∩ q x.2)).Nonempty}
  let c : ι → Set Plane := fun x => a x.1.1 ∩ q x.1.2
  have hc : ∀ x, IsPiece (c x) := fun x => (ha _).inter (hq.1 _) x.2
  have disj : ∀ x y : ι, x ≠ y → NonOverlap (c x) (c y) := by
    rintro ⟨⟨i, j⟩, hx⟩ ⟨⟨i', j'⟩, hy⟩ ne
    by_cases e : i = i'
    · have : j ≠ j' := fun e' => ne (by subst e e'; rfl)
      exact (hq.2.1 j j' this).mono inter_subset_right inter_subset_right
    · exact (n i i' e).mono inter_subset_left inter_subset_left
  -- for fixed `i` the union is `a i`, for fixed `j` it is `q j`
  have left (i : Fin k) {x : Plane} (hx : x ∈ a i) : ∃ y : ι, y.1.1 = i ∧ x ∈ c y := by
    obtain ⟨j, h1, h2⟩ := cover (ha i) hq.1
      (hq.2.2 ▸ u ▸ subset_iUnion (fun i => g i '' p i) i) hx
    exact ⟨⟨(i, j), h1⟩, rfl, h2⟩
  have right (j : Fin m) {x : Plane} (hx : x ∈ q j) : ∃ y : ι, y.1.2 = j ∧ x ∈ c y := by
    obtain ⟨i, h1, h2⟩ := cover (hq.1 j) ha
      (u ▸ hq.2.2 ▸ subset_iUnion q j) hx
    rw [inter_comm] at h1 h2
    exact ⟨⟨(i, j), h1⟩, rfl, h2⟩
  have back (i : Fin k) : (g i).symm '' a i = p i := by
    simp only [a]; rw [← image_comp]; simp
  have move (x : ι) : ((g x.1.1).trans (h x.1.2)) '' ((g x.1.1).symm '' c x) =
      h x.1.2 '' c x := by
    rw [← image_comp]; congr 1; ext y; simp
  refine equidecOf (p := fun x : ι => (g x.1.1).symm '' c x)
    (fun x => (g x.1.1).trans (h x.1.2)) ⟨fun x => (hc x).image _, ?_, ?_⟩ ?_ ?_
  · intro x y ne
    by_cases e : x.1.1 = y.1.1
    · change NonOverlap ((g x.1.1).symm '' c x) _
      rw [e]; exact (disj x y ne).image _
    · refine (hp.2.1 _ _ e).mono ?_ ?_ <;> rw [← back] <;>
        exact image_mono inter_subset_left
  · rw [hp.2.2]
    apply Subset.antisymm
    · refine iUnion_subset fun i x hx => ?_
      obtain ⟨y, rfl, hy⟩ := left i (mem_image_of_mem (g i) hx)
      exact mem_iUnion.mpr ⟨y, _, hy, by simp⟩
    · refine iUnion_subset fun y => ?_
      refine Subset.trans ?_ (subset_iUnion p y.1.1)
      rw [← back]
      exact image_mono inter_subset_left
  · intro x y ne
    rw [move, move]
    by_cases e : x.1.2 = y.1.2
    · rw [e]; exact (disj x y ne).image _
    · exact (n' _ _ e).mono (image_mono inter_subset_right) (image_mono inter_subset_right)
  · simp only [move]
    rw [u']
    apply Subset.antisymm
    · refine iUnion_subset fun j => ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl, hy⟩ := right j hx
      exact mem_iUnion.mpr ⟨y, mem_image_of_mem _ hy⟩
    · exact iUnion_subset fun y => (image_mono inter_subset_right).trans
        (subset_iUnion (fun j => h j '' q j) y.1.2)

lemma overlapUnion {ι κ : Type} {P Q : Set Plane} {p : ι → Set Plane}
    {q : κ → Set Plane} (hP : P = ⋃ i, p i) (hQ : Q = ⋃ i, q i) (h : NonOverlap P Q)
    (i : ι) (j : κ) : NonOverlap (p i) (q j) :=
  h.mono (hP ▸ subset_iUnion p i) (hQ ▸ subset_iUnion q j)

/-- Step 1, unions: take all pieces together. -/
lemma union {ι : Type} [Finite ι] {P Q : ι → Set Plane} (h : ∀ j, Equidec (P j) (Q j))
    (hP : ∀ i j, i ≠ j → NonOverlap (P i) (P j)) (hQ : ∀ i j, i ≠ j → NonOverlap (Q i) (Q j)) :
    Equidec (⋃ j, P j) (⋃ j, Q j) := by
  choose k p g c n u using h
  refine equidecOf (ι := Σ j, Fin (k j)) (p := fun x => p x.1 x.2) (fun x => g x.1 x.2)
    ⟨fun x => (c x.1).1 x.2, ?_, ?_⟩ ?_ ?_
  · rintro ⟨i, a⟩ ⟨j, b⟩ ne
    by_cases e : i = j
    · subst e; exact (c i).2.1 a b fun e => ne (by rw [e])
    · exact overlapUnion (c i).2.2 (c j).2.2 (hP i j e) a b
  · rw [iUnion_sigma]; exact iUnion_congr fun j => (c j).2.2
  · rintro ⟨i, a⟩ ⟨j, b⟩ ne
    by_cases e : i = j
    · subst e; exact n i a b fun e => ne (by rw [e])
    · exact overlapUnion (u i) (u j) (hQ i j e) a b
  · rw [iUnion_sigma]; exact iUnion_congr fun j => u j

/-- Isometries do not change an area. -/
lemma areaImage (g : Plane ≃ᵢ Plane) (P : Set Plane) : volume (g '' P) = volume P := by
  let L := (g.toRealAffineIsometryEquiv).linearIsometryEquiv
  have key : (g : Plane → Plane) = (fun y => g 0 + y) ∘ L := by
    ext1 y
    have := g.toRealAffineIsometryEquiv.map_vadd 0 y
    simpa [add_comm] using this
  rw [key, image_comp, image_add_left, measure_preimage_add]
  have := L.symm.measurePreserving.measure_preimage_equiv (f := L.symm.toMeasurableEquiv) P
  rw [← this]; congr 1
  exact L.toEquiv.image_eq_preimage_symm P

/-- The boundaries have the area `0`, so the areas of the pieces add up. -/
lemma areaCut {ι : Type} [Fintype ι] {P : Set Plane} {p : ι → Set Plane} (h : Cut P p) :
    volume P = ∑ i, volume (p i) := by
  rw [h.2.2, measure_iUnion₀ _ fun i => (h.1 i).isClosed.measurableSet.nullMeasurableSet,
    tsum_fintype]
  intro i j ij
  have sub : p i ∩ p j ⊆ frontier (p i) ∪ frontier (p j) := by
    rintro x ⟨hi, hj⟩
    by_contra no
    simp only [mem_union, not_or, frontier, mem_sdiff, not_and, not_not] at no
    exact disjoint_left.mp (h.2.1 i j ij) (no.1 (subset_closure hi)) (no.2 (subset_closure hj))
  exact measure_mono_null sub (measure_union_null ((h.1 i).convex.addHaar_frontier volume)
    ((h.1 j).convex.addHaar_frontier volume))

/-- geo.rigidity.dissection, the last remark: equidecomposable sets have the same area. -/
theorem areaEq {P Q : Set Plane} (h : Equidec P Q) : volume P = volume Q := by
  obtain ⟨k, p, g, c, n, u⟩ := h
  rw [areaCut c, areaCut (p := fun i => g i '' p i) ⟨fun i => (c.1 i).image _, n, u⟩]
  exact Finset.sum_congr rfl fun i _ => (areaImage _ _).symm

end Arche.Lessons.Rigidity.Dissection
