import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.FacetList
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Pattern
import Arche.Lessons.Reflections.Platonic

/-! Regular polygons on a solid. Facets are already convex plane polygons.
We ask for equal sides (with a common length across facets) and the usual interior
angle at every corner. The metric comparison below uses only adjacent vertices
and two successive sides, so it works in either cyclic orientation. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Regular

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList


variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : Solid W} {p q : ℕ} {s : ℝ}

def corner (p : ℕ) : ℝ := π - 2*π/p

def around (F : Facet P) (y : Vertex P) : Set (Vertex P) :=
  {x | x ∈ verts F ∧ (edgeGraph P.body).Adj y x}

/-- Equilateral, equiangular facets of common side s. -/
structure IsRegular (P : Solid W) (p q : ℕ) (s : ℝ) : Prop where
  kind : Kind P p q
  pos : 0 < s
  side : ∀ F : Facet P, ∀ y ∈ verts F, ∀ x ∈ around F y, dist x.val y.val = s
  angles : ∀ F : Facet P, ∀ y ∈ verts F, ∀ x ∈ around F y, ∀ z ∈ around F y,
    x ≠ z → ∠ x.val y.val z.val = corner p

theorem polygon_size {A : Set W} (h : IsPolytope A) (d : dim A = 2) :
    3 ≤ (A.extremePoints ℝ).ncard := by
  obtain ⟨fin,eq⟩ := (twoDescriptions A).2 h
  obtain ⟨v,hv,_⟩ := two_vertices h (by omega)
  let := fin.fintype
  let f : A.extremePoints ℝ → W := Subtype.val
  have ran : range f = A.extremePoints ℝ := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact i.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have size := (Set.ncard_pos fin).mpr ⟨v,hv⟩
  let n := (A.extremePoints ℝ).ncard - 1
  have hc : Fintype.card (A.extremePoints ℝ) = n + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    unfold n
    omega
  have bound := finrank_vectorSpan_range_le ℝ f hc
  rw [ran, ← vectorSpan_hull, ← eq] at bound
  change dim A ≤ n at bound
  unfold n at bound
  omega

/-- Step 1, the section at the vertex has at least three sides. -/
theorem kind_bounds (k : Kind P p q) : 3 ≤ p ∧ 3 ≤ q := by
  let x := Classical.arbitrary (Flag P)
  constructor
  · rw [← k.1 x.f, ← ncard_image_of_injective _ Subtype.val_injective, img]
    exact polygon_size (face_polytope P.poly x.f.property.1) x.f.property.2
  · obtain ⟨Q,h,_,d,c,_⟩ := Football.count P.poly x.v.property (by rw [P.three]; decide)
    rw [P.three] at d
    have eq : Subtype.val '' through x.v =
        {F | IsFace P.body F ∧ dim F = 2 ∧ x.v.val ∈ F} := by
      ext F
      exact ⟨by rintro ⟨g,hg,rfl⟩; exact ⟨g.property.1,g.property.2,hg⟩,
        fun t => ⟨⟨_,t.1,t.2.1⟩,t.2.2,rfl⟩⟩
    rw [← k.2 x.v, ← ncard_image_of_injective _ Subtype.val_injective,eq,
      c 1, polygon h (by omega), vertex_number h]
    exact polygon_size h (by omega)

theorem around_card {F : Facet P} {x} (hx : x ∈ verts F) : (around F x).ncard = 2 := by
  have eq : Subtype.val '' around F x =
      {w | w ∈ P.body.extremePoints ℝ ∧ Adj P.body x.val w ∧ w ∈ F.val} := by
    ext z
    exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨y.property,h.2,h.1⟩,
      fun h => ⟨⟨z,h.1⟩,⟨h.2.2,h.2.1⟩,rfl⟩⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, eq,
    card_ends P.poly x.property F.property.1 hx]
  exact polygon_vertex (face_polytope P.poly F.property.1) F.property.2
    (by rw [face_vertices F.property.1]; exact ⟨x.property,hx⟩)

/-- In a polygon of size at most five a diagonal spans two successive sides. -/
theorem middle {F : Facet P} (small : (verts F).ncard ≤ 5) {x z}
    (hx : x ∈ verts F) (hz : z ∈ verts F) (ne : x ≠ z)
    (diag : ¬ (edgeGraph P.body).Adj x z) :
    ∃ y ∈ verts F, x ∈ around F y ∧ z ∈ around F y := by
  by_contra bad
  let S := around F x ∪ around F z
  have dj : Disjoint (around F x) (around F z) :=
    Set.disjoint_left.mpr fun y a b =>
      bad ⟨y,a.1,⟨hx,a.2.symm⟩,⟨hz,b.2.symm⟩⟩
  have sx : x ∉ S := by
    rintro (a|a)
    · exact a.2.ne rfl
    · exact diag a.2.symm
  have sz : z ∉ S := by
    rintro (a|a)
    · exact diag a.2
    · exact a.2.ne rfl
  have sub : insert x (insert z S) ⊆ verts F :=
    insert_subset hx (insert_subset hz (union_subset (fun _ h => h.1) (fun _ h => h.1)))
  have big := ncard_le_ncard sub
  rw [ncard_insert_of_notMem (by simp [ne,sx]), ncard_insert_of_notMem sz] at big
  unfold S at big
  rw [ncard_union_eq dj,around_card hx,around_card hz] at big
  omega

def chord (p : ℕ) (s : ℝ) := (2 - 2 * Real.cos (corner p)) * s ^ 2

omit [FiniteDimensional ℝ W] in
/-- The diagonal calculation is reversible for the coordinate tests. -/
theorem cosine {x y z : W} (hp : 3 ≤ p) (pos : 0 < s) (a : dist x y = s)
    (b : dist z y = s) :
    ∠ x y z = corner p ↔ dist x z ^ 2 = chord p s := by
  have law := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    x y z
  rw [a,b] at law
  constructor
  · intro h
    rw [h] at law
    unfold chord
    linarith
  intro h
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩
  · have pp : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hp' : (0 : ℝ) < p := by linarith
    unfold corner
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by nlinarith [Real.pi_pos])),
      sub_le_self _ (by positivity)⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    unfold chord at h
    linarith


open Paths Exchanges

/-- All corners have the same defect. Summing gives 4π, by Euler and the
two counts of incidences. This proves the corner-angle bound in the special
case needed here, without using the classification. -/
theorem total_defect (k : Kind P p q) :
    (Nat.card (Vertex P) : ℝ) * (2 * π - q * corner p) = 4 * π := by
  let V := Nat.card (Vertex P)
  let E := Nat.card (Edge P)
  let F := Nat.card (Facet P)
  have euler := Counts.euler P
  unfold Projection.Euler Tree.Vtx Tree.Side Tree.E at euler
  rw [(lab_v (P := P)).card,(lab_f (P := P)).card,(lab_e (P := P)).card] at euler
  have v := Shared.count_fibres (onto_v (P := P))
    (fun x => (Counts.at_v x).trans (congrArg (2 * ·) (k.2 _)))
  have f := Shared.count_fibres (onto_f (P := P))
    (fun x => (Counts.at_f x).trans (congrArg (2 * ·) (k.1 _)))
  have e := Shared.count_fibres (onto_e (P := P)) Counts.at_e
  have b : (V : ℝ) + F = E + 2 := by exact_mod_cast euler
  have vv : (V : ℝ) * (2 * q) = E * (2 * 2) := by exact_mod_cast v.symm.trans e
  have ff : (F : ℝ) * (2 * p) = E * (2 * 2) := by exact_mod_cast f.symm.trans e
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p from lt_of_lt_of_le (by decide)
    (kind_bounds k).1)
  change (V : ℝ) * _ = _
  unfold corner
  field_simp
  linear_combination 2 * p * b + (1 - p / 2) * vv - ff

theorem corner_sum (h : IsRegular P p q s) (y : Vertex P) :
    ∃ a : ↥(through y) → ℝ, (∀ F, ∃ x ∈ around F.val y, ∃ z ∈ around F.val y,
      x ≠ z ∧ a F = ∠ x.val y.val z.val) ∧
      (∑ᶠ F, a F) = q * corner p ∧ q * corner p < 2 * π := by
  classical
  refine ⟨fun _ => corner p,fun F => ?_,?_,?_⟩
  · have hy : y ∈ verts F.val := F.property
    obtain ⟨x,z,ne,eq⟩ := Set.ncard_eq_two.mp (around_card hy)
    have hx : x ∈ around F.val y := eq.symm ▸ mem_insert _ _
    have hz : z ∈ around F.val y := eq.symm ▸ mem_insert_of_mem _ rfl
    exact ⟨x,hx,z,hz,ne,(h.angles _ _ hy _ hx _ hz ne).symm⟩
  · let := Fintype.ofFinite ↥(through y)
    rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,h.kind.2,nsmul_eq_mul]
  · have t := total_defect h.kind
    by_contra! e
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Nat.card (Vertex P)))
      (sub_nonpos.mpr e)
    linarith [Real.pi_pos]


/-- Step 1, use the angular gap and the five solutions to the reciprocal inequality. -/
theorem classification (h : IsRegular P p q s) :
    Arche.Lessons.Reflections.Platonic.pairs p q := by
  obtain ⟨hp,hq⟩ := kind_bounds h.kind
  obtain ⟨_,_,_,gap⟩ := corner_sum h (Classical.arbitrary (Flag P)).v
  have P' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have Q' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have recips : 1 / (p : ℝ) + 1 / (q : ℝ) > 1/2 := by
    unfold corner at gap
    field_simp at gap ⊢
    linarith
  apply (Arche.Lessons.Reflections.Platonic.five _ _ (by omega) (by omega)).mp
  push_cast
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact recips

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Regular
