import Arche.Lessons.Rigidity.ConvexStress
import Arche.Lessons.Rigidity.Maxwell
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Between
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Dehn's theorem on convex polyhedra, geo.rigidity.convex.proof. A polytope is the convex hull
of a finite set in `ℝ^3`; vertices are extreme points and faces are exposed faces. -/

open Module
open scoped Classical Matrix

noncomputable section
namespace Arche.Lessons.Rigidity.Convex
open Shared ConvexPolygon ConvexFaces ConvexEuler ConvexStress

/-- The polytope with the given finite set of points. -/
abbrev hull (S : Finset E) : Set E := convexHull ℝ (S : Set E)

/-- The vertices: the extreme points. -/
abbrev Vertex (S : Finset E) := ↥((hull S).extremePoints ℝ)

lemma finite_vertices (S : Finset E) : ((hull S).extremePoints ℝ).Finite :=
  S.finite_toSet.subset extremePoints_convexHull_subset

instance (S : Finset E) : Fintype (Vertex S) := (finite_vertices S).fintype

/-- The dimension of a face. -/
abbrev dim (F : Set E) : ℕ := finrank ℝ (vectorSpan ℝ F)

/-- The framework: two vertices are joined if they lie on a common face of dimension `1`. -/
def edges (S : Finset E) : SimpleGraph (Vertex S) where
  Adj x y := x ≠ y ∧ ∃ F, IsExposed ℝ (hull S) F ∧ dim F = 1 ∧ x.1 ∈ F ∧ y.1 ∈ F
  symm := ⟨fun _ _ ⟨h, F, h1, h2, h3, h4⟩ => ⟨h.symm, F, h1, h2, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All facets are triangles: each face of dimension `2` has exactly three vertices. -/
def Triangulated (S : Finset E) : Prop :=
  ∀ F, IsExposed ℝ (hull S) F → dim F = 2 → (F ∩ (hull S).extremePoints ℝ).ncard = 3

/-! From polytopes to their vertex sets. -/

/-- The finite set of the vertices. -/
def verts (S : Finset E) : Finset E := (finite_vertices S).toFinset

variable {S : Finset E}

lemma mem_verts {x : E} : x ∈ verts S ↔ x ∈ (hull S).extremePoints ℝ := by simp [verts]

lemma vert_mem {x : E} (h : x ∈ verts S) : x ∈ hull S := (mem_verts.1 h).1

/-- A polytope is the convex hull of its vertices. -/
lemma hull_verts : convexHull ℝ (verts S : Set E) = hull S := by
  have h := closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _)
  rw [verts, Set.Finite.coe_toFinset]
  exact ((finite_vertices S).isClosed_convexHull (𝕜 := ℝ)).closure_eq.symm.trans h

lemma le_hull {c : D} {m : ℝ} (h : ∀ x ∈ verts S, c x ≤ m) : ∀ x ∈ hull S, c x ≤ m := by
  rw [← hull_verts]
  exact convexHull_min (t := {x | c x ≤ m}) (fun x hx => h x hx)
    (convex_halfSpace_le c.isLinear m)

/-- The vertex set of a polytope that is not in a plane, in the sense used so far. -/
lemma body (hS : ¬ ∃ a : E, a ≠ 0 ∧ ∃ m, ∀ x ∈ hull S, a ⬝ᵥ x = m) : Body (verts S) := by
  constructor
  · intro v hv
    have hv' := mem_verts.1 hv
    have hconv := ((convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.1 hv').2
    have hn : v ∉ convexHull ℝ ((verts S).erase v : Set E) := fun h =>
      (convexHull_min (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_erase] at hx
        exact ⟨vert_mem hx.2, hx.1⟩) hconv h).2 rfl
    obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (((verts S).erase v).finite_toSet.isClosed_convexHull (𝕜 := ℝ)) hn
    exact ⟨f.toLinearMap, fun w hw hwv => h1.trans
      (h2 w (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hwv, hw⟩))))⟩
  · intro l m hl
    by_contra hne
    have dot : ∀ z, l z = (fun i => l (Pi.single i 1)) ⬝ᵥ z := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ' z, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    refine hS ⟨fun i => l (Pi.single i 1), fun h0 => hne ?_, m, fun x hx => ?_⟩
    · ext z; rw [LinearMap.comp_apply, dot, h0, zero_dotProduct]; rfl
    · rw [← dot]
      have h1 := le_hull (fun x hx => (hl x hx).le) x hx
      have h2 := le_hull (c := -l) (m := -m) (fun x hx => by simp [hl x hx]) x hx
      simp only [LinearMap.neg_apply] at h2
      linarith

/-- The face on which `c` is largest. -/
def face (S : Finset E) (c : D) : Set E := {x ∈ hull S | ∀ y ∈ hull S, c y ≤ c x}

lemma isExposed_face (c : D) : IsExposed ℝ (hull S) (face S c) := fun _ =>
  ⟨LinearMap.toContinuousLinearMap c, rfl⟩

/-- If `c` is largest on the vertices only at `v` and `w`, the face is the segment from `v` to `w`. -/
lemma face_subset_segment {c : D} {v w : E} (hv : v ∈ verts S) (he : c v = c w)
    (hc : ∀ x ∈ verts S, x ≠ v → x ≠ w → c x < c v) : face S c ⊆ segment ℝ v w := by
  rintro x ⟨hx, hxm⟩
  have hle : ∀ y ∈ verts S, c y ≤ c v := fun y hy => by
    by_cases h1 : y = v
    · rw [h1]
    by_cases h2 : y = w
    · rw [h2, he]
    exact (hc y hy h1 h2).le
  have hxv : c x = c v := le_antisymm (le_hull hle x hx) (hxm v (vert_mem hv))
  rw [← hull_verts, Finset.mem_convexHull'] at hx
  obtain ⟨t, t0, t1, rfl⟩ := hx
  have hz : ∑ y ∈ verts S, t y * (c v - c y) = 0 := by
    rw [map_sum] at hxv
    simp only [map_smul, smul_eq_mul] at hxv
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t1, hxv]; ring
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (t0 y hy) (sub_nonneg.2 (hle y hy))).1 hz
  -- only `v` and `w` have a weight
  rw [← Finset.sum_filter_of_ne (p := fun y => t y ≠ 0) fun y _ h k => h (by rw [k, zero_smul])]
  refine (convex_segment v w).sum_mem (fun y hy => t0 y (Finset.mem_filter.1 hy).1)
    ((Finset.sum_filter_ne_zero _).trans t1) fun y hy => ?_
  rw [Finset.mem_filter] at hy
  have h3 := (mul_eq_zero.1 (hz' y hy.1)).resolve_left hy.2
  by_cases h1 : y = v
  · rw [h1]; exact left_mem_segment ℝ v w
  by_cases h2 : y = w
  · rw [h2]; exact right_mem_segment ℝ v w
  · exact absurd (hc y hy.1 h1 h2) (by linarith)

/-- Three different vertices are not on a line. -/
lemma not_collinear (hV : Body (verts S)) {x y z : E} (hx : x ∈ verts S) (hy : y ∈ verts S)
    (hz : z ∈ verts S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set E) := by
  have no : ∀ {x y z : E}, x ∈ verts S → y ∈ verts S → z ∈ verts S → y ≠ x → z ≠ x →
      ¬ Wbtw ℝ y x z := by
    intro x y z hx hy hz hyx hzx h
    obtain ⟨u, hu⟩ := hV.exposed x hx
    obtain ⟨a, b, ha, hb, hab, e⟩ := mem_segment_iff_wbtw.2 h
    have h1 := hu y hy hyx
    have h2 := hu z hz hzx
    have := mean_neg ha hb hab (sub_neg.2 h1) (sub_neg.2 h2)
    have e' := congrArg u e
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e'
    have e'' : a * u x + b * u x = u x := by rw [← add_mul, hab, one_mul]
    linarith
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with k | k | k
  · exact no hy hx hz hxy hyz.symm k
  · exact no hz hy hx hyz hxz k
  · exact no hx hz hy hxz.symm hxy.symm k

/-- The edges of the framework are the edges used so far. -/
lemma edges_iff (hV : Body (verts S)) (x y : Vertex S) :
    (edges S).Adj x y ↔ Adj (verts S) x y := by
  have hx := mem_verts.2 x.2
  have hy := mem_verts.2 y.2
  constructor
  · rintro ⟨hne, F, hF, hdim, hxF, hyF⟩
    obtain ⟨l, rfl⟩ := hF ⟨x, hxF⟩
    have hne' : (x : E) ≠ y := fun e => hne (Subtype.ext e)
    refine ⟨hx, hy, hne', l.toLinearMap, le_antisymm (hyF.2 x hxF.1) (hxF.2 y hyF.1), ?_⟩
    intro z hz h1 h2
    refine lt_of_le_of_ne (hxF.2 z (vert_mem hz)) fun e => ?_
    refine not_collinear hV hx hy hz hne' h1.symm h2.symm ?_
    refine Collinear.subset ?_ (collinear_iff_finrank_le_one.2 hdim.le)
    rintro w (rfl | rfl | rfl)
    · exact hxF
    · exact hyF
    · exact ⟨vert_mem hz, fun w hw => (hxF.2 w hw).trans (le_of_eq e.symm)⟩
  · rintro ⟨-, -, hne, c, he, hc⟩
    have hle : ∀ z ∈ hull S, c z ≤ c x := le_hull fun z hz => by
      by_cases h1 : z = x
      · rw [h1]
      by_cases h2 : z = y
      · rw [h2, he]
      exact (hc z hz h1 h2).le
    have hxF : (x : E) ∈ face S c := ⟨vert_mem hx, hle⟩
    have hyF : (y : E) ∈ face S c := ⟨vert_mem hy, fun z hz => he ▸ hle z hz⟩
    refine ⟨fun e => hne (congrArg _ e), face S c, isExposed_face c, le_antisymm ?_ ?_, hxF, hyF⟩
    · refine collinear_iff_finrank_le_one.1 (Collinear.subset (face_subset_segment hx he hc) ?_)
      rw [← convexHull_pair, collinear_iff_finrank_le_one, ← direction_affineSpan,
        affineSpan_convexHull, direction_affineSpan]
      exact collinear_iff_finrank_le_one.1 (collinear_pair ℝ _ _)
    · refine Submodule.one_le_finrank_iff.2 fun h0 => hne ?_
      have := vsub_mem_vectorSpan ℝ hxF hyF
      rw [h0, Submodule.mem_bot] at this
      exact sub_eq_zero.1 this

/-- A facet used so far is a face of dimension `2`. So if the facets are triangles it has three
elements. -/
lemma facet_card (hV : Body (verts S)) (hT : Triangulated S) {f : Finset E}
    (hf : f ∈ facets (verts S)) : f.card = 3 := by
  obtain ⟨c, m, hc, hle, rfl, hcard⟩ := mem_facets.1 hf
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 hcard
  have on : ∀ {p : E}, p ∈ (verts S).filter (fun x => c x = m) → p ∈ face S c := fun {p} hp => by
    rw [Finset.mem_filter] at hp
    exact ⟨vert_mem hp.1, fun q hq => (le_hull hle q hq).trans hp.2.ge⟩
  have val : ∀ p ∈ face S c, c p = m := fun p hp =>
    le_antisymm (le_hull hle p hp.1) ((Finset.mem_filter.1 hx).2 ▸ hp.2 x (on hx).1)
  have dim2 : dim (face S c) = 2 := by
    refine le_antisymm ?_ ?_
    · have h1 : vectorSpan ℝ (face S c) ≤ LinearMap.ker c := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p, hp, q, hq, rfl⟩
        simp [val p hp, val q hq]
      refine (Submodule.finrank_mono h1).trans ?_
      have h3 := c.finrank_range_add_finrank_ker
      have h4 : 0 < finrank ℝ (LinearMap.range c) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
          by_contra h; push Not at h; exact hc (LinearMap.ext h)
        exact ⟨⟨c p, p, rfl⟩, fun e => hp (congrArg Subtype.val e)⟩
      rw [finrank_fin_fun] at h3
      have h5 : finrank ℝ (LinearMap.ker c) ≤ 2 := by omega
      exact h5
    · by_contra hlt
      refine not_collinear hV (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1
        (Finset.mem_filter.1 hz).1 hxy hxz hyz ?_
      refine Collinear.subset ?_ (collinear_iff_finrank_le_one.2
        (Nat.lt_succ_iff.1 (not_le.1 hlt)))
      rintro w (rfl | rfl | rfl)
      exacts [on hx, on hy, on hz]
  refine Eq.trans ?_ (hT _ (isExposed_face c) dim2)
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  rw [Finset.mem_coe]
  exact ⟨fun hp => ⟨on hp, mem_verts.1 (Finset.mem_filter.1 hp).1⟩,
    fun hp => Finset.mem_filter.2 ⟨mem_verts.2 hp.2, val p hp.1⟩⟩

lemma sum_vertices {M : Type*} [AddCommMonoid M] (g : E → M) :
    ∑ x : Vertex S, g x = ∑ x ∈ verts S, g x :=
  (Finset.sum_subtype (verts S) (fun _ => mem_verts) g).symm

/-- geo.rigidity.convex.proof. Dehn's theorem: (a) the edges of a polytope that is not in a plane
carry no stress; (b) if all facets are triangles, the framework is infinitesimally rigid. -/
theorem convex (S : Finset E) (hS : ¬ ∃ a : E, a ≠ 0 ∧ ∃ m, ∀ x ∈ hull S, a ⬝ᵥ x = m) :
    stresses (edges S) (Subtype.val : Vertex S → E) = ⊥ ∧
      (Triangulated S → InfRigid (edges S) (Subtype.val : Vertex S → E)) := by
  have hV := body hS
  have partA : stresses (edges S) (Subtype.val : Vertex S → E) = ⊥ := by
    rw [stresses_eq_bot_iff]
    intro w hw x y
    let ω : E → E → ℝ := fun a b => if h : a ∈ verts S ∧ b ∈ verts S then
      w ⟨a, mem_verts.1 h.1⟩ ⟨b, mem_verts.1 h.2⟩ else 0
    have ev : ∀ a b : Vertex S, ω a b = w a b := fun a b =>
      dite_eq_left ⟨mem_verts.2 a.2, mem_verts.2 b.2⟩
    have hω : Stress (verts S) ω := by
      refine ⟨fun a b => ?_, fun a b h => ?_, fun a ha => ?_⟩
      · by_cases h : a ∈ verts S ∧ b ∈ verts S
        · simp only [ω, h, and_self, dite_true]; exact hw.symm _ _
        · have h' : ¬ (b ∈ verts S ∧ a ∈ verts S) := fun k => h (And.symm k)
          simp only [ω, h, h', dite_false]
      · by_cases h' : a ∈ verts S ∧ b ∈ verts S
        · have e := ev ⟨a, mem_verts.1 h'.1⟩ ⟨b, mem_verts.1 h'.2⟩
          refine (edges_iff hV ⟨a, mem_verts.1 h'.1⟩ ⟨b, mem_verts.1 h'.2⟩).1 ?_
          by_contra k
          exact h (e.trans (hw.off _ _ k))
        · exact absurd (dite_eq_right h') h
      · rw [← sum_vertices fun b => ω a b • (a - b), ← hw.balance ⟨a, mem_verts.1 ha⟩]
        exact Finset.sum_congr rfl fun b _ => by rw [← ev]
    rw [← ev]
    exact stress_zero hV hω x y
  refine ⟨partA, fun hT => ?_⟩
  -- step 4: `3F = 2E` and Euler's formula give `E = 3V - 6`
  obtain ⟨c, hc⟩ := exists_generic (verts S)
  have euler := euler_sum hV hc
  have three := sum_facets hV
  rw [Finset.sum_congr rfl fun f hf => facet_card hV hT hf, Finset.sum_const, smul_eq_mul] at three
  have cardV : Fintype.card (Vertex S) = (verts S).card := by
    rw [Fintype.card_eq_sum_ones, sum_vertices fun _ => 1, Finset.card_eq_sum_ones]
  have cardE : 2 * (edges S).edgeSet.ncard = ∑ v ∈ verts S, deg (verts S) v := by
    rw [← inside_univ, two_mul_inside, ← sum_vertices]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [deg, Finset.card_filter, ← sum_vertices]
    exact Finset.sum_congr rfl fun y _ => if_congr (edges_iff hV x y) rfl rfl
  -- Maxwell's count, part (c)
  have : Nonempty (Vertex S) := by
    rw [← Fintype.card_pos_iff, cardV]; omega
  have hplane : ¬ Maxwell.InHyperplane (Subtype.val : Vertex S → E) := by
    rintro ⟨a, ha, m, h⟩
    refine ha ?_
    have := hV.solid (dotProductBilin ℝ ℝ a) m fun v hv => h ⟨v, mem_verts.1 hv⟩
    ext i
    simpa using LinearMap.congr_fun this (Pi.single i 1)
  obtain ⟨-, ⟨mem, -, -, full, -⟩, partC⟩ :=
    Maxwell.maxwell (edges S) (Subtype.val : Vertex S → E)
  have count := (partC (full hplane)).1
  rw [partA, finrank_bot, cardV] at count
  have zero : finrank ℝ (motions (edges S) (Subtype.val : Vertex S → E) ⧸
      (Maxwell.trivials (Subtype.val : Vertex S → E)).submoduleOf
        (motions (edges S) Subtype.val)) = 0 := by
    norm_num at count
    omega
  intro u hu
  have := Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 zero)
  exact (mem u).1 (Submodule.submoduleOf_eq_top.1 this hu)

end Arche.Lessons.Rigidity.Convex
