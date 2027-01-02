import Arche.Lessons.Next.N10Walls.Facets
import Arche.Lessons.ConvexBodies.Polar

/-! The faces of the polar polytope. The space is `V d = EuclideanSpace ℝ (Fin d)`, and `polar` is
the polar set of the certificate of geo.convex-bodies.polar. The theorem `faceNumber_polar` at the
end gives the numbers of faces of the polar polytope. -/

open Set Module
open scoped RealInnerProductSpace
namespace Arche.Lessons.Next.N10Walls.PolarFaces
open Polytopes.Shared Polytopes.TwoDescriptions Polytopes.Faces Polytopes.Sections
open ConvexBodies.Polar SharedA Back

variable {d : ℕ} {P : Set (V d)}

/-- The set `F*` of the points `y` of the polar set with `⟨x, y⟩ = 1` for all `x ∈ F`. -/
def star (P F : Set (V d)) : Set (V d) := {y | y ∈ polar P ∧ ∀ x ∈ F, ⟪x, y⟫ = 1}

/-- The linear function `x ↦ ⟨y, x⟩`. -/
noncomputable def frm (y : V d) : V d →ₗ[ℝ] ℝ := innerₛₗ ℝ y

lemma frm_apply (y x : V d) : frm y x = ⟪y, x⟫ := rfl

/-- Each linear function has this form. -/
lemma exists_frm (f : V d →ₗ[ℝ] ℝ) : ∃ y, frm y = f := by
  refine ⟨(InnerProductSpace.toDual ℝ (V d)).symm (LinearMap.toContinuousLinearMap f), ?_⟩
  ext1 x
  rw [frm_apply, InnerProductSpace.toDual_symm_apply]
  rfl

/-- `P` is given by the inequalities `⟨y, x⟩ ≤ 1` with `y` in a finite set `A`. -/
def Given (P : Set (V d)) (A : Finset (V d)) : Prop :=
  P = poly (fun y : A => frm (y : V d)) fun _ => 1

lemma Given.mem {A : Finset (V d)} (hA : Given P A) (x : V d) : x ∈ P ↔ ∀ y ∈ A, ⟪y, x⟫ ≤ 1 := by
  rw [hA]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y y.2⟩

/-- Step 1. The inequalities with the coefficient vector `0` are left out, and the others are
divided by the right sides, which are positive. -/
lemma exists_given (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) : ∃ A, Given P A := by
  classical
  obtain ⟨m, a, b, eq⟩ := walls h
  have pos (i) (ne : a i ≠ 0) : 0 < b i := by
    have := Facets.strict (eq ▸ h0) ne
    rwa [map_zero] at this
  choose y hy using fun i => exists_frm (a i)
  refine ⟨(Finset.univ.filter fun i => a i ≠ 0).image fun i => (b i)⁻¹ • y i, ?_⟩
  have scale (i) (ne : a i ≠ 0) (x : V d) : ⟪(b i)⁻¹ • y i, x⟫ ≤ 1 ↔ a i x ≤ b i := by
    rw [real_inner_smul_left, inv_mul_le_one₀ (pos i ne), ← frm_apply, hy]
  have zero : (0 : V d) ∈ poly a b := eq ▸ interior_subset h0
  change P = _
  rw [eq]
  ext x
  constructor
  · rintro hx ⟨w, hw⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact (scale i (Finset.mem_filter.mp hi).2 x).mpr (hx i)
  · intro hx i
    by_cases ne : a i = 0
    · have := zero i
      rw [ne] at this ⊢
      exact this
    · exact (scale i ne x).mp (hx ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, ne⟩)⟩)

/-- Step 1. The polar set is the hull `Q` of the `a i`. If `0` were not in `Q`, a half-line would
lie in `P`, which is bounded. So `P = Q°` gives `P° = Q°° = Q`. -/
lemma polar_hull (hd : 1 ≤ d) (h : IsPolytope P) {A : Finset (V d)} (hA : Given P A) :
    polar P = convexHull ℝ (A : Set (V d)) := by
  let Q := convexHull ℝ (A : Set (V d))
  have closed : IsClosed Q := A.finite_toSet.isClosed_convexHull ℝ
  have bd := ((twoDescriptions P).1.mp h).1
  have ray (u : V d) (hu : u ≠ 0) : ¬ ∀ y ∈ A, ⟪y, u⟫ ≤ 0 := by
    intro neg
    obtain ⟨R, hR⟩ := bd.exists_norm_le
    have n0 := norm_pos_iff.mpr hu
    have R0 : 0 ≤ R := (norm_nonneg _).trans
      (hR 0 ((hA.mem 0).mpr fun y _ => by rw [inner_zero_right]; exact zero_le_one))
    have m : ((R + 1) / ‖u‖) • u ∈ P := by
      refine (hA.mem _).mpr fun y hy => ?_
      rw [real_inner_smul_right]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg y hy)).trans zero_le_one
    have := hR _ m
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ n0.ne'] at this
    linarith
  have ne : Q.Nonempty := by
    rw [convexHull_nonempty_iff]
    by_contra no
    have no := not_nonempty_iff_eq_empty.mp no
    have : Nontrivial (V d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    obtain ⟨u, hu⟩ := exists_ne (0 : V d)
    exact ray u hu fun y hy => by
      have : y ∈ (A : Set (V d)) := hy
      rw [no] at this
      exact this.elim
  have zero : (0 : V d) ∈ Q := by
    by_contra out
    obtain ⟨u, hu, c, sep⟩ := (Convex.Separation.separation closed ne (convex_convexHull ℝ _) 0).1 out
    refine ray u hu fun y hy => ?_
    have := sep y (subset_convexHull ℝ _ hy)
    rw [inner_zero_right] at this
    rw [real_inner_comm]
    exact (this.1.trans this.2).le
  have eq : P = polar Q := by
    ext x
    rw [hA.mem]
    constructor
    · intro hx y hy
      have sub : (A : Set (V d)) ⊆ half x := fun z hz => hx z hz
      exact convexHull_min sub (half_convex x) hy
    · exact fun hx y hy => hx y (subset_convexHull ℝ _ hy)
  rw [eq]
  exact bipolar_closed_convex closed (convex_convexHull ℝ _) zero

/-- Step 1. Part (a). -/
lemma part_a (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) :
    IsPolytope (polar P) ∧ (0 : V d) ∈ interior (polar P) ∧ polar (polar P) = P := by
  obtain ⟨A, hA⟩ := exists_given h h0
  have cl : IsClosed P := by
    obtain ⟨m, a, b, eq⟩ := walls h
    exact eq ▸ isClosed_poly a b
  have cpt := Metric.isCompact_of_isClosed_isBounded cl ((twoDescriptions P).1.mp h).1
  exact ⟨⟨A, A.finite_toSet, polar_hull hd h hA⟩, (compact_case cpt h0).2.2,
    bipolar_closed_convex cl (convex_polytope h) (interior_subset h0)⟩

/-- Step 2. Let `F = P_I` with `I = I(x₀)`, not `P` itself. Here `I` is the set `B` of the members
`y` of the list with `⟨y, x₀⟩ = 1`. Then `B` is not empty, and `F*` is the set of the points of `P°`
with `⟨x₀, y⟩ = 1`, and it is the hull of `B`. -/
lemma star_eq (hd : 1 ≤ d) (h : IsPolytope P) {A : Finset (V d)} (hA : Given P A) {F : Set (V d)}
    (hF : IsFace P F) (ne : F ≠ P) : ∃ x₀ ∈ F, ∃ B : Set (V d), B.Nonempty ∧ B ⊆ A ∧
      F = {x | x ∈ P ∧ ∀ y ∈ B, ⟪y, x⟫ = 1} ∧
      dim F + finrank ℝ (Submodule.span ℝ B) = d ∧
      (∀ y ∈ B, ⟪x₀, y⟫ = 1) ∧
      star P F = {y | y ∈ polar P ∧ ⟪x₀, y⟫ = 1} ∧ star P F = convexHull ℝ B := by
  let a : A → V d →ₗ[ℝ] ℝ := fun y => frm (y : V d)
  let b : A → ℝ := fun _ => 1
  have eq : P = poly a b := hA
  have hF' : IsFace (poly a b) F := eq ▸ hF
  obtain ⟨x₀, h₀, e⟩ := face_eq hF'
  have dm := dim_wall (hF'.subset h₀)
  let B : Set (V d) := (↑) '' tight a b x₀
  have memB (y) : y ∈ B ↔ y ∈ A ∧ ⟪y, x₀⟫ = 1 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hy, k⟩
      exact ⟨⟨y, hy⟩, k, rfl⟩
  have eF : F = {x | x ∈ P ∧ ∀ y ∈ B, ⟪y, x⟫ = 1} := by
    rw [e, eq]
    ext x
    exact and_congr_right fun _ =>
      ⟨fun k y hy => k ⟨y, ((memB y).mp hy).1⟩ ((memB y).mp hy).2, fun k y hy => k y ⟨y, hy, rfl⟩⟩
  have neB : B.Nonempty := by
    by_contra no
    refine ne ?_
    rw [eF, not_nonempty_iff_eq_empty.mp no]
    ext x
    simp
  have rank : finrank ℝ (Submodule.span ℝ (a '' tight a b x₀)) = finrank ℝ (Submodule.span ℝ B) := by
    have inj : Function.Injective (innerₛₗ ℝ : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ) := by
      intro y z k
      exact ext_inner_right ℝ fun x => LinearMap.congr_fun k x
    have im : a '' tight a b x₀ = (innerₛₗ ℝ : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ) '' B := by
      rw [← image_comp]
      rfl
    rw [im, ← Submodule.map_span]
    exact (Submodule.equivMapOfInjective _ inj _).finrank_eq.symm
  have one (y) (hy : y ∈ B) : ⟪x₀, y⟫ = 1 := by
    rw [real_inner_comm]
    exact ((memB y).mp hy).2
  have x₀P : x₀ ∈ P := hF.subset h₀
  have s1 : star P F ⊆ {y | y ∈ polar P ∧ ⟪x₀, y⟫ = 1} := fun y hy => ⟨hy.1, hy.2 x₀ h₀⟩
  -- a point of `P°` is a mean of the `a i`, and only those with `i ∈ I` have a weight
  have s2 : {y | y ∈ polar P ∧ ⟪x₀, y⟫ = 1} ⊆ convexHull ℝ B := by
    rintro y ⟨hy, val⟩
    rw [polar_hull hd h hA, Finset.mem_convexHull'] at hy
    obtain ⟨t, pos, sum, rfl⟩ := hy
    have low (z) (hz : z ∈ A) : t z * ⟪x₀, z⟫ ≤ t z := by
      have := (hA.mem x₀).mp x₀P z hz
      rw [real_inner_comm] at this
      exact mul_le_of_le_one_right (pos z hz) this
    have each : ∀ z ∈ A, t z * ⟪x₀, z⟫ = t z := by
      refine (Finset.sum_eq_sum_iff_of_le low).mp ?_
      rw [sum, ← val, inner_sum]
      exact Finset.sum_congr rfl fun z _ => (real_inner_smul_right _ _ _).symm
    have zero (z) (hz : z ∈ A) (n : z ∉ B) : t z = 0 := by
      by_contra k
      refine n ((memB z).mpr ⟨hz, ?_⟩)
      rw [real_inner_comm]
      exact mul_left_cancel₀ k ((each z hz).trans (mul_one _).symm)
    classical
    rw [← Finset.sum_filter_of_ne (p := (· ∈ B)) fun z hz n => by
      by_contra k
      exact n (by rw [zero z hz k, zero_smul])]
    refine (convex_convexHull ℝ B).sum_mem (fun z hz => pos z (Finset.mem_filter.mp hz).1) ?_
      fun z hz => subset_convexHull ℝ _ (Finset.mem_filter.mp hz).2
    rw [Finset.sum_filter_of_ne fun z hz n => by
      by_contra k
      exact n (zero z hz k)]
    exact sum
  have s3 : convexHull ℝ B ⊆ star P F := by
    have cv : Convex ℝ (star P F) := by
      intro y hy z hz s t hs ht st
      refine ⟨polar_convex hy.1 hz.1 hs ht st, fun x hx => ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hy.2 x hx, hz.2 x hx,
        mul_one, mul_one, st]
    refine convexHull_min (fun y hy => ⟨?_, fun x hx => ?_⟩) cv
    · rw [polar_hull hd h hA]
      exact subset_convexHull ℝ _ ((memB y).mp hy).1
    · rw [eF] at hx
      rw [real_inner_comm]
      exact hx.2 y hy
  refine ⟨x₀, h₀, B, neB, fun y hy => ((memB y).mp hy).1, eF, ?_, one,
    Subset.antisymm s1 (s2.trans s3), Subset.antisymm (s1.trans s2) s3⟩
  rw [← e, rank, finrank_euclideanSpace_fin] at dm
  exact dm

/-- Step 2. `F*` is a face of `P°`, the set where `⟨x₀, ·⟩` is largest, and it does not contain
`0`. -/
lemma star_face (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) {F : Set (V d)}
    (hF : IsFace P F) (ne : F ≠ P) : IsFace (polar P) (star P F) ∧ star P F ≠ polar P := by
  obtain ⟨A, hA⟩ := exists_given h h0
  obtain ⟨x₀, h₀, B, ⟨y₀, hy₀⟩, -, -, -, one, eq, hull⟩ := star_eq hd h hA hF ne
  have m : y₀ ∈ star P F := hull ▸ subset_convexHull ℝ _ hy₀
  constructor
  · refine ⟨⟨y₀, m⟩, frm x₀, ?_⟩
    rw [eq]
    ext y
    refine and_congr_right fun hy => ⟨fun k z hz => ?_, fun k => ?_⟩
    · rw [frm_apply, frm_apply, k]
      exact hz x₀ (hF.subset h₀)
    · refine le_antisymm (hy x₀ (hF.subset h₀)) ?_
      have := k y₀ m.1
      rw [frm_apply, frm_apply, one y₀ hy₀] at this
      exact this
  · intro k
    have zero : (0 : V d) ∈ star P F := k ▸ zero_mem_polar
    have := zero.2 x₀ h₀
    rw [inner_zero_right] at this
    exact zero_ne_one this

/-- Step 3. `F** = F`, where the second star belongs to `P°`. -/
lemma star_star (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) {F : Set (V d)}
    (hF : IsFace P F) (ne : F ≠ P) : star (polar P) (star P F) = F := by
  obtain ⟨A, hA⟩ := exists_given h h0
  obtain ⟨x₀, h₀, B, -, -, eF, -, -, -, hull⟩ := star_eq hd h hA hF ne
  ext x
  constructor
  · rintro ⟨hx, k⟩
    rw [(part_a hd h h0).2.2] at hx
    rw [eF]
    exact ⟨hx, fun y hy => k y (hull ▸ subset_convexHull ℝ _ hy)⟩
  · intro hx
    refine ⟨subset_bipolar (hF.subset hx), fun y hy => ?_⟩
    rw [real_inner_comm]
    exact hy.2 x hx

lemma star_anti {F G : Set (V d)} (s : F ⊆ G) : star P G ⊆ star P F :=
  fun _ hy => ⟨hy.1, fun x hx => hy.2 x (s hx)⟩

/-- Step 3. Part (b), the bijection. -/
lemma star_bijOn (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) :
    BijOn (star P) {F | IsFace P F ∧ F ≠ P} {G | IsFace (polar P) G ∧ G ≠ polar P} := by
  obtain ⟨h', h0', bi⟩ := part_a hd h h0
  refine ⟨fun F hF => star_face hd h h0 hF.1 hF.2, fun F hF G hG e => ?_, fun G hG => ?_⟩
  · rw [← star_star hd h h0 hF.1 hF.2, e, star_star hd h h0 hG.1 hG.2]
  · have f := star_face hd h' h0' hG.1 hG.2
    have s := star_star hd h' h0' hG.1 hG.2
    rw [bi] at f s
    exact ⟨star (polar P) G, f, s⟩

/-- Step 4. Points in a hyperplane `⟨x₀, y⟩ = 1` span an affine subspace that does not contain `0`.
Its dimension is one less than that of the linear subspace that they span. -/
lemma rank_affine {B : Set (V d)} (ne : B.Nonempty) {x₀ : V d} (one : ∀ y ∈ B, ⟪x₀, y⟫ = 1) :
    finrank ℝ (vectorSpan ℝ B) + 1 = finrank ℝ (Submodule.span ℝ B) := by
  obtain ⟨p, hp⟩ := ne
  have ker : vectorSpan ℝ B ≤ LinearMap.ker (frm x₀) := by
    rw [vectorSpan, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change frm x₀ (x - y) = 0
    rw [map_sub, frm_apply, frm_apply, one x hx, one y hy, sub_self]
  have p0 : p ≠ 0 := by
    rintro rfl
    have := one 0 hp
    rw [inner_zero_right] at this
    exact zero_ne_one this
  have sup : vectorSpan ℝ B ⊔ Submodule.span ℝ {p} = Submodule.span ℝ B := by
    apply le_antisymm
    · refine sup_le ?_ (Submodule.span_mono (singleton_subset_iff.mpr hp))
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    · rw [Submodule.span_le]
      intro y hy
      have := Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hy hp)
        (Submodule.mem_span_singleton_self (R := ℝ) p)
      rwa [vsub_eq_sub, sub_add_cancel] at this
  have inf : vectorSpan ℝ B ⊓ Submodule.span ℝ {p} = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp h2
    have := ker h1
    rw [LinearMap.mem_ker, map_smul, frm_apply, one p hp, smul_eq_mul, mul_one] at this
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  have := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ B) (Submodule.span ℝ {p})
  rw [sup, inf, finrank_bot, finrank_span_singleton p0, add_zero] at this
  exact this.symm

/-- Step 4. Part (c). -/
lemma star_dim (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) {F : Set (V d)}
    (hF : IsFace P F) (ne : F ≠ P) : dim F + dim (star P F) + 1 = d := by
  obtain ⟨A, hA⟩ := exists_given h h0
  obtain ⟨x₀, h₀, B, neB, -, -, rank, one, -, hull⟩ := star_eq hd h hA hF ne
  have := rank_affine neB one
  rw [hull, dim, dim, Polytopes.Shared2.vectorSpan_hull]
  rw [dim] at rank
  omega

/-- A polytope that contains a ball has the full dimension. -/
lemma full_dim (h0 : (0 : V d) ∈ interior P) : dim P = d := by
  have top := affineSpan_eq_top_of_nonempty_interior
    (⟨0, interior_mono (subset_convexHull ℝ P) h0⟩ : (interior (convexHull ℝ P)).Nonempty)
  rw [dim, ← direction_affineSpan, top, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

/-- A face of a smaller dimension is not `P`, and the converse. -/
lemma proper_iff (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) {F : Set (V d)}
    (hF : IsFace P F) : F ≠ P ↔ dim F < d := by
  have full := full_dim h0
  have self : IsFace P P := isFace_self ⟨0, interior_subset h0⟩
  have le : dim F ≤ dim P := dim_mono hF.subset
  constructor
  · intro ne
    refine lt_of_le_of_ne (le.trans_eq full) fun e => ne ?_
    exact eq_of_dim h hF self hF.subset (e.trans full.symm)
  · intro lt e
    rw [e, full] at lt
    exact lt_irrefl d lt

/-- The faces of dimension `k` belong to the faces of dimension `d - 1 - k` of the polar. -/
lemma star_level (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) {k l : ℕ}
    (kl : k + l + 1 = d) :
    BijOn (star P) {F | IsFace P F ∧ dim F = k} {G | IsFace (polar P) G ∧ dim G = l} := by
  obtain ⟨h', h0', -⟩ := part_a hd h h0
  have bij := star_bijOn hd h h0
  refine ⟨fun F hF => ?_, bij.injOn.mono fun F hF => ?_, fun G hG => ?_⟩
  · have ne := (proper_iff h h0 hF.1).mpr (by have := hF.2; omega)
    have := star_dim hd h h0 hF.1 ne
    exact ⟨(star_face hd h h0 hF.1 ne).1, by have := hF.2; omega⟩
  · exact ⟨hF.1, (proper_iff h h0 hF.1).mpr (by have := hF.2; omega)⟩
  · obtain ⟨F, hF, rfl⟩ := bij.surjOn
      ⟨hG.1, (proper_iff h' h0' hG.1).mpr (by have := hG.2; omega)⟩
    have := star_dim hd h h0 hF.1 hF.2
    exact ⟨F, ⟨hF.1, by have := hG.2; omega⟩, rfl⟩

/-- `f_l(P°) = f_k(P)` for `k + l = d - 1`. -/
theorem faceNumber_polar (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) {k l : ℕ}
    (kl : k + l + 1 = d) : faceNumber (polar P) l = faceNumber P k := by
  have bij := star_level hd h h0 kl
  rw [faceNumber, faceNumber, ← bij.image_eq, bij.injOn.ncard_image]

/-- geo.walls.polar-faces.proof. The parts (a), (b), (c) and the last sentence. That `P` contains a
small ball around `0` is written `0 ∈ interior P`. -/
theorem polar_faces (hd : 1 ≤ d) (h : IsPolytope P) (h0 : (0 : V d) ∈ interior P) :
    (IsPolytope (polar P) ∧ (0 : V d) ∈ interior (polar P) ∧ polar (polar P) = P) ∧
    (BijOn (star P) {F | IsFace P F ∧ F ≠ P} {G | IsFace (polar P) G ∧ G ≠ polar P} ∧
      ∀ F G, IsFace P F → F ≠ P → IsFace P G → G ≠ P → (F ⊆ G ↔ star P G ⊆ star P F)) ∧
    (∀ F, IsFace P F → F ≠ P → dim F + dim (star P F) = d - 1) ∧
    -- facets give vertices, and vertices give facets
    (BijOn (star P) {F | IsFacet P F} {G | ∃ w ∈ (polar P).extremePoints ℝ, G = {w}} ∧
      BijOn (star P) {F | ∃ v ∈ P.extremePoints ℝ, F = {v}} {G | IsFacet (polar P) G}) := by
  obtain ⟨h', h0', bi⟩ := part_a hd h h0
  have fac {Q : Set (V d)} (q0 : (0 : V d) ∈ interior Q) :
      {F | IsFacet Q F} = {F | IsFace Q F ∧ dim F = d - 1} := by
    ext F
    have := full_dim q0
    exact and_congr_right fun _ => by omega
  have ver {Q : Set (V d)} (q : IsPolytope Q) :
      {F | ∃ v ∈ Q.extremePoints ℝ, F = {v}} = {F | IsFace Q F ∧ dim F = 0} := by
    ext F
    exact (face_dim_zero q F).symm
  refine ⟨⟨h', h0', bi⟩, ⟨star_bijOn hd h h0, fun F G hF nF hG nG => ⟨star_anti, fun s => ?_⟩⟩,
    fun F hF ne => ?_, ?_, ?_⟩
  · rw [← star_star hd h h0 hF nF, ← star_star hd h h0 hG nG]
    exact star_anti s
  · have := star_dim hd h h0 hF ne
    omega
  · rw [fac h0, ver h']
    exact star_level hd h h0 (by omega)
  · rw [fac h0', ver h]
    exact star_level hd h h0 (by omega)

end Arche.Lessons.Next.N10Walls.PolarFaces
