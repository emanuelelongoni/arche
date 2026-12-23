import Arche.Lessons.Polytopes.Faces

/-! Sums over the faces of a polytope, and the faces of a plane section. Both proofs of the formula
of Euler and Poincaré use this file for what they take from geo.polytopes.faces. -/

open Set Module
namespace Arche.Lessons.Polytopes.Sections
open Shared TwoDescriptions Walls Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

lemma finite_faces (h : IsPolytope P) : {F | IsFace P F}.Finite := by
  obtain ⟨m, a, b, eq⟩ := walls h
  exact (faces h a b eq).1.2.1

open Classical in
/-- The finite set of the faces. -/
noncomputable def faceSet (P : Set E) : Finset (Set E) :=
  if h : {F | IsFace P F}.Finite then h.toFinset else ∅

lemma mem_faceSet (h : IsPolytope P) {F : Set E} : F ∈ faceSet P ↔ IsFace P F := by
  rw [faceSet, dite_eq_left (finite_faces h)]
  simp

lemma dim_mono {F G : Set E} (h : F ⊆ G) : dim F ≤ dim G :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

/-- A face contains each point of `P` in the affine subspace that it spans. -/
lemma mem_of_span (h : IsPolytope P) {F : Set E} (hF : IsFace P F) {v y : E} (hv : v ∈ F)
    (hy : y ∈ P) (sp : y - v ∈ vectorSpan ℝ F) : y ∈ F := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  obtain ⟨x, hx, eq⟩ := face_eq_wall hF
  rw [eq] at hv sp ⊢
  rw [span_wall (hF.subset hx)] at sp
  refine ⟨hy, fun i hi => ?_⟩
  have := sp i hi
  rwa [map_sub, hv.2 i hi, sub_eq_zero] at this

/-- Only `P` itself has the dimension of `P`, so `f_d = 1`. -/
lemma faceNumber_top (h : IsPolytope P) (ne : P.Nonempty) : faceNumber P (dim P) = 1 := by
  rw [faceNumber, ncard_eq_one]
  refine ⟨P, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨isFace_self ne, rfl⟩)⟩
  rintro F ⟨hF, eq⟩
  obtain ⟨v, hv⟩ := hF.1
  refine Subset.antisymm hF.subset fun y hy => mem_of_span h hF hv hy ?_
  rw [Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hF.subset) eq]
  exact vsub_mem_vectorSpan ℝ hy (hF.subset hv)

/-- The alternating sum of the face numbers is a sum over all faces. -/
lemma alternating (h : IsPolytope P) :
    ∑ k ∈ Finset.range (dim P + 1), (-1 : ℤ) ^ k * faceNumber P k =
      ∑ F ∈ faceSet P, (-1 : ℤ) ^ dim F := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (dim P + 1)) (g := dim)
    fun F hF => Finset.mem_range_succ_iff.mpr (dim_mono ((mem_faceSet h).mp hF).subset)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [faceNumber, ← ncard_coe_finset]
  congr 1
  ext F
  simp [mem_faceSet h]

/-- From the sum over the faces to the face numbers. -/
lemma face_numbers (h : IsPolytope P) (ne : P.Nonempty)
    (one : ∑ F ∈ faceSet P, (-1 : ℤ) ^ dim F = 1) :
    ∑ k ∈ Finset.range (dim P + 1), (-1 : ℤ) ^ k * faceNumber P k = 1 ∧
    faceNumber P (dim P) = 1 ∧
    (dim P = 3 → (faceNumber P 0 : ℤ) - faceNumber P 1 + faceNumber P 2 = 2) := by
  have sum := (alternating h).trans one
  have top := faceNumber_top h ne
  refine ⟨sum, top, fun three => ?_⟩
  rw [three] at sum top
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, top] at sum
  norm_num at sum
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A linear function with different values at finitely many points. -/
lemma generic [Module ℝ E] {V : Set E} (fin : V.Finite) : ∃ u : E →ₗ[ℝ] ℝ, InjOn u V := by
  have := fin.to_subtype
  obtain ⟨u, hu⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : {p : V × V // p.1 ≠ p.2} => (p.1.1 : E) - p.1.2)
    fun p => sub_ne_zero.mpr fun e => p.2 (Subtype.ext e)
  refine ⟨u, fun x hx y hy e => ?_⟩
  by_contra ne
  exact hu ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun e => ne (congrArg Subtype.val e)⟩
    (by rw [map_sub]; exact sub_eq_zero.mpr e)

/-- A face that is not a point has two vertices. -/
lemma two_vertices (h : IsPolytope P) (pos : 0 < dim P) :
    ∃ v ∈ P.extremePoints ℝ, ∃ w ∈ P.extremePoints ℝ, v ≠ w := by
  by_contra! one
  have sub : (P.extremePoints ℝ).Subsingleton := fun v hv w hw => one v hv w hw
  obtain ⟨-, eq⟩ := (twoDescriptions P).2 h
  rcases sub.eq_empty_or_singleton with e | ⟨v, e⟩
  · rw [e, convexHull_empty] at eq
    rw [eq, dim] at pos
    exact pos.ne' (by rw [vectorSpan_empty]; exact finrank_bot ℝ E)
  · rw [e, convexHull_singleton] at eq
    rw [eq, dim_singleton] at pos
    exact pos.ne rfl

/-- A linear function has a highest vertex. -/
lemma highest (h : IsPolytope P) (ne : P.Nonempty) (c : E →ₗ[ℝ] ℝ) :
    ∃ w ∈ P.extremePoints ℝ, ∀ y ∈ P, c y ≤ c w := by
  obtain ⟨y, hy⟩ := ne
  obtain ⟨v, hv, -⟩ := vertex_ge h c hy
  obtain ⟨w, hw, top⟩ := exists_max_image _ c ((twoDescriptions P).2 h).1 ⟨v, hv⟩
  refine ⟨w, hw, fun y hy => ?_⟩
  obtain ⟨x, hx, le⟩ := vertex_ge h c hy
  exact le.trans (top x hx)

/-- A section of a polytope is a polytope. -/
lemma section_polytope (h : IsPolytope P) (u : E →ₗ[ℝ] ℝ) (r : ℝ) :
    IsPolytope (P ∩ {x | u x = r}) := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  refine sub_polytope h inter_subset_left ?_
  rw [← poly_cut]
  exact isPolyhedron_poly _ _

/-- The faces of a face `F` are the faces of `P` in `F`. -/
lemma face_iff (h : IsPolytope P) {F : Set E} (hF : IsFace P F) (G : Set E) :
    IsFace F G ↔ IsFace P G ∧ G ⊆ F := by
  constructor
  · intro hG
    obtain ⟨m, a, b, eq⟩ := walls h
    exact ⟨(faces h a b eq).1.2.2.2 F G hF hG, hG.subset⟩
  · rintro ⟨⟨ne, c, e⟩, sub⟩
    refine ⟨ne, c, Subset.antisymm (fun x hx => ⟨sub hx, fun y hy => ?_⟩) ?_⟩
    · rw [e] at hx
      exact hx.2 y (hF.subset hy)
    · rintro x ⟨hx, top⟩
      obtain ⟨z, hz⟩ := ne
      have k := top z (sub hz)
      rw [e] at hz ⊢
      exact ⟨hF.subset hx, fun y hy => (hz.2 y hy).trans k⟩

/-- So the inner part of a face depends on the face only. -/
lemma innerPart_self (h : IsPolytope P) {F : Set E} (hF : IsFace P F) :
    innerPart P F = innerPart F F := by
  ext x
  refine and_congr_right fun _ => forall_congr' fun G => ?_
  rw [face_iff h hF]
  tauto

/-- The inner part of a face is not empty. -/
lemma inner_nonempty (h : IsPolytope P) {F : Set E} (hF : IsFace P F) :
    (innerPart P F).Nonempty := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  obtain ⟨x, hx, eq⟩ := face_eq_wall hF
  exact ⟨x, (mem_innerPart_iff hF (hF.subset hx)).mpr eq⟩

/-- A segment from a point of a face to a point of its inner part ends with inner points. -/
lemma inner_mix (h : IsPolytope P) {F : Set E} (hF : IsFace P F) {x y : E}
    (hx : x ∈ innerPart P F) (hy : y ∈ F) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    y + t • (x - y) ∈ innerPart P F := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  have xP := hF.subset hx.1
  have eq := (mem_innerPart_iff hF xP).mp hx
  have k := tight_mix xP (eq ▸ hy) h0 h1
  refine (mem_innerPart_iff hF ?_).mpr (by rw [k]; exact eq)
  exact convex_poly.add_smul_sub_mem (hF.subset hy) xP ⟨h0.le, h1⟩

/-- The plane `u = r` meets the inner part of `F` exactly if it lies strictly
between the lowest point `v` and the highest point `w` of `F`. -/
lemma hit_iff (h : IsPolytope P) {u : E →ₗ[ℝ] ℝ} {F : Set E} (hF : IsFace P F) {v w : E}
    (hv : v ∈ F) (hw : w ∈ F) (low : ∀ y ∈ F, u v ≤ u y) (high : ∀ y ∈ F, u y ≤ u w)
    (lt : u v < u w) (r : ℝ) :
    (∃ x ∈ innerPart P F, u x = r) ↔ u v < r ∧ r < u w := by
  have strict (x) (hx : x ∈ innerPart P F) : u v < u x ∧ u x < u w := by
    obtain ⟨m, a, b, rfl⟩ := walls h
    have xP := hF.subset hx.1
    have eq := (mem_innerPart_iff hF xP).mp hx
    obtain ⟨ε, pos, st⟩ := step_dirs xP (sub_mem_dirs (eq ▸ hw) (eq ▸ hv) : w - v ∈ _)
    rw [← eq] at st
    have h1 := high _ (st ε (abs_of_pos pos).le)
    have h2 := low _ (st (-ε) (by rw [abs_neg, abs_of_pos pos]))
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h1 h2
    have := mul_pos pos (sub_pos.mpr lt)
    constructor <;> linarith
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact strict x hx
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := inner_nonempty h hF
    obtain ⟨k1, k2⟩ := strict x hx
    rcases le_or_gt r (u x) with q | q
    · have den : 0 < u x - u v := sub_pos.mpr k1
      refine ⟨_, inner_mix h hF hx hv (t := (r - u v) / (u x - u v))
        (div_pos (sub_pos.mpr h1) den) ((div_le_one den).mpr (by linarith)), ?_⟩
      rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ den.ne']
      ring
    · have den : 0 < u w - u x := sub_pos.mpr k2
      refine ⟨_, inner_mix h hF hx hw (t := (u w - r) / (u w - u x))
        (div_pos (sub_pos.mpr h2) den) ((div_le_one den).mpr (by linarith)), ?_⟩
      rw [map_add, map_smul, map_sub, smul_eq_mul]
      field_simp
      ring

/-- If the plane meets the inner part of `F`, then `F ∩ {u = r}` is a face of the section. Its
inner part is the section of the inner part. -/
lemma section_face (h : IsPolytope P) {u : E →ₗ[ℝ] ℝ} {r : ℝ} {F : Set E} (hF : IsFace P F)
    (hit : ∃ x ∈ innerPart P F, u x = r) :
    IsFace (P ∩ {x | u x = r}) (F ∩ {x | u x = r}) ∧
      innerPart (P ∩ {x | u x = r}) (F ∩ {x | u x = r}) = innerPart P F ∩ {x | u x = r} := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  obtain ⟨x, hx, xr⟩ := hit
  have xP := hF.subset hx.1
  have eq := (mem_innerPart_iff hF xP).mp hx
  have face : IsFace (poly a b ∩ {x | u x = r}) (F ∩ {x | u x = r}) := by
    rw [eq, ← poly_cut, ← wall_cut xr]
    exact isFace_wall ⟨x, mem_wall_tight (by rw [poly_cut]; exact ⟨xP, xr⟩)⟩
  refine ⟨face, ?_⟩
  ext y
  have key (hy : y ∈ poly a b) (yr : u y = r) :
      y ∈ innerPart (poly a b ∩ {x | u x = r}) (F ∩ {x | u x = r}) ↔ y ∈ innerPart (poly a b) F := by
    have yQ : y ∈ poly (cutA a u) (cutB b r) := by rw [poly_cut]; exact ⟨hy, yr⟩
    rw [mem_innerPart_iff hF hy]
    rw [← poly_cut] at face ⊢
    rw [mem_innerPart_iff face yQ, wall_cut yr]
    constructor
    · intro e
      have h1 : x ∈ wall a b (tight a b y) := (e.subset ⟨hx.1, xr⟩).1
      have h2 : y ∈ F := (e.symm.subset ⟨mem_wall_tight hy, yr⟩).1
      rw [eq] at h2 ⊢
      rw [Subset.antisymm (a := tight a b x) (b := tight a b y) h2.2 h1.2]
    · rintro rfl
      rfl
  constructor
  · intro k
    have m := k.1
    exact ⟨(key (hF.subset m.1) m.2).mp k, m.2⟩
  · rintro ⟨k, yr⟩
    exact (key (hF.subset k.1) yr).mpr k

/-- The dimension of the section of a face goes down by one, if `u` is not constant on the face. -/
lemma section_dim (h : IsPolytope P) {u : E →ₗ[ℝ] ℝ} {r : ℝ} {F : Set E} (hF : IsFace P F)
    (hit : ∃ x ∈ innerPart P F, u x = r) (var : ∃ y ∈ F, ∃ z ∈ F, u y ≠ u z) :
    dim (F ∩ {x | u x = r}) + 1 = dim F := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  obtain ⟨x, hx, xr⟩ := hit
  have xP := hF.subset hx.1
  have xQ : x ∈ poly (cutA a u) (cutB b r) := by rw [poly_cut]; exact ⟨xP, xr⟩
  have eq := (mem_innerPart_iff hF xP).mp hx
  obtain ⟨y, hy, z, hz, ne⟩ := var
  rw [eq] at hy hz ⊢
  rw [← wall_cut xr, dim, dim, span_wall xQ, span_wall xP, dirs_cut xr]
  let D := dirs a (tight a b x)
  let f := u.domRestrict D
  have sur : Function.Surjective f := by
    refine LinearMap.surjective fun z0 => ne (sub_eq_zero.mp ?_)
    rw [← map_sub]
    exact congr($z0 ⟨y - z, sub_mem_dirs hy hz⟩)
  have rk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_self] at rk
  have : finrank ℝ (LinearMap.ker f) = finrank ℝ (D ⊓ LinearMap.ker u : Submodule ℝ E) := by
    rw [← Submodule.finrank_map_subtype_eq D (LinearMap.ker f), LinearMap.ker_domRestrict]
    rw [Submodule.map_comap_subtype]
  change finrank ℝ (D ⊓ LinearMap.ker u : Submodule ℝ E) + 1 = finrank ℝ D
  omega

/-- The faces of a section are the sections of the faces whose inner part meets the plane, each
once. -/
lemma section_sum (h : IsPolytope P) (u : E →ₗ[ℝ] ℝ) (r : ℝ) (f : Set E → ℤ) [DecidablePred
    fun F : Set E => ∃ x ∈ innerPart P F, u x = r] :
    ∑ G ∈ faceSet (P ∩ {x | u x = r}), f G =
      ∑ F ∈ faceSet P with ∃ x ∈ innerPart P F, u x = r, f (F ∩ {x | u x = r}) := by
  symm
  refine Finset.sum_bij (fun F _ => F ∩ {x | u x = r}) ?_ ?_ ?_ fun _ _ => rfl
  · intro F hF
    obtain ⟨hF, hit⟩ := Finset.mem_filter.mp hF
    exact (mem_faceSet (section_polytope h u r)).mpr
      (section_face h ((mem_faceSet h).mp hF) hit).1
  · intro F hF G hG eq
    obtain ⟨hF, hit⟩ := Finset.mem_filter.mp hF
    obtain ⟨hG, hit'⟩ := Finset.mem_filter.mp hG
    have hF := (mem_faceSet h).mp hF
    have hG := (mem_faceSet h).mp hG
    have e1 := (section_face h hF hit).2
    have e2 := (section_face h hG hit').2
    have eq : F ∩ {x | u x = r} = G ∩ {x | u x = r} := eq
    rw [eq, e2] at e1
    obtain ⟨x, hx, xr⟩ := hit
    have hx' := (e1.symm.subset ⟨hx, xr⟩).1
    obtain ⟨m, a, b, rfl⟩ := walls h
    have xP := hF.subset hx.1
    rw [(mem_innerPart_iff hF xP).mp hx, (mem_innerPart_iff hG xP).mp hx']
  · intro G hG
    have hG := (mem_faceSet (section_polytope h u r)).mp hG
    obtain ⟨x, hx⟩ := inner_nonempty (section_polytope h u r) hG
    have xQ := hG.subset hx.1
    obtain ⟨m, a, b, rfl⟩ := walls h
    have hF := isFace_wall ⟨x, mem_wall_tight xQ.1⟩
    refine ⟨wall a b (tight a b x), Finset.mem_filter.mpr ⟨(mem_faceSet h).mpr hF,
      x, (mem_innerPart_iff hF xQ.1).mpr rfl, xQ.2⟩, ?_⟩
    rw [← poly_cut] at hG hx xQ
    rw [(mem_innerPart_iff hG xQ).mp hx, wall_cut]
    rw [poly_cut] at xQ
    exact xQ.2

end Arche.Lessons.Polytopes.Sections
