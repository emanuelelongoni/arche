import Arche.Lessons.Next.N10Walls.CutCorner
import Arche.Lessons.Next.N10Walls.PolarFaces
import Arche.Lessons.Polytopes.Cyclic

/-! geo.walls.three-counts.proof, the theorem of Steinitz on the numbers of vertices, edges and
facets in space. Step 2, the cut at a corner, is the theorem `cut_corner` of `CutCorner.lean`. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.ThreeCounts
open Polytopes Polytopes.Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 Football
open SharedA SharedB Facets CutCorner

/-- There is a polytope of dimension `3` in `ℝ³` with `V` vertices, `E` edges and `F` facets. -/
def Solid (V E F : ℤ) : Prop := ∃ P : Set (Fin 3 → ℝ), IsPolytope P ∧ dim P = 3 ∧
  (faceNumber P 0 : ℤ) = V ∧ (faceNumber P 1 : ℤ) = E ∧ (faceNumber P 2 : ℤ) = F

section Necessary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- Step 1. Each vertex lies on at least `d` edges, and each edge has two ends. -/
lemma vertices_edges (h : IsPolytope P) : dim P * faceNumber P 0 ≤ 2 * faceNumber P 1 := by
  rw [← edge_sum h, ← sum_const_vert h]
  exact Finset.sum_le_sum fun v hv => edges_ge h (by simpa using hv)

/-- Step 1. A polytope of dimension `2` has at least three vertices. -/
lemma three_vertices (h : IsPolytope P) (two : dim P = 2) : 3 ≤ faceNumber P 0 := by
  classical
  rw [vertex_number h]
  obtain ⟨fin, eq⟩ := (twoDescriptions P).2 h
  by_contra! lt
  have ne : (P.extremePoints ℝ).Nonempty := by
    obtain ⟨v, hv, -⟩ := two_vertices h (by omega)
    exact ⟨v, hv⟩
  have pos := (ncard_pos fin).mpr ne
  have := finrank_vectorSpan_image_finset_le ℝ (id : E → E) fin.toFinset
    (n := (P.extremePoints ℝ).ncard - 1) (by rw [← ncard_eq_toFinset_card _ fin]; omega)
  rw [Finset.image_id, fin.coe_toFinset, ← vectorSpan_hull, ← eq] at this
  rw [dim] at two
  omega

/-- Step 1. So it has at least three edges, each edge of `P` lies in exactly two facets, and
`3 F ≤ 2 E`. -/
lemma facets_edges (h : IsPolytope P) (full : dim P = finrank ℝ E) (three : dim P = 3) :
    3 * faceNumber P 2 ≤ 2 * faceNumber P 1 := by
  have key := twice (finite_level h 2) (finite_level h 1) (fun F K => K ⊆ F) (m := 2) fun K hK => by
    refine Eq.trans ?_ (ridge_two h full hK.1 (by have := hK.2; omega))
    congr 1
    ext G
    refine and_congr_left fun _ => and_congr_right fun _ => ?_
    omega
  rw [faceNumber, faceNumber, ← key, ncard_eq_toFinset_card _ (finite_level h 2), mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun F hF => ?_
  obtain ⟨hF, d⟩ : IsFace P F ∧ dim F = 2 := by simpa using hF
  have pF := face_polytope h hF
  have e : {K | K ∈ {F | IsFace P F ∧ dim F = 1} ∧ K ⊆ F}.ncard = faceNumber F 1 := by
    rw [faceNumber]
    congr 1
    ext K
    have := face_iff h hF K
    simp only [mem_ofPred_eq]
    tauto
  rw [e]
  have h1 := three_vertices pF d
  have h2 := vertices_edges pF
  rw [d] at h2
  omega

end Necessary

lemma nonempty_of_dim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (pos : 0 < dim P) : P.Nonempty := by
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at pos
  omega

/-- A polytope of dimension `3` in `ℝ³` with these numbers of vertices and facets, and with a vertex
that lies on exactly three edges. -/
def Cornered (V F : ℕ) : Prop := ∃ P : Set (Fin 3 → ℝ), IsPolytope P ∧ dim P = 3 ∧
  faceNumber P 0 = V ∧ faceNumber P 2 = F ∧ ∃ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = 3

/-- Step 2, applied `i` times. -/
lemma cut_often {V F : ℕ} (h : Cornered V F) (i : ℕ) : Cornered (V + 2 * i) (F + i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨P, pP, three, rfl', rfl'', v, hv, deg⟩ := ih
    obtain ⟨Q, pQ, d, h0, h2, p, hp, deg'⟩ := cut_corner pP (three.trans (by simp)) three hv deg
    exact ⟨Q, pQ, d, by omega, by omega, p, hp, deg'⟩

/-! Step 3: the pyramid over a polygon with `m` sides. The polygon is a cyclic polytope of dimension
`2` in the plane `z = 0`, and the tip is `(0, 0, 1)`. -/

/-- The plane `z = 0` in space. -/
def flat : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0, x 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' s x := by ext i; fin_cases i <;> simp

lemma flat_inj : Function.Injective flat := fun x y e => by
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The height. -/
def height : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2

/-- The corners of the polygon. -/
noncomputable def corner {m : ℕ} (i : Fin m) : Fin 2 → ℝ := Cyclic.curve 2 (i : ℕ)

/-- The corners of the pyramid: the tip and the corners of the polygon. -/
noncomputable def tip {m : ℕ} : Option (Fin m) → Fin 3 → ℝ
  | none => ![0, 0, 1]
  | some i => move flat 0 (corner i)

lemma height_some {m : ℕ} (i : Fin m) : height (tip (some i)) = 0 := by
  simp [height, tip, move_apply, flat]

lemma height_none {m : ℕ} : height (tip (none : Option (Fin m))) = 1 := by simp [height, tip]

/-- Step 3. The pyramid has `m + 1` vertices and `m + 1` facets, and each vertex of the polygon lies
on exactly three edges: the two of the polygon and the one to the tip. -/
lemma pyramid {m : ℕ} (hm : 3 ≤ m) : Cornered (m + 1) (m + 1) := by
  classical
  have mono : StrictMono fun i : Fin m => ((i : ℕ) : ℝ) := fun i j l => Nat.cast_lt.mpr l
  let C := Cyclic.cyclic 2 fun i : Fin m => ((i : ℕ) : ℝ)
  have pC : IsPolytope C := polytope_range _
  have dC : dim C = 2 := Cyclic.dim_cyclic mono (by omega)
  have vC : C.extremePoints ℝ = range (corner (m := m)) := Cyclic.vertices mono le_rfl
  have iC : Function.Injective (corner (m := m)) := fun i j e => mono.injective (by
    simpa [corner, Cyclic.curve] using congrFun e 0)
  let P := convexHull ℝ (range (tip (m := m)))
  have h : IsPolytope P := polytope_range _
  let B := move flat 0 '' C
  have eB : B = convexHull ℝ (tip '' range (some : Fin m → Option (Fin m))) := by
    have : B = convexHull ℝ (move flat 0 '' range (corner (m := m))) :=
      AffineMap.image_convexHull _ _
    rw [this, ← range_comp, ← range_comp]
    rfl
  -- the polygon and the tip are faces
  have hB : IsFace P B := by
    rw [eB]
    refine face_hull tip ⟨some ⟨0, by omega⟩, mem_range_self _⟩ (-height) 0 ?_ ?_
    · rintro _ ⟨i, rfl⟩
      rw [LinearMap.neg_apply, height_some, neg_zero]
    · rintro (_ | i) hi
      · rw [LinearMap.neg_apply, height_none]
        norm_num
      · exact (hi (mem_range_self i)).elim
  have hT : IsFace P {tip (none : Option (Fin m))} := by
    have := face_hull (tip (m := m)) (S := {none}) (singleton_nonempty _) height 1
      (by rintro _ rfl; exact height_none) (by
        rintro (_ | i) hi
        · exact (hi rfl).elim
        · rw [height_some]
          exact zero_lt_one)
    rwa [image_singleton, convexHull_singleton] at this
  have vB : B.extremePoints ℝ = range fun i : Fin m => tip (some i) := by
    change (move flat 0 '' C).extremePoints ℝ = _
    rw [move_vertices pC flat_inj, vC, ← range_comp]
    rfl
  have dB : dim B = 2 := (move_dim flat_inj 0 C).trans dC
  have pB := face_polytope h hB
  have vB' (i : Fin m) : tip (some i) ∈ P.extremePoints ℝ ∩ B := by
    rw [← face_vertices hB, vB]
    exact mem_range_self i
  have vP : P.extremePoints ℝ = range (tip (m := m)) := extreme_range _ fun o => by
    cases o with
    | none => exact hT
    | some i => exact singleton_face h (vB' i).1
  have inj : Function.Injective (tip (m := m)) := by
    rintro (_ | i) (_ | j) e
    · rfl
    · have := congrArg height e
      rw [height_none, height_some] at this
      exact (one_ne_zero this).elim
    · have := congrArg height e
      rw [height_none, height_some] at this
      exact (zero_ne_one this).elim
    · exact congrArg some (iC (move_inj flat_inj 0 e))
  have low (x) (hx : x ∈ B) : height x = 0 := by
    obtain ⟨y, -, rfl⟩ := hx
    simp [height, move_apply, flat]
  have out : tip (none : Option (Fin m)) ∉ B := fun k => by
    have := low _ k
    rw [height_none] at this
    exact one_ne_zero this
  have tP : tip (none : Option (Fin m)) ∈ P.extremePoints ℝ := vP ▸ mem_range_self _
  have dP : dim P = 3 := by
    have le : dim P ≤ 3 := (Submodule.finrank_le _).trans_eq (by simp)
    have := dim_mono hB.subset
    have : dim B ≠ dim P := fun e => out
      (eq_of_dim h hB (isFace_self ⟨_, tP.1⟩) hB.subset e ▸ tP.1)
    omega
  -- the edges at a corner of the polygon
  have sub (i : Fin m) : edgesAt P (tip (some i)) ⊆
      insert (segment ℝ (tip (some i)) (tip (none : Option (Fin m)))) (edgesAt B (tip (some i))) := by
    intro K hK
    obtain ⟨w, hw, -, rfl⟩ := edge_ends h (vB' i).1 hK
    rw [vP] at hw
    obtain ⟨_ | l, rfl⟩ := hw
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ ?_
      rw [edgesAt_face h hB]
      exact ⟨hK, (convex_polytope pB).segment_subset (vB' i).2 (vB' l).2⟩
  have twoB (i : Fin m) : (edgesAt B (tip (some i))).ncard = 2 :=
    polygon_vertex pB dB (vB ▸ mem_range_self i)
  have ge (i : Fin m) : 3 ≤ (edgesAt P (tip (some i))).ncard := by
    have := edges_ge h (vB' i).1
    omega
  have deg (i : Fin m) : (edgesAt P (tip (some i))).ncard = 3 := by
    refine le_antisymm ((ncard_le_ncard (sub i) ((finite_edges pB _).insert _)).trans ?_) (ge i)
    exact (ncard_insert_le _ _).trans (by rw [twoB])
  have joined (i : Fin m) : Adj P (tip (none : Option (Fin m))) (tip (some i)) := by
    refine ⟨inj.ne (by simp), ?_⟩
    by_contra no
    have : edgesAt P (tip (some i)) ⊆ edgesAt B (tip (some i)) := fun K hK =>
      (sub i hK).resolve_left fun e => no (by rw [segment_symm, ← e]; exact hK.1)
    have := ncard_le_ncard this (finite_edges pB _)
    rw [twoB] at this
    have := ge i
    omega
  have degT : (edgesAt P (tip (none : Option (Fin m)))).ncard = m := by
    rw [← card_ends h tP (isFace_self ⟨_, tP.1⟩) tP.1]
    have : {w | w ∈ P.extremePoints ℝ ∧ Adj P (tip (none : Option (Fin m))) w ∧ w ∈ P} =
        range fun i : Fin m => tip (some i) := by
      ext w
      constructor
      · rintro ⟨hw, a, -⟩
        rw [vP] at hw
        obtain ⟨_ | i, rfl⟩ := hw
        · exact (a.1 rfl).elim
        · exact mem_range_self i
      · rintro ⟨i, rfl⟩
        exact ⟨(vB' i).1, joined i, (vB' i).1.1⟩
    rw [this, ← image_univ, ncard_image_of_injective _ fun i j e => Option.some_injective _ (inj e),
      ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have f0 : faceNumber P 0 = m + 1 := by
    rw [vertex_number h, vP, ← image_univ, ncard_image_of_injective _ inj, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have f1 : 2 * faceNumber P 1 = 4 * m := by
    have e : (finite_vert h).toFinset = Finset.univ.image (tip (m := m)) := by
      ext w
      simp [vP]
    rw [← edge_sum h, e, Finset.sum_image fun _ _ _ _ k => inj k, Fintype.sum_option, degT,
      Finset.sum_congr rfl fun i _ => deg i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  have form := (EulerSweep.euler h ⟨_, tP.1⟩).2.2 dP
  exact ⟨P, h, dP, f0, by omega, _, (vB' ⟨0, by omega⟩).1, deg _⟩

/-- Step 3. The conditions are enough if `V ≥ F`: with `k = 2F - V` cut `V - F` corners of a pyramid
with `k` vertices. -/
lemma enough {V F : ℕ} (h1 : V + 4 ≤ 2 * F) (h2 : F ≤ V) : Cornered V F := by
  have := cut_often (pyramid (m := 2 * F - V - 1) (by omega)) (V - F)
  convert this using 1 <;> omega

/-- Step 4. The polar set exchanges the numbers of vertices and facets. -/
lemma exchange {P : Set (Fin 3 → ℝ)} (h : IsPolytope P) (three : dim P = 3) :
    ∃ Q : Set (Fin 3 → ℝ), IsPolytope Q ∧ dim Q = 3 ∧ faceNumber Q 0 = faceNumber P 2 ∧
      faceNumber Q 2 = faceNumber P 0 := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] ConvexBodies.Polar.V 3 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  have ie : Function.Injective (e : (Fin 3 → ℝ) →ₗ[ℝ] ConvexBodies.Polar.V 3) := e.injective
  have ie' : Function.Injective (e.symm : ConvexBodies.Polar.V 3 →ₗ[ℝ] (Fin 3 → ℝ)) :=
    e.symm.injective
  have id : Function.Injective (LinearMap.id : ConvexBodies.Polar.V 3 →ₗ[ℝ] _) := fun _ _ k => k
  let P₁ := move (e : (Fin 3 → ℝ) →ₗ[ℝ] ConvexBodies.Polar.V 3) 0 '' P
  have h₁ : IsPolytope P₁ := move_polytope h 0
  have d₁ : dim P₁ = 3 := (move_dim ie 0 P).trans three
  obtain ⟨p, h0⟩ := exists_center h₁ (d₁.trans (by simp)) (by simp)
  let P₂ := move LinearMap.id p '' P₁
  have h₂ : IsPolytope P₂ := move_polytope h₁ p
  obtain ⟨h₃, c₃, -⟩ := PolarFaces.part_a (by norm_num) h₂ h0
  refine ⟨move (e.symm : ConvexBodies.Polar.V 3 →ₗ[ℝ] (Fin 3 → ℝ)) 0 '' ConvexBodies.Polar.polar P₂,
    move_polytope h₃ 0, (move_dim ie' 0 _).trans (PolarFaces.full_dim c₃), ?_, ?_⟩
  · rw [move_faceNumber ie', PolarFaces.faceNumber_polar (k := 2) (by norm_num) h₂ h0 rfl,
      move_faceNumber id, move_faceNumber ie]
  · rw [move_faceNumber ie', PolarFaces.faceNumber_polar (k := 0) (by norm_num) h₂ h0 rfl,
      move_faceNumber id, move_faceNumber ie]

/-- geo.walls.three-counts.proof (Steinitz). -/
theorem three_counts (V E F : ℤ) :
    Solid V E F ↔ V - E + F = 2 ∧ V ≤ 2 * F - 4 ∧ F ≤ 2 * V - 4 := by
  constructor
  · rintro ⟨P, h, three, rfl, rfl, rfl⟩
    have form := (EulerSweep.euler h (nonempty_of_dim (by omega))).2.2 three
    have h1 := vertices_edges h
    have h2 := facets_edges h (three.trans (by simp)) three
    rw [three] at h1
    refine ⟨form, ?_, ?_⟩ <;> omega
  · rintro ⟨form, h1, h2⟩
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ V)
    obtain ⟨F, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ F)
    obtain ⟨P, h, three, f0, f2⟩ : ∃ P : Set (Fin 3 → ℝ), IsPolytope P ∧ dim P = 3 ∧
        faceNumber P 0 = V ∧ faceNumber P 2 = F := by
      rcases le_total F V with le | le
      · obtain ⟨P, h, three, f0, f2, -⟩ := enough (by omega) le
        exact ⟨P, h, three, f0, f2⟩
      · obtain ⟨P, h, three, f0, f2, -⟩ := enough (V := F) (F := V) (by omega) le
        obtain ⟨Q, hQ, d, k0, k2⟩ := exchange h three
        exact ⟨Q, hQ, d, k0.trans f2, k2.trans f0⟩
    have := (EulerSweep.euler h (nonempty_of_dim (by omega))).2.2 three
    exact ⟨P, h, three, by omega, by omega, by omega⟩

end Arche.Lessons.Next.N10Walls.ThreeCounts
