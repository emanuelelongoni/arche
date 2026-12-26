import Arche.Lessons.Next.N10Walls.UpperBound
import Arche.Lessons.Next.N10Walls.PolarFaces
import Arche.Lessons.Polytopes.Cyclic

/-! geo.walls.upper-bound-reached.proof: the polar set of a cyclic polytope. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.UpperBoundReached
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Shared2 Football
open SharedA SharedB UpperBoundSimple PolarFaces ConvexBodies.Polar

variable {d n : ℕ} {t : Fin n → ℝ}

/-- The space `ℝᵈ` with the Euclidean length. -/
noncomputable def euc (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] V d :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm : (Fin d → ℝ) →ₗ[ℝ] V d)

lemma euc_inj : Function.Injective (euc d) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective

/-- The cyclic polytope, moved by the vector `p`. -/
noncomputable def moved (t : Fin n → ℝ) (p : V d) : Set (V d) := move (euc d) p '' Cyclic.cyclic d t

lemma curve_inj (mono : StrictMono t) (hd : 1 ≤ d) :
    Function.Injective fun i => Cyclic.curve d (t i) := fun i j e => mono.injective (by
  have := congrFun e ⟨0, by omega⟩
  simpa [Cyclic.curve] using this)

/-- The hull of at most `d + 1` of the points is a simplex, with these points as vertices. -/
lemma hull_vertices (mono : StrictMono t) (hn : d < n) (S : Finset (Fin n)) (hS : S.card ≤ d + 1) :
    (convexHull ℝ ((fun i => Cyclic.curve d (t i)) '' S)).extremePoints ℝ =
      (fun i => Cyclic.curve d (t i)) '' S := by
  have := simplex_vertices (Cyclic.independent (d := d) mono hn S hS)
  have e : range (fun i : S => Cyclic.curve d (t i)) = (fun i => Cyclic.curve d (t i)) '' S := by
    rw [image_eq_range]
    rfl
  rwa [e] at this

/-- A face other than `C` is the hull of `dim F + 1` of the points. -/
lemma face_points (mono : StrictMono t) (hn : d < n) {F : Set (Fin d → ℝ)}
    (hF : IsFace (Cyclic.cyclic d t) F) (small : dim F < d) : ∃ S : Finset (Fin n),
      S.card = dim F + 1 ∧ F = convexHull ℝ ((fun i => Cyclic.curve d (t i)) '' S) := by
  obtain ⟨S, -, ind, rfl⟩ := Cyclic.face_simplex mono hn hF fun e => by
    rw [e, Cyclic.dim_cyclic mono hn] at small
    exact lt_irrefl d small
  have ne : S.Nonempty := by
    by_contra no
    obtain ⟨x, hx⟩ := hF.1
    rw [Finset.not_nonempty_iff_eq_empty.mp no] at hx
    simp at hx
  have pos := Finset.card_pos.mpr ne
  exact ⟨S, by
    rw [dim_hull (p := fun i => Cyclic.curve d (t i)) S ind (k := S.card - 1) (by omega)]
    omega, rfl⟩

/-- Step 2. The cyclic polytope has `n choose k` faces of dimension `k - 1`, if `1 ≤ k ≤ d / 2`. -/
lemma cyclic_count (mono : StrictMono t) (hn : d < n) {k : ℕ} (hk : 1 ≤ k) (small : 2 * k ≤ d) :
    faceNumber (Cyclic.cyclic d t) (k - 1) = n.choose k := by
  classical
  let f : Finset (Fin n) → Set (Fin d → ℝ) := fun S =>
    convexHull ℝ ((fun i => Cyclic.curve d (t i)) '' S)
  let T : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hT (S) : S ∈ T ↔ S.card = k := by simp [T]
  have inj : InjOn f T := by
    intro S hS S' hS' e
    have hS := (hT S).mp hS
    have hS' := (hT S').mp hS'
    have e : (f S).extremePoints ℝ = (f S').extremePoints ℝ := by rw [e]
    simp only [f] at e
    rw [hull_vertices mono hn S (by omega), hull_vertices mono hn S' (by omega)] at e
    exact Finset.coe_injective ((image_injective.mpr (curve_inj mono (by omega))) e)
  have eq : {F | IsFace (Cyclic.cyclic d t) F ∧ dim F = k - 1} = f '' T := by
    ext F
    constructor
    · rintro ⟨hF, dF⟩
      obtain ⟨S, card, rfl⟩ := face_points mono hn hF (by omega)
      exact ⟨S, (hT S).mpr (by omega), rfl⟩
    · rintro ⟨S, hS, rfl⟩
      have hS := (hT S).mp hS
      exact ⟨Cyclic.small_face mono S (Finset.card_pos.mp (by omega)) (by omega),
        dim_hull (p := fun i => Cyclic.curve d (t i)) S
          (Cyclic.independent mono hn S (by omega)) (by omega)⟩
  rw [faceNumber, eq, inj.ncard_image, ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Step 1. The polar polytope `C°` is simple: each of its vertices belongs to a facet of `C`, which
has `d` vertices, and these belong to the facets of `C°` through the vertex. -/
lemma polar_simple (mono : StrictMono t) (hd : 2 ≤ d) (hn : d < n) {p : V d}
    (h0 : (0 : V d) ∈ interior (moved t p)) : IsSimple (polar (moved t p)) := by
  have pC : IsPolytope (Cyclic.cyclic d t) := polytope_range _
  have h : IsPolytope (moved t p) := move_polytope pC p
  have h1 : 1 ≤ d := by omega
  obtain ⟨h', h0', -⟩ := part_a h1 h h0
  have full := full_dim h0'
  refine Simple.isSimple_of_facets h' (full.trans (by simp)) (by omega) fun w hw => ?_
  obtain ⟨F, ⟨hF, dF⟩, eF⟩ := (star_level h1 h h0 (k := d - 1) (l := 0) (by omega)).surjOn
    ((face_dim_zero h' {w}).mpr ⟨w, hw, rfl⟩)
  have proper {K} (hK : IsFace (moved t p) K) (lt : dim K < d) := (proper_iff h h0 hK).mpr lt
  have level := star_level h1 h h0 (k := 0) (l := d - 1) (by omega)
  have eq : facetsAt (polar (moved t p)) w =
      star (moved t p) '' {K | (IsFace (moved t p) K ∧ dim K = 0) ∧ K ⊆ F} := by
    ext G
    constructor
    · rintro ⟨⟨hG, dG⟩, m⟩
      obtain ⟨K, hK, rfl⟩ := level.surjOn (⟨hG, by omega⟩ : IsFace _ G ∧ dim G = d - 1)
      refine ⟨K, ⟨hK, ?_⟩, rfl⟩
      rw [← star_star h1 h h0 hK.1 (proper hK.1 (by have := hK.2; omega)),
        ← star_star h1 h h0 hF (proper hF (by omega))]
      refine star_anti ?_
      rw [eF]
      exact singleton_subset_iff.mpr m
    · rintro ⟨K, ⟨hK, sub⟩, rfl⟩
      obtain ⟨hG, dG⟩ := level.mapsTo hK
      refine ⟨⟨hG, by omega⟩, ?_⟩
      exact star_anti sub (eF ▸ rfl)
  have low : {K | (IsFace (moved t p) K ∧ dim K = 0) ∧ K ⊆ F} ⊆
      {K | IsFace (moved t p) K ∧ dim K = 0} := fun K hK => hK.1
  rw [eq, (level.injOn.mono low).ncard_image, full]
  -- the facet `F` has `d` vertices
  have : {K | (IsFace (moved t p) K ∧ dim K = 0) ∧ K ⊆ F}.ncard = faceNumber F 0 := by
    rw [faceNumber]
    congr 1
    ext K
    have := face_iff h hF K
    simp only [mem_ofPred_eq]
    tauto
  rw [this]
  obtain ⟨F, hF₀, rfl⟩ := (move_face euc_inj p).mp hF
  rw [move_dim euc_inj] at dF
  obtain ⟨S, card, e⟩ := face_points mono hn hF₀ (by omega)
  rw [move_faceNumber euc_inj, vertex_number (face_polytope pC hF₀), e,
    hull_vertices mono hn S (by omega), ncard_image_of_injective _ (curve_inj mono h1),
    ncard_coe_finset]
  omega

/-- Step 3. The sum of the bounds is `n choose k`: both are the coefficient of `x ^ k` in the product
of `(1 - x) ^ (-(d - k + 1))` and `(1 - x) ^ (-(n - d))`. -/
lemma bounds_sum {k : ℕ} (hk : k ≤ d) (hn : d < n) : ∑ j ∈ Finset.range (k + 1),
    (d - j).choose (k - j) * (n - d - 1 + j).choose j = n.choose k := by
  have prod := congrArg (fun u : (PowerSeries ℤ)ˣ => PowerSeries.coeff k (u : PowerSeries ℤ))
    (PowerSeries.invOneSubPow_add (S := ℤ) (d := n - d - 1 + 1) (d - k + 1))
  simp only [Units.val_mul] at prod
  rw [show n - d - 1 + 1 + (d - k + 1) = n - k + 1 by omega, PowerSeries.coeff_mul,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at prod
  simp only [PowerSeries.coeff_mk] at prod
  have cast : ((n.choose k : ℕ) : ℤ) = ((∑ j ∈ Finset.range (k + 1),
      (d - j).choose (k - j) * (n - d - 1 + j).choose j : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Nat.choose_symm (by omega : k ≤ n)]
    rw [show n - k + k = n by omega] at prod
    refine prod.trans (Finset.sum_congr rfl fun j hj => ?_)
    have hj := Finset.mem_range_succ_iff.mp hj
    rw [Nat.cast_mul, mul_comm, show d - k + (k - j) = d - j by omega, Nat.choose_symm_add,
      ← Nat.choose_symm (by omega : k - j ≤ d - j), show d - j - (k - j) = d - k by omega]
  exact (Nat.cast_injective cast).symm

/-- Step 3. For a simple polytope with `f_{d-k} = n choose k` and `k ≤ d / 2` all bounds for
`h_0, ..., h_k` are reached. -/
lemma reached {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (h : IsPolytope Q) (hS : IsSimple Q) (ne : Q.Nonempty) (dQ : dim Q = d) (hn : d < n)
    (facets : {G | IsFacet Q G}.ncard = n) {k : ℕ} (hk : k ≤ d)
    (count : faceNumber Q (d - k) = n.choose k) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (Q.extremePoints ℝ)) (j : ℕ) (hj : j ≤ k) :
    hNumber Q c j = (n - d - 1 + j).choose j := by
  subst dQ
  obtain ⟨⟨a, -⟩, sym⟩ := (dehnSommerville h hS).2 c inj
  have sum : ∑ j ∈ Finset.range (k + 1), (dim Q - j).choose (k - j) * hNumber Q c j =
      n.choose k := by
    rw [← count, a (dim Q - k)]
    refine Finset.sum_bij (fun j _ => dim Q - j) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_range_succ_iff.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj e
      have := Finset.mem_range_succ_iff.mp hi
      have := Finset.mem_range_succ_iff.mp hj
      omega
    · intro i hi
      have := Finset.mem_Icc.mp hi
      exact ⟨dim Q - i, Finset.mem_range_succ_iff.mpr (by omega), by omega⟩
    · intro j hj
      have := Finset.mem_range_succ_iff.mp hj
      rw [← sym j (by omega), ← Nat.choose_symm (by omega : k - j ≤ dim Q - j),
        show dim Q - j - (k - j) = dim Q - k by omega]
  have le : ∀ j ∈ Finset.range (k + 1), (dim Q - j).choose (k - j) * hNumber Q c j ≤
      (dim Q - j).choose (k - j) * (n - dim Q - 1 + j).choose j := fun j hj =>
    Nat.mul_le_mul_left _ (h_le h hS ne inj facets j
      ((Finset.mem_range_succ_iff.mp hj).trans hk))
  have each := (Finset.sum_eq_sum_iff_of_le le).mp (sum.trans (bounds_sum hk hn).symm) j
    (Finset.mem_range_succ_iff.mpr hj)
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) each

/-- geo.walls.upper-bound-reached.proof. The cyclic polytope `C` with `n` vertices in `ℝᵈ` is moved
by a vector `p` such that it contains a small ball around `0`; such a `p` exists. Then `C°` is a
simple polytope of dimension `d` with `n` facets, the bounds for `h_i` with `i ≤ d / 2` are reached,
`C°` has `M(n, d)` vertices, and `C` has `M(n, d)` facets. -/
theorem upper_bound_reached (hd : 2 ≤ d) (hn : d < n) (mono : StrictMono t) :
    (∃ p : V d, (0 : V d) ∈ interior (moved t p)) ∧
    ∀ p : V d, (0 : V d) ∈ interior (moved t p) →
      (IsPolytope (polar (moved t p)) ∧ dim (polar (moved t p)) = d ∧
        IsSimple (polar (moved t p)) ∧ {G | IsFacet (polar (moved t p)) G}.ncard = n) ∧
      (∀ c : V d →ₗ[ℝ] ℝ, InjOn c ((polar (moved t p)).extremePoints ℝ) →
        ∀ i, 2 * i ≤ d → hNumber (polar (moved t p)) c i = (n - d - 1 + i).choose i) ∧
      ((polar (moved t p)).extremePoints ℝ).ncard = bound n d ∧
      {F | IsFacet (moved t p) F}.ncard = bound n d ∧
      {F | IsFacet (Cyclic.cyclic d t) F}.ncard = bound n d := by
  have pC : IsPolytope (Cyclic.cyclic d t) := polytope_range _
  have dC := Cyclic.dim_cyclic (d := d) mono hn
  have h1 : 1 ≤ d := by omega
  have fac {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} (dQ : dim Q = d) :
      {G | IsFacet Q G}.ncard = faceNumber Q (d - 1) := by
    rw [faceNumber]
    congr 1
    ext G
    exact and_congr_right fun _ => by omega
  constructor
  · have p₁ : IsPolytope (move (euc d) 0 '' Cyclic.cyclic d t) := move_polytope pC 0
    obtain ⟨p, hp⟩ := exists_center p₁ ((move_dim euc_inj 0 _).trans (dC.trans (by simp)))
      (by simpa using h1)
    refine ⟨p, ?_⟩
    have e : move LinearMap.id p ∘ move (euc d) 0 = move (euc d) p := funext fun x => by
      simp [move_apply]
    rw [← image_comp, e] at hp
    exact hp
  intro p h0
  have h : IsPolytope (moved t p) := move_polytope pC p
  have dM : dim (moved t p) = d := full_dim h0
  obtain ⟨h', h0', -⟩ := part_a h1 h h0
  have dQ := full_dim h0'
  have ne : (polar (moved t p)).Nonempty := ⟨0, interior_subset h0'⟩
  have hS := polar_simple mono hd hn h0
  have facets : {G | IsFacet (polar (moved t p)) G}.ncard = n := by
    rw [fac dQ, faceNumber_polar h1 h h0 (k := 0) (by omega), moved, move_faceNumber euc_inj,
      vertex_number pC, Cyclic.vertices mono hd, ← image_univ,
      ncard_image_of_injective _ (curve_inj mono h1), ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hi (c : V d →ₗ[ℝ] ℝ) (inj : InjOn c ((polar (moved t p)).extremePoints ℝ)) (i : ℕ)
      (small : 2 * i ≤ d) : hNumber (polar (moved t p)) c i = (n - d - 1 + i).choose i := by
    -- `k` is the largest integer with `k ≤ d / 2`
    refine reached h' hS ne dQ hn facets (k := d / 2) (by omega) ?_ inj i (by omega)
    rw [faceNumber_polar h1 h h0 (k := d / 2 - 1) (by omega), moved, move_faceNumber euc_inj,
      cyclic_count mono hn (by omega) (by omega)]
  have vert : ((polar (moved t p)).extremePoints ℝ).ncard = bound n d := by
    obtain ⟨c, inj⟩ := (dehnSommerville h' hS).1
    rw [vertices_sum h' hS inj, bound, dQ]
    refine Finset.sum_congr rfl fun i le => ?_
    have le := Finset.mem_range_succ_iff.mp le
    rw [h_min h' hS inj (by omega), dQ, hi c inj _ (by omega)]
  have fC : faceNumber (moved t p) (d - 1) = bound n d := by
    rw [← vert, ← vertex_number h', faceNumber_polar h1 h h0 (k := d - 1) (by omega)]
  refine ⟨⟨h', dQ, hS, facets⟩, hi, vert, (fac dM).trans fC, ?_⟩
  rw [fac dC, ← fC, moved, move_faceNumber euc_inj]

end Arche.Lessons.Next.N10Walls.UpperBoundReached
