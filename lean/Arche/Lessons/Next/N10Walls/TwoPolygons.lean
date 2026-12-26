import Arche.Lessons.Next.N10Walls.Pairs
import Arche.Lessons.Next.N10Walls.ThreeCounts
import Arche.Lessons.Next.N10Walls.EightWalls

/-! x.geo.walls.two-polygons.solution: the set of the pairs `(x, y)` with `x` in one polygon and `y` in
another. A polygon is a polytope of dimension `2` in a space of dimension `2`, and its sides are its
facets. The space `ℝ⁴` is the product of the two planes. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.TwoPolygons
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Football
open SharedA SharedB Facets Simple UpperBoundSimple Pairs

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {A : Set E} {B : Set E'}

section Lists
variable {ι κ : Type*} (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (a' : κ → E' →ₗ[ℝ] ℝ) (b' : κ → ℝ)

/-- The inequalities for `x` and those for `y`, as inequalities for `(x, y)`. -/
def both : ι ⊕ κ → (E × E') →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => a i ∘ₗ LinearMap.fst ℝ E E') fun i => a' i ∘ₗ LinearMap.snd ℝ E E'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Step 1. All these inequalities together describe the product. -/
lemma poly_both : poly (both a a') (Sum.elim b b') = poly a b ×ˢ poly a' b' := by
  ext x
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h, k⟩ (i | i)
    · exact h i
    · exact k i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Step 1. None of them is superfluous. If `x` violates only one of those for `A`, then `(x, y)` with
`y ∈ B` violates only this one. -/
lemma both_irredundant (neA : (poly a b).Nonempty) (neB : (poly a' b').Nonempty)
    (irr : Irredundant a b) (irr' : Irredundant a' b') :
    Irredundant (both a a') (Sum.elim b b') := by
  obtain ⟨p, hp⟩ := neA
  obtain ⟨q, hq⟩ := neB
  rintro (i | i)
  · obtain ⟨x, hx, low⟩ := irr.point i
    refine ⟨fun z hz j _ => hz j, fun s => hx.not_ge ?_⟩
    refine s (a := (x, q)) (fun j hj => ?_) (.inl i)
    rcases j with j | j
    · exact low j fun e => hj (e ▸ rfl)
    · exact hq j
  · obtain ⟨y, hy, low⟩ := irr'.point i
    refine ⟨fun z hz j _ => hz j, fun s => hy.not_ge ?_⟩
    refine s (a := (p, y)) (fun j hj => ?_) (.inr i)
    rcases j with j | j
    · exact hp j
    · exact low j fun e => hj (e ▸ rfl)

end Lists

/-- The facet of the product that belongs to a side `F` of `A`. -/
def first {E E' : Type*} (B : Set E') (F : Set E) : Set (E × E') := F ×ˢ B

/-- The facet of the product that belongs to a side `G` of `B`. -/
def second {E E' : Type*} (A : Set E) (G : Set E') : Set (E × E') := A ×ˢ G

lemma first_inj {E E' : Type*} {B : Set E'} (ne : B.Nonempty) :
    Function.Injective (first (E := E) B) := fun F G e => by
  rw [← fst_image_prod F ne, ← fst_image_prod G ne]
  exact congrArg (image Prod.fst) e

lemma second_inj {E E' : Type*} {A : Set E} (ne : A.Nonempty) :
    Function.Injective (second (E' := E') A) := fun F G e => by
  rw [← snd_image_prod ne F, ← snd_image_prod ne G]
  exact congrArg (image Prod.snd) e

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The two kinds are different. -/
lemma first_ne_second (neB : B.Nonempty) {F : Set E} (hF : IsFacet A F) {G : Set E'}
    (hG : IsFacet B G) : first B F ≠ second A G := fun e => by
  have : F = A := by
    rw [← fst_image_prod F neB, ← fst_image_prod A hG.1.1]
    exact congrArg (image Prod.fst) e
  have d := hF.2
  rw [this] at d
  omega

omit [FiniteDimensional ℝ E] in
lemma nonempty_of_dim {P : Set E} (two : dim P = 2) : P.Nonempty := by
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at two
  omega

/-- Step 1. The product is a polytope of dimension `4`, and its facets are the sets `F × B` for the
sides `F` of `A` and the sets `A × G` for the sides `G` of `B`. -/
lemma product (hE : finrank ℝ E = 2) (hE' : finrank ℝ E' = 2) (hA : IsPolytope A) (dA : dim A = 2)
    (hB : IsPolytope B) (dB : dim B = 2) : IsPolytope (A ×ˢ B) ∧ dim (A ×ˢ B) = 4 ∧
      {G | IsFacet (A ×ˢ B) G} = first B '' {F | IsFacet A F} ∪ second A '' {G | IsFacet B G} := by
  have neA := nonempty_of_dim dA
  have neB := nonempty_of_dim dB
  have bA := (twoDescriptions A).1.mp hA
  have bB := (twoDescriptions B).1.mp hB
  have four : finrank ℝ (E × E') = 4 := by rw [finrank_prod, hE, hE']
  have d : dim (A ×ˢ B) = 4 := by
    rw [dim, vectorSpan_prod_eq neA neB, span_top (dA.trans hE.symm), span_top (dB.trans hE'.symm),
      Submodule.prod_top, finrank_top, four]
  obtain ⟨m, a, b, eA, irr⟩ := exists_irredundant bA.2
  obtain ⟨m', a', b', eB, irr'⟩ := exists_irredundant bB.2
  have eq : A ×ˢ B = poly (both a a') (Sum.elim b b') := by rw [poly_both, ← eA, ← eB]
  have h : IsPolytope (A ×ˢ B) :=
    (twoDescriptions _).1.mpr ⟨bA.1.prod bB.1, eq ▸ isPolyhedron_poly _ _⟩
  refine ⟨h, d, ?_⟩
  have fA := (facets 2 hE (by norm_num) a b (eA ▸ hA) (eA ▸ dA) irr).1.1
  have fB := (facets 2 hE' (by norm_num) a' b' (eB ▸ hB) (eB ▸ dB) irr').1.1
  have fP := (facets 4 four (by norm_num) _ _ (eq ▸ h) (eq ▸ d)
    (both_irredundant a b a' b' (eA ▸ neA) (eB ▸ neB) irr irr')).1.1
  rw [← eA] at fA
  rw [← eB] at fB
  rw [← eq] at fP
  rw [fP, fA, fB, ← range_comp, ← range_comp, ← Sum.elim_range]
  congr 1
  funext i
  ext x
  rcases i with i | i
  · change (x ∈ A ×ˢ B ∧ a i x.1 = b i) ↔ ((x.1 ∈ A ∧ a i x.1 = b i) ∧ x.2 ∈ B)
    rw [mem_prod]
    tauto
  · change (x ∈ A ×ˢ B ∧ a' i x.2 = b' i) ↔ (x.1 ∈ A ∧ x.2 ∈ B ∧ a' i x.2 = b' i)
    rw [mem_prod]
    tauto

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The number of the members of two families of facets of the two kinds. -/
lemma card_kinds (neA : A.Nonempty) (neB : B.Nonempty) {S : Set (Set E)} {T : Set (Set E')}
    (fS : S.Finite) (fT : T.Finite) (hS : ∀ F ∈ S, IsFacet A F) (hT : ∀ G ∈ T, IsFacet B G) :
    (first B '' S ∪ second A '' T).ncard = S.ncard + T.ncard := by
  rw [ncard_union_eq ?_ (fS.image _) (fT.image _), ncard_image_of_injective _ (first_inj neB),
    ncard_image_of_injective _ (second_inj neA)]
  rw [disjoint_left]
  rintro _ ⟨F, hF, rfl⟩ ⟨G, hG, e⟩
  exact first_ne_second neB (hS F hF) (hT G hG) e.symm

/-- Each corner of a polygon lies on two sides. -/
lemma sides_at {P : Set E} (h : IsPolytope P) (two : dim P = 2) {v : E}
    (hv : v ∈ P.extremePoints ℝ) : (facetsAt P v).ncard = 2 := by
  rw [← polygon_vertex h two hv]
  congr 1
  ext F
  rw [facetsAt, mem_ofPred_eq, IsFacet, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => by omega

/-- A polygon has as many corners as sides. -/
lemma corners_sides {P : Set E} (h : IsPolytope P) (two : dim P = 2) :
    faceNumber P 0 = {F | IsFacet P F}.ncard := by
  rw [← polygon h two, faceNumber]
  congr 1
  ext F
  exact and_congr_right fun _ => by omega

/-- Step 1. At a vertex `(x, y)` there are two facets of each kind, so the product is simple. -/
lemma product_simple (hE : finrank ℝ E = 2) (hE' : finrank ℝ E' = 2) (hA : IsPolytope A)
    (dA : dim A = 2) (hB : IsPolytope B) (dB : dim B = 2) : IsSimple (A ×ˢ B) := by
  obtain ⟨h, d, fac⟩ := product hE hE' hA dA hB dB
  refine isSimple_of_facets h (by rw [d, finrank_prod, hE, hE']) (by omega) ?_
  rintro ⟨x, y⟩ hv
  rw [extremePoints_prod] at hv
  have eq : facetsAt (A ×ˢ B) (x, y) = first B '' facetsAt A x ∪ second A '' facetsAt B y := by
    ext G
    have : IsFacet (A ×ˢ B) G ↔ G ∈ first B '' {F | IsFacet A F} ∪ second A '' {G | IsFacet B G} := by
      rw [← fac]
      rfl
    change IsFacet (A ×ˢ B) G ∧ (x, y) ∈ G ↔ _
    rw [this]
    constructor
    · rintro ⟨⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩, m⟩
      · exact .inl ⟨F, ⟨hF, m.1⟩, rfl⟩
      · exact .inr ⟨F, ⟨hF, m.2⟩, rfl⟩
    · rintro (⟨F, ⟨hF, m⟩, rfl⟩ | ⟨F, ⟨hF, m⟩, rfl⟩)
      · exact ⟨.inl ⟨F, hF, rfl⟩, m, hv.2.1⟩
      · exact ⟨.inr ⟨F, hF, rfl⟩, hv.1.1, m⟩
  have fA : (facetsAt A x).Finite := (finite_facets hA).subset fun _ k => k.1
  have fB : (facetsAt B y).Finite := (finite_facets hB).subset fun _ k => k.1
  rw [eq, card_kinds ⟨x, hv.1.1⟩ ⟨y, hv.2.1⟩ fA fB (fun _ k => k.1) (fun _ k => k.1), sides_at hA dA hv.1,
    sides_at hB dB hv.2, d]

/-- Step 2. Two sides of a polygon have a common point exactly if they have a common corner, and there
are `a` pairs of neighbours. So `(a choose 2) - a` pairs of sides do not meet. -/
lemma polygon_apart {P : Set E} (h : IsPolytope P) (two : dim P = 2) :
    {F | IsFacet P F}.ncard + (apart P).ncard = {F | IsFacet P F}.ncard.choose 2 := by
  rw [← ridges_pairs h (by omega) fun v hv => (polygon_vertex h two hv).trans two.symm,
    ← corners_sides h two, faceNumber]
  congr 2
  ext F
  exact and_congr_right fun _ => by omega

/-- Step 2. A facet of the first kind and one of the second kind always meet, and two facets of one
kind meet exactly if the sides do. So the pairs that do not meet come from the pairs of sides of `A`
and of `B` that do not meet. -/
lemma product_apart (hE : finrank ℝ E = 2) (hE' : finrank ℝ E' = 2) (hA : IsPolytope A)
    (dA : dim A = 2) (hB : IsPolytope B) (dB : dim B = 2) :
    (apart (A ×ˢ B)).ncard = (apart A).ncard + (apart B).ncard := by
  obtain ⟨h, d, fac⟩ := product hE hE' hA dA hB dB
  have neA := nonempty_of_dim dA
  have neB := nonempty_of_dim dB
  have i1 := first_inj (E := E) neB
  have i2 := second_inj (E' := E') neA
  have pair1 (F F' : Set E) :
      (⋂₀ (first B '' {F, F'})).Nonempty ↔ (⋂₀ ({F, F'} : Set (Set E))).Nonempty := by
    rw [image_pair, sInter_pair, sInter_pair, first, first, prod_inter_prod, inter_self,
      prod_nonempty_iff]
    exact and_iff_left neB
  have pair2 (G G' : Set E') :
      (⋂₀ (second A '' {G, G'})).Nonempty ↔ (⋂₀ ({G, G'} : Set (Set E'))).Nonempty := by
    rw [image_pair, sInter_pair, sInter_pair, second, second, prod_inter_prod, inter_self,
      prod_nonempty_iff]
    exact and_iff_right neA
  have mixed {F : Set E} {G : Set E'} (hF : IsFacet A F) (hG : IsFacet B G) :
      (first B F ∩ second A G).Nonempty := by
    obtain ⟨x, hx⟩ := hF.1.1
    obtain ⟨y, hy⟩ := hG.1.1
    exact ⟨(x, y), ⟨hx, hG.1.subset hy⟩, hF.1.subset hx, hy⟩
  have eq : apart (A ×ˢ B) = image (first B) '' apart A ∪ image (second A) '' apart B := by
    ext s
    constructor
    · rintro ⟨⟨sub, card⟩, no⟩
      rw [fac] at sub
      obtain ⟨X, Y, ne, rfl⟩ := ncard_eq_two.mp card
      rcases sub (mem_insert X {Y}) with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩ <;>
        rcases sub (mem_insert_of_mem _ rfl : Y ∈ _) with ⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩
      · rw [← image_pair, pair1] at no
        exact .inl ⟨{F, G}, ⟨⟨pair_subset hF hG, ncard_pair fun e => ne (e ▸ rfl)⟩, no⟩, image_pair ..⟩
      · exact (no (by rw [sInter_pair]; exact mixed hF hG)).elim
      · exact (no (by rw [sInter_pair, inter_comm]; exact mixed hG hF)).elim
      · rw [← image_pair, pair2] at no
        exact .inr ⟨{F, G}, ⟨⟨pair_subset hF hG, ncard_pair fun e => ne (e ▸ rfl)⟩, no⟩, image_pair ..⟩
    · rintro (⟨t, ⟨⟨sub, card⟩, no⟩, rfl⟩ | ⟨t, ⟨⟨sub, card⟩, no⟩, rfl⟩)
      · refine ⟨⟨?_, by rw [ncard_image_of_injective _ i1, card]⟩, ?_⟩
        · rw [fac]
          exact (image_mono sub).trans subset_union_left
        · obtain ⟨F, G, -, rfl⟩ := ncard_eq_two.mp card
          rwa [pair1]
      · refine ⟨⟨?_, by rw [ncard_image_of_injective _ i2, card]⟩, ?_⟩
        · rw [fac]
          exact (image_mono sub).trans subset_union_right
        · obtain ⟨F, G, -, rfl⟩ := ncard_eq_two.mp card
          rwa [pair2]
  have fA : (apart A).Finite := (finite_pairs hA).subset fun _ k => k.1
  have fB : (apart B).Finite := (finite_pairs hB).subset fun _ k => k.1
  rw [eq, ncard_union_eq ?_ (fA.image _) (fB.image _), ncard_image_of_injective _ i1.image_injective,
    ncard_image_of_injective _ i2.image_injective]
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  obtain ⟨F, hF⟩ : s.Nonempty := nonempty_of_ncard_ne_zero (by rw [hs.1.2]; norm_num)
  have m : first B F ∈ second A '' t := e ▸ mem_image_of_mem _ hF
  obtain ⟨G, hG, e⟩ := m
  exact first_ne_second neB (hs.1.1 hF) (ht.1.1 hG) e.symm

/-- The numbers of vertices of the polytopes of dimension `4` in `ℝ⁴` with `n` facets. -/
def counts (n : ℕ) : Set ℕ := {k | ∃ Q : Set (EuclideanSpace ℝ (Fin 4)), IsPolytope Q ∧ dim Q = 4 ∧
  {G | IsFacet Q G}.ncard = n ∧ (Q.extremePoints ℝ).ncard = k}

/-- Step 2, by geo.walls.upper-bound and geo.walls.upper-bound-reached. -/
lemma greatest {n : ℕ} (hn : 4 < n) : IsGreatest (counts n) (n * (n - 3) / 2) := by
  rw [← UpperBound.bound_four hn]
  constructor
  · have mono : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i j l => Nat.cast_lt.mpr l
    obtain ⟨⟨p, h0⟩, all⟩ := UpperBoundReached.upper_bound_reached (d := 4) (by norm_num) hn mono
    obtain ⟨⟨h, d, -, f⟩, -, v, -⟩ := all p h0
    exact ⟨_, h, d, f, v⟩
  · rintro k ⟨Q, h, d, f, rfl⟩
    have dim4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
    obtain ⟨a, b, rfl⟩ := EightWalls.n_walls h (d.trans dim4.symm) (by simp) f
    exact (UpperBound.upper_bound (by norm_num) hn).2.2.1 dim4 a b h d

/-- x.geo.walls.two-polygons.solution. `A` is a polygon with `a` sides and `B` one with `b` sides. (a)
The product is a simple polytope of dimension `4` with `a + b` facets and `a b` vertices. (b) The
number of its vertices is smaller than `n (n - 3) / 2` with `n = a + b` by
`a (a - 3) / 2 + b (b - 3) / 2`; the number `n (n - 3) / 2` is the largest one for polytopes of
dimension `4` with `n` facets; and the product reaches the largest number exactly for `a = b = 3`. -/
theorem two_polygons (hE : finrank ℝ E = 2) (hE' : finrank ℝ E' = 2)
    (hA : IsPolytope A) (dA : dim A = 2) (hB : IsPolytope B) (dB : dim B = 2) {a b : ℕ}
    (ha : {F | IsFacet A F}.ncard = a) (hb : {F | IsFacet B F}.ncard = b) :
    (IsPolytope (A ×ˢ B) ∧ dim (A ×ˢ B) = 4 ∧ IsSimple (A ×ˢ B) ∧
      {G | IsFacet (A ×ˢ B) G}.ncard = a + b ∧ ((A ×ˢ B).extremePoints ℝ).ncard = a * b) ∧
    ((((A ×ˢ B).extremePoints ℝ).ncard : ℚ) =
        ((a + b : ℕ) : ℚ) * (((a + b : ℕ) : ℚ) - 3) / 2 - (a * (a - 3) / 2 + b * (b - 3) / 2) ∧
      IsGreatest (counts (a + b)) ((a + b) * (a + b - 3) / 2) ∧
      (IsGreatest (counts (a + b)) ((A ×ˢ B).extremePoints ℝ).ncard ↔ a = 3 ∧ b = 3)) := by
  obtain ⟨h, d, fac⟩ := product hE hE' hA dA hB dB
  have hS := product_simple hE hE' hA dA hB dB
  have n : {G | IsFacet (A ×ˢ B) G}.ncard = a + b := by
    rw [fac, card_kinds (nonempty_of_dim dA) (nonempty_of_dim dB) (finite_facets hA) (finite_facets hB)
      (fun _ k => k) (fun _ k => k), ha, hb]
  have vert : ((A ×ˢ B).extremePoints ℝ).ncard = a * b := by
    rw [extremePoints_prod, ncard_prod, ← vertex_number hA, ← vertex_number hB, corners_sides hA dA,
      corners_sides hB dB, ha, hb]
  have a3 : 3 ≤ a := by
    rw [← ha, ← corners_sides hA dA]
    exact ThreeCounts.three_vertices hA dA
  have b3 : 3 ≤ b := by
    rw [← hb, ← corners_sides hB dB]
    exact ThreeCounts.three_vertices hB dB
  have qA : ((apart A).ncard : ℚ) = a * (a - 3) / 2 := by
    have := congrArg (Nat.cast (R := ℚ)) (polygon_apart hA dA)
    rw [ha, Nat.cast_choose_two] at this
    push_cast at this
    linarith
  have qB : ((apart B).ncard : ℚ) = b * (b - 3) / 2 := by
    have := congrArg (Nat.cast (R := ℚ)) (polygon_apart hB dB)
    rw [hb, Nat.cast_choose_two] at this
    push_cast at this
    linarith
  have less := pairs h d hS n (product_apart hE hE' hA dA hB dB)
  rw [Nat.cast_add (apart A).ncard, qA, qB] at less
  have top := greatest (n := a + b) (by omega)
  have cast : (((a + b) * (a + b - 3) / 2 : ℕ) : ℚ) = ((a + b : ℕ) : ℚ) * (((a + b : ℕ) : ℚ) - 3) / 2 := by
    rw [Nat.cast_div _ (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
    · norm_num
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a + b by omega)
      rw [hk, Nat.add_sub_cancel_left]
      rcases Nat.even_or_odd k with e | e
      · exact (e.mul_left _).two_dvd
      · exact ((Odd.add_odd (by decide) e).mul_right _).two_dvd
  refine ⟨⟨h, d, hS, n, vert⟩, less, top, fun g => ?_, ?_⟩
  · have e := congrArg (Nat.cast (R := ℚ)) (g.unique top)
    rw [cast, less] at e
    have a3 : (3 : ℚ) ≤ a := by exact_mod_cast a3
    have b3 : (3 : ℚ) ≤ b := by exact_mod_cast b3
    have x : (a : ℚ) * (a - 3) = 0 := by nlinarith
    have y : (b : ℚ) * (b - 3) = 0 := by nlinarith
    constructor
    · have : (a : ℚ) = 3 := by nlinarith
      exact_mod_cast this
    · have : (b : ℚ) = 3 := by nlinarith
      exact_mod_cast this
  · intro ab
    have e : ((A ×ˢ B).extremePoints ℝ).ncard = (a + b) * (a + b - 3) / 2 := by
      have : (((A ×ˢ B).extremePoints ℝ).ncard : ℚ) = (((a + b) * (a + b - 3) / 2 : ℕ) : ℚ) := by
        rw [cast, less, ab.1, ab.2]
        norm_num
      exact_mod_cast this
    rw [e]
    exact top

end Arche.Lessons.Next.N10Walls.TwoPolygons
