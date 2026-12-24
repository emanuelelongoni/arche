import Arche.Lessons.SurfaceWords.Characteristic

/-! Heawood's bound for the number of vertices: top.surfaces.few-vertices.proof.

The three examples are given by their triangles; `IsSurface` of `Complexes.lean` is checked for each. -/

open Finset
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Characteristic
namespace Arche.Lessons.SurfaceWords.FewVertices

section bound
variable {V : Type*} [Fintype V] [DecidableEq V] {K : Finset (Finset V)}

/-- Step 1. The number of edges is `3 (n - χ)`. -/
theorem edge_count (s : IsSurface K) : ((edges K).card : ℤ) = 3 * (Fintype.card V - chi K) := by
  have := three_two s
  unfold chi; omega

/-- There are at most as many edges as pairs, with equality exactly if each two vertices are joined. -/
lemma edges_le : (edges K).card ≤ (Fintype.card V).choose 2 ∧
    ((edges K).card = (Fintype.card V).choose 2 ↔ ∀ v w, v ≠ w → {v, w} ∈ K) := by
  have sub : edges K ⊆ powersetCard 2 univ := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp he).2⟩
  have c : (powersetCard 2 (univ : Finset V)).card = (Fintype.card V).choose 2 := by
    rw [card_powersetCard, card_univ]
  refine ⟨c ▸ card_le_card sub, fun h v w vw => ?_, fun h => ?_⟩
  · have e := eq_of_subset_of_card_le sub (by rw [c, h])
    have : ({v, w} : Finset V) ∈ edges K := by
      rw [e]; exact mem_powersetCard.mpr ⟨subset_univ _, card_pair vw⟩
    exact (mem_filter.mp this).1
  · rw [← c]; congr 1
    refine sub.antisymm fun e he => ?_
    have h2 := (mem_powersetCard.mp he).2
    obtain ⟨v, w, vw, rfl⟩ := card_eq_two.mp h2
    exact mem_filter.mpr ⟨h v w vw, h2⟩

/-- top.surfaces.few-vertices.proof. The number under the root is not negative, the inequality holds,
and there is equality exactly if each two vertices are joined by an edge. -/
theorem heawood (s : IsSurface K) :
    (0 : ℝ) ≤ 49 - 24 * chi K ∧
    (7 + √(49 - 24 * chi K)) / 2 ≤ (Fintype.card V : ℝ) ∧
    ((Fintype.card V : ℝ) = (7 + √(49 - 24 * chi K)) / 2 ↔ ∀ v w, v ≠ w → {v, w} ∈ K) := by
  obtain ⟨le, eq⟩ := edges_le (K := K)
  set n := Fintype.card V with hn
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast four_le s
  have chi2 : (chi K : ℝ) ≤ 2 := by exact_mod_cast chi_le_two s
  have E : ((edges K).card : ℝ) = 3 * (n - chi K) := by exact_mod_cast edge_count s
  have choose : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have le' : ((edges K).card : ℝ) ≤ n * (n - 1) / 2 := by rw [← choose]; exact_mod_cast le
  have eq' : ((edges K).card : ℝ) = n * (n - 1) / 2 ↔ ∀ v w, v ≠ w → {v, w} ∈ K := by
    rw [← choose, ← eq]; exact_mod_cast Iff.rfl
  -- The roots of `X^2 - 7X + 6χ` are `(7 - r)/2` and `(7 + r)/2` with `r ≥ 1`.
  set r := √(49 - 24 * (chi K : ℝ)) with hr
  have sq : r ^ 2 = 49 - 24 * chi K := Real.sq_sqrt (by linarith)
  have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr (by linarith)
  have fac : ((n : ℝ) - (7 - r) / 2) * (n - (7 + r) / 2)
      = 2 * (n * (n - 1) / 2 - (edges K).card) := by
    rw [E]; linear_combination (-1 / 4 : ℝ) * sq
  -- The smaller root is less than 4.
  have small : (0 : ℝ) < n - (7 - r) / 2 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have : 0 ≤ (n : ℝ) - (7 + r) / 2 := by
      refine nonneg_of_mul_nonneg_right ?_ small
      rw [fac]; linarith
    linarith
  · rw [← eq']
    constructor
    · intro h
      rw [h, sub_self, mul_zero, ← h] at fac; linarith
    · intro h
      rw [h, sub_self, mul_zero] at fac
      have := (mul_eq_zero.mp fac).resolve_left small.ne'
      linarith

end bound

/-! ### The examples -/

/-- The complex with the given triangles: all their nonempty subsets. -/
def span {n : ℕ} (T : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (T.biUnion powerset).erase ∅

/-- The border of a tetrahedron. -/
def tetrahedron : Finset (Finset (Fin 4)) := span {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

/-- The projective plane with 6 vertices: a pentagon `0, …, 4` around the point `5`, and the triangles
`{i, i + 1, i + 3}` modulo 5. -/
def projectivePlane : Finset (Finset (Fin 6)) :=
  span {{5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0},
    {0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2}}

/-- The torus with 7 vertices: the triangles `{i, i + 1, i + 3}` and `{i, i + 2, i + 3}` modulo 7. -/
def torus : Finset (Finset (Fin 7)) :=
  span ((univ.image fun i => {i, i + 1, i + 3}) ∪ univ.image fun i => {i, i + 2, i + 3})

/-- Check the definition with given cycles around the vertices. -/
lemma check {n k : ℕ} (K : Finset (Finset (Fin (n + 1)))) (c : Fin (n + 1) → Fin (k + 3) → Fin (n + 1))
    (h0 : ∅ ∉ K) (h1 : ∀ v, {v} ∈ K) (h2 : ∀ s ∈ K, ∀ t ∈ s.powerset, t ≠ ∅ → t ∈ K)
    (h3 : ∀ s ∈ K, s.card ≤ 3) (complete : ∀ v w, v ≠ w → {v, w} ∈ K)
    (inj : ∀ v i j, c v i = c v j → i = j) (nb : ∀ v w, (∃ i, c v i = w) ↔ v ≠ w)
    (tri : ∀ v i j, i ≠ j → ({v, c v i, c v j} ∈ K ↔ (SimpleGraph.cycleGraph (k + 3)).Adj i j)) :
    IsSurface K where
  nonempty := h0
  vertex := h1
  down s hs t ht := h2 s hs t (mem_powerset.mpr ht)
  dim := h3
  conn := ⟨fun v w => by
    by_cases e : v = w
    · rw [e]
    · exact SimpleGraph.Adj.reachable (show (graph K).Adj v w from ⟨e, complete v w e⟩)⟩
  link v := ⟨k, c v, fun i j => inj v i j, fun w => (nb v w).trans
    ⟨fun h => ⟨h, complete v w h⟩, fun h => h.1⟩, tri v⟩

theorem tetrahedron_surface : IsSurface tetrahedron :=
  check (k := 0) tetrahedron ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem projectivePlane_surface : IsSurface projectivePlane :=
  check (k := 2) projectivePlane ![![1, 5, 4, 2, 3], ![2, 5, 0, 3, 4], ![3, 5, 1, 4, 0],
      ![4, 5, 2, 0, 1], ![0, 5, 3, 1, 2], ![0, 1, 2, 3, 4]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem torus_surface : IsSurface torus :=
  check (k := 3) torus (fun v i => v + ![1, 3, 2, 6, 4, 5] i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The characteristics are those of the sphere, the projective plane and the torus. -/
theorem characteristics : chi tetrahedron = 2 ∧ chi projectivePlane = 1 ∧ chi torus = 0 := by
  decide +kernel

/-- The oriented triangles of the torus with 7 vertices: `(i, i + 1, i + 3)` and `(i, i + 3, i + 2)`. -/
def orientedTorus : List (Fin 7 × Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i => [(i, i + 1, i + 3), (i, i + 3, i + 2)]

/-- The torus with 7 vertices is orientable: its triangles can be directed such that each two vertices
are joined exactly once in each direction. So it is the surface of characteristic 0 with an orientation,
and not the one without. -/
theorem torus_orientable : (orientedTorus.map fun t => {t.1, t.2.1, t.2.2}).toFinset = triangles torus ∧
    ∀ v w : Fin 7, v ≠ w →
      (orientedTorus.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]).count (v, w) = 1 := by
  decide +kernel

/-- top.surfaces.few-vertices.proof, the examples with `(n, χ) = (4, 2), (6, 1), (7, 0)`. In each of them
each two vertices are joined and there is equality. -/
theorem examples :
    (IsSurface tetrahedron ∧ chi tetrahedron = 2 ∧ (∀ v w, v ≠ w → {v, w} ∈ tetrahedron) ∧
      ((4 : ℕ) : ℝ) = (7 + √(49 - 24 * chi tetrahedron)) / 2) ∧
    (IsSurface projectivePlane ∧ chi projectivePlane = 1 ∧
      (∀ v w, v ≠ w → {v, w} ∈ projectivePlane) ∧
      ((6 : ℕ) : ℝ) = (7 + √(49 - 24 * chi projectivePlane)) / 2) ∧
    (IsSurface torus ∧ chi torus = 0 ∧ (∀ v w, v ≠ w → {v, w} ∈ torus) ∧
      ((7 : ℕ) : ℝ) = (7 + √(49 - 24 * chi torus)) / 2) := by
  have eq {n : ℕ} {K : Finset (Finset (Fin n))} (s : IsSurface K) (h : ∀ v w, v ≠ w → {v, w} ∈ K) :
      (n : ℝ) = (7 + √(49 - 24 * chi K)) / 2 := by
    have := (heawood s).2.2.mpr h
    rwa [Fintype.card_fin] at this
  have a : ∀ v w, v ≠ w → {v, w} ∈ tetrahedron := by decide +kernel
  have b : ∀ v w, v ≠ w → {v, w} ∈ projectivePlane := by decide +kernel
  have c : ∀ v w, v ≠ w → {v, w} ∈ torus := by decide +kernel
  exact ⟨⟨tetrahedron_surface, characteristics.1, a, eq tetrahedron_surface a⟩,
    ⟨projectivePlane_surface, characteristics.2.1, b, eq projectivePlane_surface b⟩,
    ⟨torus_surface, characteristics.2.2, c, eq torus_surface c⟩⟩

end Arche.Lessons.SurfaceWords.FewVertices
