import Arche.Lessons.Next.N10Walls.SharedC

/-! geo.walls.eg-cut-cube: a cube with one corner cut off. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.CutCube
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections SharedC

/-- The cut cube. -/
def K : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 2) ∧ x 0 + x 1 + x 2 ≤ 5}

/-- The walls `x = 0`, `y = 0`, `z = 0`, `x = 2`, `y = 2`, `z = 2`, `x + y + z = 5`. -/
def A : Fin 7 → Fin 3 → ℤ :=
  ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

def B : Fin 7 → ℤ := ![0, 0, 0, 2, 2, 2, 5]

/-- The ten corners, first the seven old ones. -/
def q : Fin 10 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![2, 2, 0], ![0, 0, 2], ![2, 0, 2], ![0, 2, 2],
    ![1, 2, 2], ![2, 1, 2], ![2, 2, 1]]

abbrev T : Fin 10 → Finset (Fin 7) := table A B q

lemma K_poly : K = poly (fun i => form (A i)) fun i => ((B i : ℤ) : ℝ) := by
  ext x
  simp only [K, poly, mem_ofPred_eq, form_apply, Fin.forall_fin_succ, Fin.sum_univ_three, A, B]
  simp
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩, g⟩
    exact ⟨a, c, e, b, d, f, g⟩
  · rintro ⟨a, c, e, b, d, f, g⟩
    exact ⟨⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩, g⟩

lemma K_polytope : IsPolytope K := by
  refine (twoDescriptions _).1.mpr ⟨?_, by rw [K_poly]; exact isPolyhedron_poly _ _⟩
  refine (Metric.isBounded_Icc (0 : Fin 3 → ℝ) 2).subset fun x hx => ?_
  exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩

/-- A corner is no middle of two points of `K`. -/
lemma middle {x d : Fin 3 → ℝ} (hx : x ∈ K.extremePoints ℝ) (h1 : x + d ∈ K) (h2 : x - d ∈ K) :
    d = 0 := by
  have := hx.2 h1 h2 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  simpa using this

/-- If the last condition is strict, each coordinate of a corner is `0` or `2`: otherwise it can be
changed a little in both directions. -/
lemma old {x : Fin 3 → ℝ} (hx : x ∈ K.extremePoints ℝ) (lt : x 0 + x 1 + x 2 < 5) (i : Fin 3) :
    x i = 0 ∨ x i = 2 := by
  by_contra! no
  obtain ⟨h, -⟩ := hx.1
  have h0 := lt_of_le_of_ne (h i).1 no.1.symm
  have h2 := lt_of_le_of_ne (h i).2 no.2
  let ε := min (min (x i) (2 - x i)) (5 - (x 0 + x 1 + x 2))
  have pos : 0 < ε := lt_min (lt_min h0 (by linarith)) (by linarith)
  have e1 : ε ≤ x i := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ 2 - x i := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ 5 - (x 0 + x 1 + x 2) := min_le_right _ _
  have := h 0
  have := h 1
  have := h 2
  have z := middle hx (d := Pi.single i ε)
    ⟨by fin_cases i <;> simp [Fin.forall_fin_succ] at * <;> refine ⟨?_, ?_, ?_⟩ <;> constructor <;> linarith,
      by fin_cases i <;> simp at * <;> linarith⟩
    ⟨by fin_cases i <;> simp [Fin.forall_fin_succ] at * <;> refine ⟨?_, ?_, ?_⟩ <;> constructor <;> linarith,
      by fin_cases i <;> simp at * <;> linarith⟩
  have := congrFun z i
  simp at this
  exact pos.ne' this

/-- The coordinate `i` grows by `s`, and the coordinate `j` shrinks by `s`. -/
def move (x : Fin 3 → ℝ) (i j : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  x + (Pi.single i s - Pi.single j s)

lemma move_sum (x : Fin 3 → ℝ) (i j : Fin 3) (s : ℝ) :
    move x i j s 0 + move x i j s 1 + move x i j s 2 = x 0 + x 1 + x 2 := by
  have : ∑ k, move x i j s k = ∑ k, x k := by simp [move, Finset.sum_add_distrib]
  rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this

lemma move_box {x : Fin 3 → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 2) {i j : Fin 3} (ij : i ≠ j) {s : ℝ}
    (hi : 0 ≤ x i + s ∧ x i + s ≤ 2) (hj : 0 ≤ x j - s ∧ x j - s ≤ 2) (k : Fin 3) :
    0 ≤ move x i j s k ∧ move x i j s k ≤ 2 := by
  by_cases ki : k = i
  · subst ki
    rwa [show move x k j s k = x k + s by simp [move, ij]]
  · by_cases kj : k = j
    · subst kj
      rwa [show move x i k s k = x k - s by simp [move, ki, sub_eq_add_neg]]
    · rw [show move x i j s k = x k by simp [move, ki, kj]]
      exact h k

/-- In the plane `x + y + z = 5` at most one coordinate of a corner is not `0` or `2`: otherwise one
grows and the other one shrinks. -/
lemma new {x : Fin 3 → ℝ} (hx : x ∈ K.extremePoints ℝ) (eq : x 0 + x 1 + x 2 = 5) {i j : Fin 3}
    (ij : i ≠ j) : (x i = 0 ∨ x i = 2) ∨ (x j = 0 ∨ x j = 2) := by
  by_contra! no
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := no
  have h := hx.1.1
  obtain ⟨ε, pos, e1, e2, e3, e4⟩ : ∃ ε > 0, ε ≤ x i ∧ ε ≤ 2 - x i ∧ ε ≤ x j ∧ ε ≤ 2 - x j := by
    have a0 := lt_of_le_of_ne (h i).1 n1.symm
    have a2 := lt_of_le_of_ne (h i).2 n2
    have b0 := lt_of_le_of_ne (h j).1 n3.symm
    have b2 := lt_of_le_of_ne (h j).2 n4
    exact ⟨min (min (x i) (2 - x i)) (min (x j) (2 - x j)),
      lt_min (lt_min a0 (by linarith)) (lt_min b0 (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have h1 : move x i j ε ∈ K := ⟨move_box h ij ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩, ((move_sum x i j ε).trans eq).le⟩
  have h2 : move x i j (-ε) ∈ K := ⟨move_box h ij ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩, ((move_sum x i j (-ε)).trans eq).le⟩
  have e : move x i j (-ε) = x - (Pi.single i ε - Pi.single j ε) := by
    rw [move, Pi.single_neg, Pi.single_neg]
    abel
  have := congrFun (middle hx h1 (e ▸ h2)) i
  simp [ij] at this
  exact pos.ne' this

/-- The corners of `K` are in the list. -/
lemma corner {x : Fin 3 → ℝ} (hx : x ∈ K.extremePoints ℝ) : ∃ k, x = pt (q k) := by
  have ext3 (k) (h0 : x 0 = q k 0) (h1 : x 1 = q k 1) (h2 : x 2 = q k 2) : ∃ k, x = pt (q k) :=
    ⟨k, funext fun j => by fin_cases j <;> [exact h0; exact h1; exact h2]⟩
  have low := hx.1.1
  have l0 := low 0
  have l1 := low 1
  have l2 := low 2
  rcases hx.1.2.lt_or_eq with lt | eq
  · rcases old hx lt 0 with a | a <;> rcases old hx lt 1 with b | b <;>
      rcases old hx lt 2 with c | c
    · exact ext3 0 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · exact ext3 4 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · exact ext3 2 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · exact ext3 6 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · exact ext3 1 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · exact ext3 5 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · exact ext3 3 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    · linarith
  · -- two coordinates are `0` or `2`, and the sum is `5`, so they are `2`
    have two {i j k : Fin 3} (s : x i + x j + x k = 5) (hi : x i = 0 ∨ x i = 2)
        (hj : x j = 0 ∨ x j = 2) : x i = 2 ∧ x j = 2 ∧ x k = 1 := by
      have := low k
      rcases hi with a | a <;> rcases hj with b | b
      · linarith
      · linarith
      · linarith
      · exact ⟨a, b, by linarith⟩
    have n01 := new hx eq (show (0 : Fin 3) ≠ 1 by decide)
    have n02 := new hx eq (show (0 : Fin 3) ≠ 2 by decide)
    have n12 := new hx eq (show (1 : Fin 3) ≠ 2 by decide)
    have c01 (h0 : x 0 = 0 ∨ x 0 = 2) (h1 : x 1 = 0 ∨ x 1 = 2) : ∃ k, x = pt (q k) := by
      obtain ⟨a, b, c⟩ := two eq h0 h1
      exact ext3 9 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])
    have c02 (h0 : x 0 = 0 ∨ x 0 = 2) (h1 : x 2 = 0 ∨ x 2 = 2) : ∃ k, x = pt (q k) := by
      obtain ⟨a, b, c⟩ := two (k := 1) (by linarith) h0 h1
      exact ext3 8 (by simp [q, a]) (by simp [q, c]) (by simp [q, b])
    have c12 (h0 : x 1 = 0 ∨ x 1 = 2) (h1 : x 2 = 0 ∨ x 2 = 2) : ∃ k, x = pt (q k) := by
      obtain ⟨a, b, c⟩ := two (k := 0) (by linarith) h0 h1
      exact ext3 7 (by simp [q, c]) (by simp [q, a]) (by simp [q, b])
    rcases n01 with a | a
    · rcases n12 with b | b
      · exact c01 a b
      · exact c02 a b
    · rcases n02 with b | b
      · exact c01 b a
      · exact c12 a b

lemma q_mem (k : Fin 10) : pt (q k) ∈ K := by
  rw [K_poly]
  intro i
  rw [form_pt, Int.cast_le]
  revert k i
  decide

theorem model : Model K (fun i => form (A i)) (fun i => ((B i : ℤ) : ℝ)) (fun k => pt (q k)) T where
  walls := K_poly
  hull := by
    refine Subset.antisymm ?_ (convexHull_min ?_ (by rw [K_poly]; exact convex_poly))
    · rw [((twoDescriptions K).2 K_polytope).2]
      refine convexHull_mono fun x hx => ?_
      obtain ⟨k, rfl⟩ := corner hx
      exact mem_range_self k
    · rintro _ ⟨k, rfl⟩
      exact q_mem k
  tight := table_tight A B q

/-- The dimension of a face from its number of corners. -/
def rank (S : Finset (Fin 10)) : ℕ :=
  if S.card = 1 then 0 else if S.card = 2 then 1 else if S.card = 10 then 3 else 2

/-- The nonempty sets of corners that are given by walls: ten corners, 15 edges, seven facets and
the whole. -/
def faces : Finset (Finset (Fin 10)) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 5},
    {2, 3}, {2, 6}, {3, 9}, {4, 5}, {4, 6}, {5, 8}, {6, 7}, {7, 8}, {7, 9}, {8, 9}, {7, 8, 9},
    {0, 1, 2, 3}, {0, 1, 4, 5}, {0, 2, 4, 6}, {1, 3, 5, 8, 9}, {2, 3, 6, 7, 9}, {4, 5, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}}

lemma sets_eq : sets T = faces := by decide +kernel

lemma one : ∀ k, {k} ∈ sets T := by rw [sets_eq]; decide +kernel

lemma all : Finset.univ ∈ sets T := by rw [sets_eq]; decide +kernel

lemma dim_eq {S : Finset (Fin 10)} (hS : S ∈ sets T) :
    dim (span (fun k => pt (q k)) S) = rank S :=
  model.dim_span (dim_le _) (by rw [sets_eq]; decide +kernel) (by rw [sets_eq]; decide +kernel)
    (by rw [sets_eq]; decide +kernel) hS

lemma numbers : ((sets T).filter fun S => rank S = 0).card = 10 ∧
    ((sets T).filter fun S => rank S = 1).card = 15 ∧
    ((sets T).filter fun S => rank S = 2).card = 7 ∧ (sets T).card = 33 := by
  rw [sets_eq]
  decide +kernel

/-- The edges, as pairs of corners. First the nine edges of the cube that stay as they are, then the
three that have become shorter, then the three new ones of the triangle. -/
def pairs : Finset (Fin 10 × Fin 10) :=
  {(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6)} ∪
    {(3, 9), (5, 8), (6, 7)} ∪ {(7, 8), (7, 9), (8, 9)}

lemma pairs_iff : ∀ k l, (k ≠ l ∧ {k, l} ∈ sets T) ↔ (k, l) ∈ pairs ∨ (l, k) ∈ pairs := by
  rw [sets_eq]; decide +kernel

/-- The corners in one wall. -/
lemma facet_sets : ∀ i, on T {i} ∈ sets T ∧ rank (on T {i}) = 2 ∧
    (on T {i}).card = ![4, 4, 4, 5, 5, 5, 3] i := by rw [sets_eq]; decide +kernel

lemma facet_all : ∀ S ∈ sets T, rank S = 2 → ∃ i, S = on T {i} := by rw [sets_eq]; decide +kernel

lemma edge_set : on T {3, 4} = {3, 9} := by decide +kernel

/-- geo.walls.eg-cut-cube. In this order: the cut-off corner, the ten corners, the seven facets with
their numbers of corners, the edges, the example of an edge, and the number of all faces except `K`
itself. -/
theorem cut_cube :
    (![2, 2, 2] ∉ K ∧ (∀ x : Fin 3 → ℝ, (∀ i, x i = 0 ∨ x i = 2) → x ≠ ![2, 2, 2] →
      x 0 + x 1 + x 2 ≤ 4 ∧ x ∈ K.extremePoints ℝ)) ∧
    (IsPolytope K ∧ dim K = 3 ∧ K.extremePoints ℝ = range (fun k => pt (q k)) ∧
      (K.extremePoints ℝ).ncard = 10) ∧
    ((∀ F, IsFace K F ∧ dim F = 2 ↔ ∃ i, F = {x | x ∈ K ∧ form (A i) x = B i}) ∧
      faceNumber K 2 = 7 ∧
      ∀ i, ({x | x ∈ K ∧ form (A i) x = B i}.extremePoints ℝ).ncard = ![4, 4, 4, 5, 5, 5, 3] i) ∧
    ((∀ k l, Adj K (pt (q k)) (pt (q l)) ↔ (k, l) ∈ pairs ∨ (l, k) ∈ pairs) ∧ pairs.card = 15 ∧
      faceNumber K 1 = 15) ∧
    (segment ℝ ![2, 2, 0] ![2, 2, 1] = {x | x ∈ K ∧ x 0 = 2 ∧ x 1 = 2} ∧
      segment ℝ ![2, 2, 0] ![2, 2, 1] = {x | x ∈ K ∧ ∀ y ∈ K, y 0 + y 1 ≤ x 0 + x 1}) ∧
    {F | IsFace K F ∧ F ≠ K}.ncard = 32 := by
  have inj := model.injective one
  have vert := model.vertices one
  have wall_eq (i) : {x | x ∈ K ∧ form (A i) x = B i} =
      span (fun k => pt (q k)) (on T {i}) := by
    obtain ⟨⟨k, hk⟩, -⟩ := mem_sets.mp (facet_sets i).1
    rw [← (model.wall_hull ⟨_, model.mem_on.mp hk⟩).2]
    ext x
    rw [wall, ← model.walls]
    simp
  have vface {S} (hS : S ∈ sets T) :
      ((span (fun k => pt (q k)) S).extremePoints ℝ).ncard = S.card := by
    have : (span (fun k => pt (q k)) S).extremePoints ℝ = (fun k => pt (q k)) '' S := by
      rw [face_vertices (model.face_iff.mpr ⟨S, hS, rfl⟩), vert]
      ext x
      constructor
      · rintro ⟨⟨k, rfl⟩, h⟩
        exact ⟨k, (model.mem_span hS).mp h, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, (model.mem_span hS).mpr hk⟩
    rw [this, ncard_image_of_injective _ inj, ncard_coe_finset]
  have K_dim : dim K = 3 := by rw [← model.span_univ, dim_eq all]; rfl
  have e1 : (![2, 2, 0] : Fin 3 → ℝ) = pt (q 3) := by ext j; fin_cases j <;> simp [pt, q]
  have e2 : (![2, 2, 1] : Fin 3 → ℝ) = pt (q 9) := by ext j; fin_cases j <;> simp [pt, q]
  have seg : segment ℝ ![2, 2, 0] ![2, 2, 1] = {x | x ∈ K ∧ x 0 = 2 ∧ x 1 = 2} := by
    have := (model.wall_hull (I := {3, 4}) ⟨_, model.mem_on.mp
      (show (3 : Fin 10) ∈ on T {3, 4} by decide +kernel)⟩).2
    rw [edge_set, span, Finset.coe_pair (a := 3) (b := 9), image_pair, convexHull_pair, ← e1, ← e2] at this
    rw [← this]
    ext x
    rw [wall, ← model.walls]
    simp [form_apply, A, B, Fin.sum_univ_three]
  refine ⟨⟨fun h => ?_, fun x hx ne => ?_⟩, ⟨K_polytope, K_dim, vert, ?_⟩, ⟨fun F => ?_, ?_,
    fun i => ?_⟩, ⟨fun k l => (model.adj_iff one).trans (pairs_iff k l), by decide, ?_⟩,
    ⟨seg, ?_⟩, ?_⟩
  · have := h.2
    norm_num at this
  · have old (k : Fin 10) (e : x = pt (q k)) : x ∈ K.extremePoints ℝ := by
      rw [vert, e]
      exact mem_range_self k
    have ext3 (k : Fin 10) (h0 : x 0 = q k 0) (h1 : x 1 = q k 1) (h2 : x 2 = q k 2) :
        x ∈ K.extremePoints ℝ :=
      old k (funext fun j => by fin_cases j <;> [exact h0; exact h1; exact h2])
    rcases hx 0 with a | a <;> rcases hx 1 with b | b <;> rcases hx 2 with c | c
    · exact ⟨by linarith, ext3 0 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact ⟨by linarith, ext3 4 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact ⟨by linarith, ext3 2 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact ⟨by linarith, ext3 6 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact ⟨by linarith, ext3 1 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact ⟨by linarith, ext3 5 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact ⟨by linarith, ext3 3 (by simp [q, a]) (by simp [q, b]) (by simp [q, c])⟩
    · exact (ne (funext fun j => by fin_cases j <;> [exact a; exact b; exact c])).elim
  · rw [vert, ← image_univ, ncard_image_of_injective _ inj, ncard_univ]
    simp
  · constructor
    · rintro ⟨hF, d⟩
      obtain ⟨S, hS, rfl⟩ := model.face_iff.mp hF
      obtain ⟨i, rfl⟩ := facet_all S hS ((dim_eq hS).symm.trans d)
      exact ⟨i, (wall_eq i).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨hS, d, -⟩ := facet_sets i
      rw [wall_eq i]
      exact ⟨model.face_iff.mpr ⟨_, hS, rfl⟩, (dim_eq hS).trans d⟩
  · rw [model.faceNumber_eq fun S hS => dim_eq hS]
    exact numbers.2.2.1
  · rw [wall_eq i, vface (facet_sets i).1]
    exact (facet_sets i).2.2
  · rw [model.faceNumber_eq fun S hS => dim_eq hS]
    exact numbers.2.1
  · -- the sum of the functions of the two walls
    rw [seg]
    have mem : (![2, 2, 0] : Fin 3 → ℝ) ∈ K := e1 ▸ q_mem 3
    ext x
    constructor
    · rintro ⟨hx, a, b⟩
      refine ⟨hx, fun y hy => ?_⟩
      rw [a, b]
      exact add_le_add (hy.1 0).2 (hy.1 1).2
    · rintro ⟨hx, top⟩
      have := top _ mem
      simp at this
      have h0 := (hx.1 0).2
      have h1 := (hx.1 1).2
      exact ⟨hx, by linarith, by linarith⟩
  · have self : K ∈ {F | IsFace K F} := isFace_self ⟨_, q_mem 0⟩
    have : {F | IsFace K F ∧ F ≠ K} = {F | IsFace K F} \ {K} := by
      ext F
      simp
    rw [this, ncard_sdiff_singleton_of_mem self, model.face_total, numbers.2.2.2]

end Arche.Lessons.Next.N10Walls.CutCube
