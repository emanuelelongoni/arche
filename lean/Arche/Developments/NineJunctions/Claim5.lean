import Arche.Lessons.First.W2Sequences.Networks

set_option autoImplicit false

namespace Arche.Developments.NineJunctions.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.sequences.graph.nine-junctions`, stated in the problem
"Put in the faces".

The corners of the cube are the triples `(x, y, z)` of numbers `0` and `1`. The edges `0, …, 3` run
in the direction of `x`, the edges `4, …, 7` in the direction of `y` and `8, …, 11` in the direction
of `z`. Every choice of directions of the edges is allowed: `o : Fin 12 → Bool` says which edges point
the way in which their coordinate grows.
-/

open Finsupp Arche.Lessons.First.W2Sequences.Graph Arche.Lessons.First.W2Sequences.Networks

/-- The corners. -/
abbrev Corner : Type := Fin 2 × Fin 2 × Fin 2

/-- The end of an edge with the smaller coordinate. -/
abbrev lo : Fin 12 → Corner :=
  ![(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1),
    (0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 0)]

/-- The end of an edge with the larger coordinate. -/
abbrev hi : Fin 12 → Corner :=
  ![(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1),
    (0, 0, 1), (0, 1, 1), (1, 0, 1), (1, 1, 1)]

/-- The beginning of an edge, if the directions are chosen by `o`. -/
def st (o : Fin 12 → Bool) (e : Fin 12) : Corner := if o e then lo e else hi e

/-- The end of an edge, if the directions are chosen by `o`. -/
def en (o : Fin 12 → Bool) (e : Fin 12) : Corner := if o e then hi e else lo e

/-- The four corners of a face in the order in which one meets them, anticlockwise if one looks from
outside. The faces are `x = 0`, `x = 1`, `y = 0`, `y = 1`, `z = 0`, `z = 1`. -/
abbrev corner : Fin 6 → Fin 4 → Corner :=
  ![![(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0)], ![(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)],
    ![(0, 0, 0), (1, 0, 0), (1, 0, 1), (0, 0, 1)], ![(0, 1, 0), (0, 1, 1), (1, 1, 1), (1, 1, 0)],
    ![(0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0)], ![(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)]]

/-- The walk round a face along these corners. A step `(e, true)` passes the edge `e` from `lo e` to
`hi e`, and `(e, false)` the other way. -/
abbrev round : Fin 6 → Fin 4 → Fin 12 × Bool :=
  ![![(8, true), (5, true), (9, false), (4, false)], ![(6, true), (11, true), (7, false), (10, false)],
    ![(0, true), (10, true), (1, false), (8, false)], ![(9, true), (3, true), (11, false), (2, false)],
    ![(4, true), (2, true), (6, false), (0, false)], ![(1, true), (7, true), (3, false), (5, false)]]

/-- The vector from one corner to another, with whole numbers as coordinates. -/
def vec (v w : Corner) : ℤ × ℤ × ℤ :=
  ((w.1.val : ℤ) - v.1.val, (w.2.1.val : ℤ) - v.2.1.val, (w.2.2.val : ℤ) - v.2.2.val)

/-- The vector product. -/
def cross (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The vector of length `1` that is perpendicular to a face and points out of the cube. -/
abbrev outer : Fin 6 → ℤ × ℤ × ℤ :=
  ![(-1, 0, 0), (1, 0, 0), (0, -1, 0), (0, 1, 0), (0, 0, -1), (0, 0, 1)]

/-- The scalar product of `a` with the vector from the centre of the cube to `v`, times `2`. -/
def height (a : ℤ × ℤ × ℤ) (v : Corner) : ℤ :=
  a.1 * (2 * v.1.val - 1) + a.2.1 * (2 * v.2.1.val - 1) + a.2.2 * (2 * v.2.2.val - 1)

/-- The same steps, written with the directions chosen by `o`. -/
def dir (o : Fin 12 → Bool) (l : List (Fin 12 × Bool)) : List (Fin 12 × Bool) :=
  l.map fun x => (x.1, x.2 == o x.1)

/-- The map from edges to corners: end minus beginning. -/
noncomputable abbrev d₁ (o : Fin 12 → Bool) : (Fin 12 →₀ ℝ) →ₗ[ℝ] (Corner →₀ ℝ) :=
  d (st o) (en o) ℝ

/-- The sum of the four edges of a face, with a minus sign where one goes against the direction. -/
noncomputable def rim (o : Fin 12 → Bool) (f : Fin 6) : Fin 12 →₀ ℝ :=
  walkSum ℝ (dir o (List.ofFn (round f)))

/-- The map from faces to edges. -/
noncomputable def d₂ (o : Fin 12 → Bool) : (Fin 6 →₀ ℝ) →ₗ[ℝ] (Fin 12 →₀ ℝ) :=
  linearCombination ℝ (rim o)

/-- The map from faces to edges if the face `m` is taken away. -/
noncomputable def d₂' (o : Fin 12 → Bool) (m : Fin 6) : ({f // f ≠ m} →₀ ℝ) →ₗ[ℝ] (Fin 12 →₀ ℝ) :=
  linearCombination ℝ fun f => rim o f

theorem walk_dir (o : Fin 12 → Bool) {l : List (Fin 12 × Bool)} {v w : Corner}
    (h : IsWalk lo hi v l w) : IsWalk (st o) (en o) v (dir o l) w := by
  induction l generalizing v with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨e, b⟩ := x
    have h1 : src (st o) (en o) (e, b == o e) = src lo hi (e, b) := by
      unfold src st en; cases b <;> cases o e <;> rfl
    have h2 : tgt (st o) (en o) (e, b == o e) = tgt lo hi (e, b) := by
      unfold tgt st en; cases b <;> cases o e <;> rfl
    refine ⟨h1.trans h.1, ?_⟩
    change IsWalk _ _ (tgt (st o) (en o) (e, b == o e)) _ _
    rw [h2]
    exact ih h.2

theorem walk_round (f : Fin 6) : IsWalk lo hi (corner f 0) (List.ofFn (round f)) (corner f 0) := by
  fin_cases f <;> simp [IsWalk, src, tgt, List.ofFn_succ]

theorem d₁_rim (o : Fin 12 → Bool) (f : Fin 6) : d₁ o (rim o f) = 0 := by
  rw [rim, d_walkSum ℝ (walk_dir o (walk_round f)), sub_self]

/-- The face that passes an edge from `lo` to `hi`. -/
abbrev up : Fin 12 → Fin 6 := ![2, 5, 4, 3, 4, 0, 1, 5, 0, 3, 2, 1]

/-- The face that passes an edge from `hi` to `lo`. -/
abbrev down : Fin 12 → Fin 6 := ![4, 2, 3, 5, 0, 5, 4, 1, 2, 0, 1, 3]

/-- The coefficient of `d₂ p` at an edge is, up to the sign, the difference of the coefficients of
the two faces that meet there. -/
theorem d₂_apply (o : Fin 12 → Bool) (p : Fin 6 →₀ ℝ) (e : Fin 12) :
    d₂ o p e = (if o e then 1 else -1) * (p (up e) - p (down e)) := by
  rw [d₂, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_six]
  fin_cases e <;> simp [rim, dir, walkSum, List.ofFn_succ] <;> split_ifs <;>
    first | ring1 | simp_all

theorem d₂_eq_zero_iff (o : Fin 12 → Bool) (p : Fin 6 →₀ ℝ) :
    d₂ o p = 0 ↔ ∀ i j, p i = p j := by
  constructor
  · intro h
    have key (e : Fin 12) : p (up e) = p (down e) := by
      have := DFunLike.congr_fun h e
      rw [d₂_apply, zero_apply] at this
      split_ifs at this <;> linarith
    have h0 := key 0
    have h1 := key 1
    have h2 := key 2
    have h4 := key 4
    have h6 := key 6
    simp at h0 h1 h2 h4 h6
    have all (i : Fin 6) : p i = p 4 := by
      fin_cases i
      exacts [h4.symm, h6, h0, h2.symm, rfl, h1.trans h0]
    exact fun i j => (all i).trans (all j).symm
  · intro h
    ext e
    rw [d₂_apply, h (up e) (down e), sub_self, mul_zero, zero_apply]

theorem ker_d₂ (o : Fin 12 → Bool) :
    LinearMap.ker (d₂ o) = Submodule.span ℝ {∑ f, single f (1 : ℝ)} := by
  ext p
  have hs (i : Fin 6) : (∑ f, single f (1 : ℝ)) i = 1 := by
    rw [sum_apply]; simp [Finsupp.single_apply]
  rw [LinearMap.mem_ker, d₂_eq_zero_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨p 0, ?_⟩
    ext i
    rw [smul_apply, hs, smul_eq_mul, mul_one, h 0 i]
  · rintro ⟨a, rfl⟩ i j
    rw [smul_apply, smul_apply, hs, hs]

theorem finrank_ker_d₂ (o : Fin 12 → Bool) : Module.finrank ℝ (LinearMap.ker (d₂ o)) = 1 := by
  rw [ker_d₂]
  refine finrank_span_singleton fun h => ?_
  have := DFunLike.congr_fun h 0
  rw [sum_apply] at this
  simp [Finsupp.single_apply] at this

/-- The cube is in one piece: each corner is reached from `(0, 0, 0)`. -/
theorem one_piece (o : Fin 12 → Bool) : Nat.card (Comp (st o) (en o)) = 1 := by
  rw [card_comp (fun _ => (0 : Fin 1)) (fun i => ⟨(0, 0, 0), Subsingleton.elim _ _⟩) (fun _ => rfl)
    (joined _ (fun _ => (0, 0, 0)) fun v => ?_)]
  · simp
  · have h : ∃ l, IsWalk lo hi (0, 0, 0) l v := by
      fin_cases v
      exacts [⟨[], rfl⟩, ⟨[(8, true)], by simp [IsWalk, src, tgt]⟩,
        ⟨[(4, true)], by simp [IsWalk, src, tgt]⟩, ⟨[(4, true), (9, true)], by simp [IsWalk, src, tgt]⟩,
        ⟨[(0, true)], by simp [IsWalk, src, tgt]⟩, ⟨[(0, true), (10, true)], by simp [IsWalk, src, tgt]⟩,
        ⟨[(0, true), (6, true)], by simp [IsWalk, src, tgt]⟩,
        ⟨[(0, true), (6, true), (11, true)], by simp [IsWalk, src, tgt]⟩]
    obtain ⟨l, hl⟩ := h
    exact ⟨_, walk_dir o hl⟩

theorem finrank_ker_d₁ (o : Fin 12 → Bool) : Module.finrank ℝ (LinearMap.ker (d₁ o)) = 5 := by
  have := finrank_H1 (s := st o) (t := en o) ℝ
  rw [one_piece] at this
  simp at this
  change Module.finrank ℝ (H1 (st o) (en o) ℝ) = 5
  omega

theorem finrank_range_d₂ (o : Fin 12 → Bool) : Module.finrank ℝ (LinearMap.range (d₂ o)) = 5 := by
  have h := LinearMap.finrank_range_add_finrank_ker (d₂ o)
  rw [finrank_ker_d₂] at h
  simp at h
  omega

/-- The five other faces are kept, and the missing one gets the coefficient `0`. -/
theorem d₂'_eq (o : Fin 12 → Bool) (m : Fin 6) (y : {f // f ≠ m} →₀ ℝ) :
    d₂' o m y = d₂ o (y.mapDomain Subtype.val) := by
  rw [d₂', d₂, linearCombination_mapDomain]
  rfl

theorem ker_d₂' (o : Fin 12 → Bool) (m : Fin 6) : LinearMap.ker (d₂' o m) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro y hy
  rw [d₂'_eq, d₂_eq_zero_iff] at hy
  ext f
  have h1 := hy f m
  have h2 : (y.mapDomain Subtype.val) (f : Fin 6) = y f :=
    mapDomain_apply_of_injective Subtype.val_injective y f
  have h3 : (y.mapDomain Subtype.val) m = 0 := mapDomain_of_notMem_range _ _ (by simp)
  rw [← h2, h1, h3, zero_apply]

theorem finrank_range_d₂' (o : Fin 12 → Bool) (m : Fin 6) :
    Module.finrank ℝ (LinearMap.range (d₂' o m)) = 5 := by
  have h := LinearMap.finrank_range_add_finrank_ker (d₂' o m)
  rw [ker_d₂', finrank_bot] at h
  simpa using h

theorem range_le (o : Fin 12 → Bool) : LinearMap.range (d₂ o) ≤ LinearMap.ker (d₁ o) := by
  rw [d₂, range_linearCombination, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact d₁_rim o f

theorem range_le' (o : Fin 12 → Bool) (m : Fin 6) :
    LinearMap.range (d₂' o m) ≤ LinearMap.ker (d₁ o) := by
  rw [d₂', range_linearCombination, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact d₁_rim o f

/-- The quotient of the subspace `W` by the subspace `A`, which lies in it: what dies modulo what
arrives. -/
abbrev Hom {U : Type*} [AddCommGroup U] [Module ℝ U] (W A : Submodule ℝ U) : Type _ :=
  W ⧸ A.submoduleOf W

/-- A subspace modulo a subspace of the same dimension has the dimension `0`. -/
theorem finrank_quot {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A W : Submodule ℝ U} (h : A ≤ W) (hd : Module.finrank ℝ A = Module.finrank ℝ W) :
    Module.finrank ℝ (Hom W A) = 0 := by
  have h1 := Submodule.finrank_quotient_add_finrank (A.submoduleOf W)
  rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq] at h1
  change Module.finrank ℝ (Hom W A) + _ = _ at h1
  omega

/-- The claim `m5`, for every choice of directions of the edges. -/
theorem certificate (o : Fin 12 → Bool) :
    -- the cube: the 12 edges join the corners that differ in one coordinate, each pair once
    (Fintype.card Corner = 8 ∧
      (∀ v w : Corner, (∃ e, (lo e = v ∧ hi e = w) ∨ (lo e = w ∧ hi e = v)) ↔
        (v.1 ≠ w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2) ∨
          (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2)) ∧
      (∀ e e', lo e = lo e' → hi e = hi e' → e = e') ∧
      ∀ e, (st o e = lo e ∧ en o e = hi e) ∨ (st o e = hi e ∧ en o e = lo e)) ∧
    -- the corners of a face are those that lie farthest in the direction of its outer vector, the
    -- steps lead from each corner to the next one, and one turns to the left if one looks from outside
    (∀ f, (∀ v, height (outer f) v = 1 ↔ ∃ i, corner f i = v) ∧
      ∀ i, src lo hi (round f i) = corner f i ∧ tgt lo hi (round f i) = corner f (i + 1) ∧
        cross (vec (corner f i) (corner f (i + 1))) (vec (corner f (i + 1)) (corner f (i + 2))) =
          outer f) ∧
    -- at each edge two faces meet, and they pass it in opposite directions
    (∀ e, ∃ f g, f ≠ g ∧ (∃ i, round f i = (e, true)) ∧ (∃ i, round g i = (e, false)) ∧
      ∀ h i, (round h i).1 = e → h = f ∨ h = g) ∧
    -- `d₁ d₂ = 0`
    d₁ o ∘ₗ d₂ o = 0 ∧
    -- the kernel of `d₂` is spanned by the sum of all faces, which is not `0`
    (LinearMap.ker (d₂ o) = Submodule.span ℝ {∑ f, single f (1 : ℝ)} ∧
      ∑ f : Fin 6, single f (1 : ℝ) ≠ 0) ∧
    -- `H₀`, `H₁`, `H₂` have the dimensions `1, 0, 1`
    (Module.finrank ℝ ((Corner →₀ ℝ) ⧸ LinearMap.range (d₁ o)) = 1 ∧
      Module.finrank ℝ (Hom (LinearMap.ker (d₁ o)) (LinearMap.range (d₂ o))) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (d₂ o)) = 1) ∧
    -- the dimensions that the solution names
    (Module.finrank ℝ (LinearMap.range (d₂ o)) = 5 ∧
      Module.finrank ℝ (LinearMap.ker (d₁ o)) = 5) ∧
    -- without the face `m`, whichever it is
    ∀ m, d₁ o ∘ₗ d₂' o m = 0 ∧
      Module.finrank ℝ ((Corner →₀ ℝ) ⧸ LinearMap.range (d₁ o)) = 1 ∧
      Module.finrank ℝ (Hom (LinearMap.ker (d₁ o)) (LinearMap.range (d₂' o m))) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (d₂' o m)) = 0 ∧
      Module.finrank ℝ (LinearMap.range (d₂' o m)) = 5 ∧
      -- the edges of the hole bound the five other faces together
      rim o m ∈ LinearMap.range (d₂' o m) := by
  have hH0 : Module.finrank ℝ ((Corner →₀ ℝ) ⧸ LinearMap.range (d₁ o)) = 1 := by
    have := finrank_H0 (s := st o) (t := en o) ℝ
    rwa [one_piece] at this
  refine ⟨⟨by simp, by decide, by decide, fun e => ?_⟩, by decide, by decide,
    (comp_zero_iff _ _).2 (range_le o), ⟨ker_d₂ o, fun h => ?_⟩, ⟨hH0, finrank_quot (range_le o)
      ((finrank_range_d₂ o).trans (finrank_ker_d₁ o).symm), finrank_ker_d₂ o⟩,
    ⟨finrank_range_d₂ o, finrank_ker_d₁ o⟩, fun m => ?_⟩
  · unfold st en; cases o e <;> simp
  · have h1 := finrank_ker_d₂ o
    rw [ker_d₂, h, Submodule.span_zero_singleton, finrank_bot] at h1
    omega
  · have hd := (finrank_range_d₂' o m).trans (finrank_ker_d₁ o).symm
    refine ⟨(comp_zero_iff _ _).2 (range_le' o m), hH0, finrank_quot (range_le' o m) hd, ?_,
      finrank_range_d₂' o m, ?_⟩
    · rw [ker_d₂', finrank_bot]
    · rw [Submodule.eq_of_le_of_finrank_eq (range_le' o m) hd]
      exact d₁_rim o m

end Arche.Developments.NineJunctions.Claim5
