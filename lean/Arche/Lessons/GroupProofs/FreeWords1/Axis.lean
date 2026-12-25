import Arche.Lessons.GroupProofs.FreeWords1.Shared
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The axis of a cyclically reduced word in the tree of reduced words. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.Axis

open FreeGroup Shared
open scoped Pointwise

variable {X : Type*}

/-- The tree of reduced words: the vertices are the elements of the free group, and `r` is joined
to `r y` for every letter `y`. -/
def tree (X : Type*) : SimpleGraph (FreeGroup X) where
  Adj r s := ∃ y : X × Bool, s = r * FreeGroup.mk [y]
  symm := ⟨by
    rintro r _ ⟨y, rfl⟩
    exact ⟨bar y, by rw [mk_bar, mul_inv_cancel_right]⟩⟩
  loopless := ⟨by
    rintro r ⟨y, h⟩
    have h₁ : FreeGroup.mk [y] = FreeGroup.mk [] := by
      rw [← one_eq_mk]
      exact (left_eq_mul.mp h)
    have := eq_of_mk .singleton .nil h₁
    simp at this⟩

theorem adj (r : FreeGroup X) (y : X × Bool) : (tree X).Adj r (r * FreeGroup.mk [y]) := ⟨y, rfl⟩

/-- The walk from `r` that reads the word `w` ends at `r w`. -/
theorem exists_walk (w : List (X × Bool)) (r : FreeGroup X) :
    ∃ p : (tree X).Walk r (r * FreeGroup.mk w), p.length = w.length := by
  induction w generalizing r with
  | nil => exact ⟨SimpleGraph.Walk.nil.copy rfl (by rw [← one_eq_mk, mul_one]), by simp⟩
  | cons y w ih =>
    obtain ⟨p, hp⟩ := ih (r * FreeGroup.mk [y])
    have e : r * FreeGroup.mk [y] * FreeGroup.mk w = r * FreeGroup.mk (y :: w) := by
      rw [mul_assoc, mul_mk, List.singleton_append]
    exact ⟨(SimpleGraph.Walk.cons (adj r y) p).copy rfl e, by simp [hp]⟩

section

variable [DecidableEq X]

theorem norm_le_length {r s : FreeGroup X} (p : (tree X).Walk r s) :
    (r⁻¹ * s).norm ≤ p.length := by
  induction p with
  | nil => simp
  | @cons r v s h p ih =>
    obtain ⟨y, hy⟩ := id h
    have e : r⁻¹ * s = FreeGroup.mk [y] * (v⁻¹ * s) := by rw [hy]; group
    have h₁ := norm_mul_le (FreeGroup.mk [y]) (v⁻¹ * s)
    have h₂ : (FreeGroup.mk [y]).norm ≤ 1 := norm_mk_le
    rw [← e] at h₁
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The distance in the tree is the length of the reduced word `r⁻¹ s`. -/
theorem dist_eq (r s : FreeGroup X) : (tree X).dist r s = (r⁻¹ * s).norm := by
  obtain ⟨p, hp⟩ : ∃ p : (tree X).Walk r s, p.length = (r⁻¹ * s).norm := by
    have := exists_walk (r⁻¹ * s).toWord r
    rwa [mk_toWord, mul_inv_cancel_left] at this
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨p⟩
  exact hq ▸ norm_le_length q

/-- Left multiplication preserves the distance. -/
theorem dist_mul (h r s : FreeGroup X) : (tree X).dist (h * r) (h * s) = (tree X).dist r s := by
  rw [dist_eq, dist_eq]
  congr 1
  group

/-- A reduced word is read along a shortest walk. -/
theorem dist_of_reduced {r s : FreeGroup X} {w : List (X × Bool)} (h : IsReduced w)
    (e : s = r * FreeGroup.mk w) : (tree X).dist r s = w.length := by
  rw [dist_eq, e, inv_mul_cancel_left, FreeGroup.norm, toWord_mk, h.reduce_eq]

theorem eq_of_dist {r s : FreeGroup X} (h : (tree X).dist r s = 0) : r = s := by
  rw [dist_eq, norm_eq_zero] at h
  exact (inv_mul_eq_one.mp h)

end

/-- The vertex `a_i = c ^ k y_1 ⋯ y_j` of the axis, where `i = k n + j` and `0 ≤ j < n = ℓ(c)`. -/
def vertex (c : List (X × Bool)) (i : ℤ) : FreeGroup X :=
  FreeGroup.mk c ^ (i / c.length) * FreeGroup.mk (c.take (i % c.length).toNat)

/-- The axis `{a_i : i ∈ ℤ}`. -/
def axis (c : List (X × Bool)) : Set (FreeGroup X) := Set.range (vertex c)

theorem vertex_eq (c : List (X × Bool)) (k : ℤ) (j : ℕ) (hj : j < c.length) :
    vertex c (k * c.length + j) = FreeGroup.mk c ^ k * FreeGroup.mk (c.take j) := by
  obtain ⟨h₁, h₂⟩ := (Int.ediv_emod_unique (a := k * c.length + j) (b := c.length) (r := j)
    (q := k) (by omega)).mpr ⟨by ring, by omega, by omega⟩
  rw [vertex, h₁, h₂, Int.toNat_natCast]

/-- Every integer is `k n + j` with `0 ≤ j < n`. -/
theorem exists_split {c : List (X × Bool)} (hc : c ≠ []) (i : ℤ) :
    ∃ (k : ℤ) (j : ℕ), j < c.length ∧ i = k * c.length + j := by
  have n : 0 < (c.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr hc
  have h₁ := Int.emod_nonneg i n.ne'
  have h₂ := Int.emod_lt_of_pos i n
  refine ⟨i / c.length, (i % c.length).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h₁]
  exact (Int.ediv_mul_add_emod i c.length).symm

theorem vertex_zero (c : List (X × Bool)) : vertex c 0 = 1 := by
  simp [vertex, ← one_eq_mk]

/-- `c a_i = a_{i + n}`. -/
theorem mul_vertex {c : List (X × Bool)} (hc : c ≠ []) (i : ℤ) :
    FreeGroup.mk c * vertex c i = vertex c (i + c.length) := by
  obtain ⟨k, j, hj, rfl⟩ := exists_split hc i
  rw [show k * (c.length : ℤ) + j + c.length = (k + 1) * c.length + j by ring, vertex_eq _ _ _ hj,
    vertex_eq _ _ _ hj, ← mul_assoc, ← zpow_one_add, add_comm]

/-- The letter `y_{j+1}` read on the step from `a_i` to `a_{i+1}`, where `i = k n + j`. -/
def letterAt (c : List (X × Bool)) (hc : c ≠ []) (i : ℤ) : X × Bool :=
  c[(i % c.length).toNat]'(by
    have n : 0 < (c.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr hc
    have h₁ := Int.emod_nonneg i n.ne'
    have h₂ := Int.emod_lt_of_pos i n
    omega)

theorem letterAt_eq {c : List (X × Bool)} (hc : c ≠ []) (k : ℤ) (j : ℕ) (hj : j < c.length) :
    letterAt c hc (k * c.length + j) = c[j] := by
  obtain ⟨_, h₂⟩ := (Int.ediv_emod_unique (a := k * c.length + j) (b := c.length) (r := j)
    (q := k) (by omega)).mpr ⟨by ring, by omega, by omega⟩
  simp only [letterAt, h₂, Int.toNat_natCast]

theorem letterAt_add {c : List (X × Bool)} (hc : c ≠ []) (i : ℤ) :
    letterAt c hc (i + c.length) = letterAt c hc i := by
  obtain ⟨k, j, hj, rfl⟩ := exists_split hc i
  rw [show k * (c.length : ℤ) + j + c.length = (k + 1) * c.length + j by ring,
    letterAt_eq hc _ _ hj, letterAt_eq hc _ _ hj]

/-- `a_{i+1} = a_i y_{j+1}`. -/
theorem vertex_succ {c : List (X × Bool)} (hc : c ≠ []) (i : ℤ) :
    vertex c (i + 1) = vertex c i * FreeGroup.mk [letterAt c hc i] := by
  obtain ⟨k, j, hj, rfl⟩ := exists_split hc i
  rw [letterAt_eq hc _ _ hj, vertex_eq _ _ _ hj, mul_assoc, mul_mk, List.take_concat_get' _ _ hj]
  rcases Nat.lt_or_ge (j + 1) c.length with h | h
  · rw [← vertex_eq _ _ _ h]
    congr 1
    push_cast
    ring
  · have e : j + 1 = c.length := by omega
    have n : 0 < c.length := by omega
    rw [show k * (c.length : ℤ) + j + 1 = (k + 1) * c.length + (0 : ℕ) by
      rw [← e]; push_cast; ring, vertex_eq _ _ _ n, e, List.take_length, List.take_zero,
      ← one_eq_mk, mul_one, zpow_add_one]

/-- Two consecutive letters of the endless repetition of `c` are not an inverse pair, because `c`
is cyclically reduced. -/
theorem letterAt_succ {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) (i : ℤ) :
    letterAt c hc (i + 1) ≠ bar (letterAt c hc i) := by
  obtain ⟨k, j, hj, rfl⟩ := exists_split hc i
  rw [letterAt_eq hc _ _ hj, ← compatible_iff]
  rcases Nat.lt_or_ge (j + 1) c.length with h | h
  · rw [show k * (c.length : ℤ) + j + 1 = k * c.length + (j + 1 : ℕ) by push_cast; ring,
      letterAt_eq hc _ _ h]
    exact List.isChain_iff_getElem.mp cyc.isReduced j h
  · have e : j = c.length - 1 := by omega
    have n : 0 < c.length := by omega
    have e' : (j : ℤ) + 1 = c.length := by omega
    rw [show k * (c.length : ℤ) + j + 1 = (k + 1) * c.length + (0 : ℕ) by
      rw [add_assoc, e']; push_cast; ring, letterAt_eq hc _ _ n]
    subst e
    refine cyc.2 _ ?_ _ ?_
    · rw [List.getLast?_eq_getElem?]
      simp
    · rw [List.head?_eq_getElem?]
      simp

/-- The word read on the axis from `a_i` in `m` steps. -/
def block (c : List (X × Bool)) (hc : c ≠ []) (i : ℤ) (m : ℕ) : List (X × Bool) :=
  (List.range m).map fun t : ℕ => letterAt c hc (i + t)

theorem length_block {c : List (X × Bool)} (hc : c ≠ []) (i : ℤ) (m : ℕ) :
    (block c hc i m).length = m := by simp [block]

theorem isReduced_block {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) (i : ℤ)
    (m : ℕ) : IsReduced (block c hc i m) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro t ht
  simp only [block, List.getElem_map, List.getElem_range]
  rw [compatible_iff]
  have := letterAt_succ hc cyc (i + t)
  rwa [add_assoc] at this

theorem vertex_add {c : List (X × Bool)} (hc : c ≠ []) (i : ℤ) (m : ℕ) :
    vertex c (i + m) = vertex c i * FreeGroup.mk (block c hc i m) := by
  induction m with
  | zero => simp [block, ← one_eq_mk]
  | succ m ih =>
    have e : block c hc i (m + 1) = block c hc i m ++ [letterAt c hc (i + m)] := by
      simp [block, List.range_succ]
    rw [e, ← mul_mk, ← mul_assoc, ← ih, ← vertex_succ]
    congr 1
    push_cast
    ring

variable [DecidableEq X]

/-- The axis is a line. -/
theorem dist_vertex {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) (i i' : ℤ) :
    ((tree X).dist (vertex c i) (vertex c i') : ℤ) = |i - i'| := by
  have key : ∀ (i : ℤ) (m : ℕ), (tree X).dist (vertex c i) (vertex c (i + m)) = m := fun i m => by
    rw [dist_of_reduced (isReduced_block hc cyc i m) (vertex_add hc i m), length_block]
  rcases le_total i i' with h | h
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    obtain rfl : i' = i + m := by omega
    rw [key]
    simp
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    obtain rfl : i = i' + m := by omega
    rw [SimpleGraph.dist_comm, key]
    simp

theorem vertex_injective {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) :
    Function.Injective (vertex c) := by
  intro i i' h
  have := dist_vertex hc cyc i i'
  rw [h, SimpleGraph.dist_self] at this
  have := abs_eq_zero.mp this.symm
  omega

/-- The distance from a vertex to the axis, `min_i dist(r, a_i)`. -/
noncomputable def axisDist (c : List (X × Bool)) (r : FreeGroup X) : ℕ :=
  sInf (Set.range fun i : ℤ => (tree X).dist r (vertex c i))

omit [DecidableEq X] in
/-- The minimum is attained. -/
theorem axisDist_isLeast (c : List (X × Bool)) (r : FreeGroup X) :
    IsLeast (Set.range fun i : ℤ => (tree X).dist r (vertex c i)) (axisDist c r) :=
  ⟨Nat.sInf_mem (Set.range_nonempty _), fun _ h => Nat.sInf_le h⟩

theorem axisDist_eq_zero {c : List (X × Bool)} {r : FreeGroup X} :
    axisDist c r = 0 ↔ r ∈ axis c := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (axisDist_isLeast c r).1
    exact ⟨i, (eq_of_dist (hi.trans h)).symm⟩
  · rintro ⟨i, rfl⟩
    exact Nat.le_zero.mp ((axisDist_isLeast c _).2 ⟨i, SimpleGraph.dist_self⟩)

/-- Statement 2: look at `r⁻¹ c r` from the point `s = a_i` of the axis nearest to `r`. -/
theorem displacement {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c)
    (r : FreeGroup X) :
    (r⁻¹ * FreeGroup.mk c * r).norm = c.length + 2 * axisDist c r := by
  obtain ⟨i, hi⟩ := (axisDist_isLeast c r).1
  have least := (axisDist_isLeast c r).2
  have n : 0 < c.length := List.length_pos_iff.mpr hc
  simp only at hi
  obtain ⟨t, ht, rt⟩ : ∃ t, r = vertex c i * FreeGroup.mk t ∧ IsReduced t :=
    ⟨((vertex c i)⁻¹ * r).toWord, by rw [mk_toWord, mul_inv_cancel_left], isReduced_toWord⟩
  have len : axisDist c r = t.length := by
    rw [← hi, SimpleGraph.dist_comm, dist_of_reduced rt ht]
  -- `s⁻¹ c s` is the rotation `c'` of `c` that is read on the axis from `s`
  have rot : FreeGroup.mk c * vertex c i =
      vertex c i * FreeGroup.mk (block c hc i c.length) := by
    rw [mul_vertex hc, vertex_add hc]
  have e : r⁻¹ * FreeGroup.mk c * r =
      FreeGroup.mk (invRev t ++ (block c hc i c.length ++ t)) := by
    rw [← mul_mk, ← mul_mk, ← inv_mk, mul_assoc, ht, ← mul_assoc (FreeGroup.mk c), rot]
    group
  -- the first letter of `t` leaves the axis
  have leave : ∀ x ∈ t.head?, vertex c i * FreeGroup.mk [x] ∉ axis c := by
    rintro x hx ⟨i', hi'⟩
    obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.mp hx
    have rt' : IsReduced t' := rt.infix (List.suffix_cons x t').isInfix
    have h₁ : (tree X).dist (vertex c i * FreeGroup.mk [x]) r = t'.length :=
      dist_of_reduced rt' (by rw [ht, mul_assoc, mul_mk, List.singleton_append])
    have h₂ := least ⟨i', rfl⟩
    simp only at h₂
    rw [hi', SimpleGraph.dist_comm, h₁, len, List.length_cons] at h₂
    omega
  have red : IsReduced (invRev t ++ (block c hc i c.length ++ t)) := by
    obtain ⟨m, hm⟩ : ∃ m, c.length = m + 1 := ⟨c.length - 1, by omega⟩
    have first : (block c hc i c.length).head? = some (letterAt c hc i) := by
      rw [hm, block, List.range_succ_eq_map]
      simp
    have last : (block c hc i c.length).getLast? = some (letterAt c hc (i - 1)) := by
      rw [← letterAt_add hc (i - 1), hm, block, List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]
      congr 2
      push_cast
      ring
    rw [isReduced_append, isReduced_append]
    refine ⟨isReduced_invRev rt, ⟨isReduced_block hc cyc _ _, rt, ?_⟩, ?_⟩
    · -- the junction of `c'` and `t`
      intro a ha x hx hxa
      rw [last, Option.mem_some_iff] at ha
      refine leave x hx ⟨i - 1, ?_⟩
      have := vertex_succ hc (i - 1)
      rw [sub_add_cancel] at this
      rw [this, hxa, ← ha, mk_bar, mul_inv_cancel_right]
    · -- the junction of `t⁻¹` and `c'`
      intro a ha b hb hba
      rw [List.head?_append, first, Option.some_or, Option.mem_some_iff] at hb
      rcases t with _ | ⟨x, t'⟩
      · simp [invRev] at ha
      · rw [invRev_cons', List.getLast?_concat, Option.mem_some_iff] at ha
        rw [← ha, bar_bar] at hba
        refine leave x rfl ⟨i + 1, ?_⟩
        rw [vertex_succ hc, hb, hba]
  rw [e, FreeGroup.norm, toWord_mk, red.reduce_eq, len]
  simp only [List.length_append, invRev_length, length_block]
  ring

/-- `S(c)`: the elements that map the axis onto itself, under the action on sets of vertices. -/
def lineStabilizer (c : List (X × Bool)) : Subgroup (FreeGroup X) :=
  MulAction.stabilizer (FreeGroup X) (axis c)

omit [DecidableEq X] in
theorem mem_lineStabilizer {c : List (X × Bool)} {h : FreeGroup X} :
    h ∈ lineStabilizer c ↔ (h * ·) '' axis c = axis c := Iff.rfl

omit [DecidableEq X] in
theorem self_mem {c : List (X × Bool)} (hc : c ≠ []) :
    FreeGroup.mk c ∈ lineStabilizer c := by
  rw [mem_lineStabilizer]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i + c.length, (mul_vertex hc i).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i - c.length, rfl⟩, by simp only [mul_vertex hc, sub_add_cancel]⟩

/-- An isometry of the integers is `i ↦ σ 0 + i` or `i ↦ σ 0 - i`. -/
theorem isometry_int (σ : ℤ → ℤ) (h : ∀ i i', |σ i - σ i'| = |i - i'|) :
    (∀ i, σ i = σ 0 + i) ∨ ∀ i, σ i = σ 0 - i := by
  have h₀ : ∀ i, σ i = σ 0 + i ∨ σ i = σ 0 - i := fun i => by
    rcases abs_eq_abs.mp (h i 0) with e | e <;> omega
  rcases h₀ 1 with e | e
  · left
    intro i
    rcases h₀ i with e' | e'
    · exact e'
    · rcases abs_eq_abs.mp (h i 1) with k | k <;> omega
  · right
    intro i
    rcases h₀ i with e' | e'
    · rcases abs_eq_abs.mp (h i 1) with k | k <;> omega
    · exact e'

/-- An element of `S(c)` shifts the axis: it cannot turn it around. -/
theorem exists_shift {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c)
    {h : FreeGroup X} (hh : h ∈ lineStabilizer c) :
    ∃ m : ℤ, ∀ i, h * vertex c i = vertex c (i + m) := by
  have maps : ∀ i, ∃ i', vertex c i' = h * vertex c i := fun i => by
    have : h * vertex c i ∈ axis c := by
      rw [← mem_lineStabilizer.mp hh]
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    exact this
  choose σ hσ using maps
  have iso : ∀ i i', |σ i - σ i'| = |i - i'| := fun i i' => by
    rw [← dist_vertex hc cyc, hσ, hσ, dist_mul, dist_vertex hc cyc]
  rcases isometry_int σ iso with s | s
  · exact ⟨σ 0, fun i => by rw [← hσ, s, add_comm]⟩
  · exfalso
    rcases Int.even_or_odd' (σ 0) with ⟨l, hl | hl⟩
    · -- a fixed vertex
      have fix : h * vertex c l = vertex c l := by rw [← hσ, s, hl]; congr 1; ring
      have one : h = 1 := mul_eq_right.mp fix
      have a := hσ 1
      rw [one, one_mul] at a
      have a := vertex_injective hc cyc a
      have b := s 1
      have a₀ := hσ 0
      rw [one, one_mul] at a₀
      have a₀ := vertex_injective hc cyc a₀
      omega
    · -- an edge turned around
      have e₁ : h * vertex c l = vertex c (l + 1) := by rw [← hσ, s, hl]; congr 1; ring
      have e₂ : h * vertex c (l + 1) = vertex c l := by rw [← hσ, s, hl]; congr 1; ring
      have e₃ := vertex_succ hc l
      generalize letterAt c hc l = y at e₃
      have yy : IsReduced [y, y] := by simp [isReduced_cons_cons]
      have : vertex c l = vertex c l * FreeGroup.mk [y, y] := by
        have hy : FreeGroup.mk [y, y] = FreeGroup.mk [y] * FreeGroup.mk [y] := by rw [mul_mk]; rfl
        calc vertex c l = h * vertex c (l + 1) := e₂.symm
          _ = h * vertex c l * FreeGroup.mk [y] := by rw [e₃, mul_assoc]
          _ = _ := by rw [e₁, e₃, hy, mul_assoc]
      have d := dist_of_reduced yy this
      rw [SimpleGraph.dist_self] at d
      simp at d

/-- Statement 3: the homomorphism `τ`. -/
theorem exists_tau {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) :
    ∃ τ : lineStabilizer c →* Multiplicative ℤ, Function.Injective τ ∧
      ∀ (h : lineStabilizer c) (i : ℤ),
        (h : FreeGroup X) * vertex c i = vertex c (i + (τ h).toAdd) := by
  choose t ht using fun h : lineStabilizer c => exists_shift hc cyc h.2
  have inj := vertex_injective hc cyc
  let τ : lineStabilizer c →* Multiplicative ℤ := MonoidHom.mk'
    (fun h => Multiplicative.ofAdd (t h)) fun h h' => by
      rw [← ofAdd_add]
      congr 1
      have := ht (h * h') 0
      rw [Subgroup.coe_mul, mul_assoc, ht h', ht h] at this
      have := inj this
      omega
  refine ⟨τ, fun h h' e => ?_, ht⟩
  have e : t h = t h' := e
  apply Subtype.ext
  have a := ht h 0
  have b := ht h' 0
  rw [vertex_zero, mul_one] at a b
  rw [a, b, e]

/-- `grp.free.axis-of-a-cyclically-reduced-word.proof-nearest-point-of-the-axis`. Let `c` be a
non-empty cyclically reduced word of length `n`, and `a_i = c ^ k y_1 ⋯ y_j` for `i = k n + j`,
`0 ≤ j < n`.

1. `a_0 = e`, `a_{i+1} = a_i y_{j+1}`, `c a_i = a_{i+n}`; the `a_i` are different and
`dist(a_i, a_i') = |i - i'|` in the tree.
2. `dist(r, c r) = ℓ(r⁻¹ c r) = n + 2 dist(r, axis)`, where the distance to the axis is the least of
the numbers `dist(r, a_i)`; so `c` moves each vertex at least `n`, and exactly `n` iff it is on the
axis.
3. The elements `h` with `h (axis) = axis` form a subgroup `S(c)` that contains `c`; there is an
injective homomorphism `τ : S(c) → ℤ` with `h a_i = a_{i + τ(h)}`; and `S(c)` is infinite cyclic. -/
theorem axis_lemma (c : List (X × Bool)) (hc : c ≠ []) (cyc : IsCyclicallyReduced c) :
    ((∀ (k : ℤ) (j : ℕ) (hj : j < c.length),
        vertex c (k * c.length + j) = FreeGroup.mk c ^ k * FreeGroup.mk (c.take j) ∧
        vertex c (k * c.length + j + 1) = vertex c (k * c.length + j) * FreeGroup.mk [c[j]]) ∧
      vertex c 0 = 1 ∧
      (∀ i, FreeGroup.mk c * vertex c i = vertex c (i + c.length)) ∧
      Function.Injective (vertex c) ∧
      ∀ i i', ((tree X).dist (vertex c i) (vertex c i') : ℤ) = |i - i'|) ∧
    (∀ r : FreeGroup X, (tree X).dist r (FreeGroup.mk c * r) = (r⁻¹ * FreeGroup.mk c * r).norm ∧
      (r⁻¹ * FreeGroup.mk c * r).norm = c.length + 2 * axisDist c r ∧
      IsLeast (Set.range fun i : ℤ => (tree X).dist r (vertex c i)) (axisDist c r) ∧
      c.length ≤ (tree X).dist r (FreeGroup.mk c * r) ∧
      ((tree X).dist r (FreeGroup.mk c * r) = c.length ↔ r ∈ axis c)) ∧
    ∃ S : Subgroup (FreeGroup X), (∀ h, h ∈ S ↔ (h * ·) '' axis c = axis c) ∧
      FreeGroup.mk c ∈ S ∧
      (∃ τ : S →* Multiplicative ℤ, Function.Injective τ ∧
        ∀ (h : S) (i : ℤ), (h : FreeGroup X) * vertex c i = vertex c (i + (τ h).toAdd)) ∧
      IsCyclic S ∧ Infinite S := by
  refine ⟨⟨fun k j hj => ⟨vertex_eq c k j hj, ?_⟩, vertex_zero c, mul_vertex hc,
    vertex_injective hc cyc, dist_vertex hc cyc⟩, fun r => ?_, lineStabilizer c,
    fun h => mem_lineStabilizer, self_mem hc, exists_tau hc cyc, ?_⟩
  · rw [vertex_succ hc, letterAt_eq hc _ _ hj]
  · have e : (tree X).dist r (FreeGroup.mk c * r) = (r⁻¹ * FreeGroup.mk c * r).norm := by
      rw [dist_eq, mul_assoc]
    have d := displacement hc cyc r
    refine ⟨e, d, axisDist_isLeast c r, by omega, ?_⟩
    rw [e, d, ← axisDist_eq_zero]
    omega
  · obtain ⟨τ, inj, hτ⟩ := exists_tau hc cyc
    refine ⟨isCyclic_of_injective τ inj, ?_⟩
    -- the powers of `c` move `a_0` to the different vertices `a_{kn}`
    let C : lineStabilizer c := ⟨FreeGroup.mk c, self_mem hc⟩
    refine Infinite.of_injective (fun k : ℤ => C ^ k) fun k k' e => ?_
    have n : 0 < c.length := List.length_pos_iff.mpr hc
    have p : ∀ k : ℤ, ((C ^ k : lineStabilizer c) : FreeGroup X) = vertex c (k * c.length) := by
      intro k
      have := vertex_eq c k 0 n
      simp only [Nat.cast_zero, add_zero, List.take_zero, ← one_eq_mk, mul_one] at this
      rw [this]
      rfl
    have h := congrArg Subtype.val e
    rw [p, p] at h
    have h := vertex_injective hc cyc h
    exact mul_right_cancel₀ (by omega) h

end Arche.Lessons.GroupProofs.FreeWords1.Axis
