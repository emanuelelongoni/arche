import Arche.Lessons.Next.N12Walks.ClosedStreets
import Arche.Lessons.Next.N12Walks.TreeLayers

/-!
# What the number of streets can tell

The grid of triangles, a half-line with many blind alleys, and the tree with `d` streets at every
corner. The numbers `c G a n` are those of `Next/N12Walks/Layers.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.BlindAlleys
open MeasureTheory Set Filter Topology GraphWalk Escape FewerStreets Layers ClosedStreets

/-! ## Step 1: triangles -/

/-- The six directions of the grid of triangles, in the coordinates of two sides of a triangle. -/
def six : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

/-- The grid of triangles on `ℤ²`. -/
def triangles : SimpleGraph (ℤ × ℤ) := lattice six (by decide) (by decide)

instance : LF triangles := inferInstanceAs (LF (lattice _ _ _))

/-- The point `(x, y)` stands for `x u + y v` with vectors `u, v` of the length `1` and the angle
`60°`, so that `x² + x y + y²` is the square of its length. The streets are the pairs of points at the
distance `1`. -/
lemma triangles_adj (p q : ℤ × ℤ) : triangles.Adj p q ↔
    (q.1 - p.1) ^ 2 + (q.1 - p.1) * (q.2 - p.2) + (q.2 - p.2) ^ 2 = 1 := by
  change q - p ∈ six ↔ _
  rw [← Prod.fst_sub, ← Prod.snd_sub]
  generalize q - p = v
  obtain ⟨x, y⟩ := v
  constructor
  · intro h
    simp only [six, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num
  · intro h
    simp only at h
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x + 2 * y)]
    have hx2 : -1 ≤ x := by nlinarith [sq_nonneg (x + 2 * y)]
    have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x + y)]
    have hy2 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x + y)]
    interval_cases x <;> interval_cases y <;> first | decide | (exfalso; omega)

/-- The point number `i` of the side number `s` of the hexagon with the side `n`. -/
def hexagon (n : ℕ) (s : Fin 6) (i : ℕ) : ℤ × ℤ :=
  match s with
  | 0 => (n - i, i)
  | 1 => (-i, n)
  | 2 => (-n, n - i)
  | 3 => (i - n, -i)
  | 4 => (i, -n)
  | 5 => (n, i - n)

lemma sum_six (f : ℤ × ℤ → ℕ) : ∑ d ∈ six, f d =
    f (1, 0) + (f (-1, 0) + (f (0, 1) + (f (0, -1) + (f (1, -1) + f (-1, 1))))) := by
  rw [six, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- The largest of `|x|`, `|y|`, `|x + y|`. -/
def size (x y : ℤ) : ℕ := max x.natAbs (max y.natAbs (x + y).natAbs)

/-- A corner has one nearer neighbour, and each other point of a side has two. -/
lemma two_nearer (n : ℕ) (s : Fin 6) (i : ℕ) (hi : i < n) :
    ∑ d ∈ six, (if size (hexagon n s i + d).1 (hexagon n s i + d).2 + 1 = n then 1 else 0) =
      if i = 0 then 1 else 2 := by
  have one (p : Prop) [Decidable p] (h : p) : (if p then 1 else 0) = 1 := ite_eq_left h
  have none (p : Prop) [Decidable p] (h : ¬ p) : (if p then 1 else 0) = 0 := ite_eq_right h
  rw [sum_six]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [ite_eq_left rfl]
    fin_cases s
    · rw [none, one, none, none, none, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, none, none, one, none, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, none, none, none, one, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [one, none, none, none, none, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, none, one, none, none, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, none, none, none, none, one] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
  · rw [ite_eq_right pos.ne']
    fin_cases s
    · rw [none, one, none, one, none, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, none, none, one, one, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [one, none, none, none, one, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [one, none, one, none, none, none] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, none, one, none, none, one] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)
    · rw [none, one, none, none, none, one] <;> (simp only [hexagon, size, Prod.mk_add_mk]; omega)

/-- The distance of `(x, y)` from `0` is the largest of `|x|`, `|y|`, `|x + y|`, and
`c n = 12 n - 6`. -/
theorem triangles_count (a : ℤ × ℤ) : triangles.Connected ∧
    ∀ n, 1 ≤ n → c triangles a n = 12 * n - 6 := by
  obtain ⟨h1, -, h3⟩ := Lattice.count (D := six) (sym := by decide) (irr := by decide)
    (fun v => size v.1 v.2) 6 hexagon rfl
    (by
      rintro ⟨x, y⟩ d hd
      simp only [six, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.mk_add_mk, size] <;> omega)
    (by
      rintro ⟨x, y⟩ h
      have h : x ≠ 0 ∨ y ≠ 0 := by
        by_contra! h'; exact h (by rw [h'.1, h'.2]; rfl)
      by_cases h1 : 0 < x ∧ 0 ≤ y
      · exact ⟨(-1, 0), by decide, by simp only [Prod.mk_add_mk, size]; omega⟩
      by_cases h2 : x ≤ 0 ∧ 0 < x + y
      · exact ⟨(0, -1), by decide, by simp only [Prod.mk_add_mk, size]; omega⟩
      by_cases h3 : x + y ≤ 0 ∧ 0 < y
      · exact ⟨(1, -1), by decide, by simp only [Prod.mk_add_mk, size]; omega⟩
      by_cases h4 : x < 0 ∧ y ≤ 0
      · exact ⟨(1, 0), by decide, by simp only [Prod.mk_add_mk, size]; omega⟩
      by_cases h5 : 0 ≤ x ∧ x + y < 0
      · exact ⟨(0, 1), by decide, by simp only [Prod.mk_add_mk, size]; omega⟩
      · exact ⟨(-1, 1), by decide, by simp only [Prod.mk_add_mk, size]; omega⟩)
    (by intro n s i hi; fin_cases s <;> simp only [hexagon, size] <;> omega)
    (by
      rintro ⟨x, y⟩ h
      simp only [size] at h ⊢
      by_cases h1 : 0 < x ∧ 0 ≤ y
      · exact ⟨0, y.natAbs, by omega, by simp only [hexagon, Prod.mk.injEq]; omega⟩
      by_cases h2 : x ≤ 0 ∧ 0 < x + y
      · exact ⟨1, x.natAbs, by omega, by simp only [hexagon, Prod.mk.injEq]; omega⟩
      by_cases h3 : x + y ≤ 0 ∧ 0 < y
      · exact ⟨2, (x + y).natAbs, by omega, by simp only [hexagon, Prod.mk.injEq]; omega⟩
      by_cases h4 : x < 0 ∧ y ≤ 0
      · exact ⟨3, y.natAbs, by omega, by simp only [hexagon, Prod.mk.injEq]; omega⟩
      by_cases h5 : 0 ≤ x ∧ x + y < 0
      · exact ⟨4, x.natAbs, by omega, by simp only [hexagon, Prod.mk.injEq]; omega⟩
      · exact ⟨5, (x + y).natAbs, by omega, by simp only [hexagon, Prod.mk.injEq]; omega⟩)
    (by
      intro n s i s' i' hi hi' h
      fin_cases s <;> fin_cases s' <;> simp only [hexagon, Prod.mk.injEq] at h <;>
        first | exact ⟨rfl, by omega⟩ | (exfalso; omega))
    two_nearer
    a
  exact ⟨h1, fun n hn => by have := h3 n hn; change c triangles a n = _ at this; omega⟩

/-! ## Step 2: a half-line with blind alleys -/

/-- The vertices `k` of the half-line and `4 ^ k` ends of blind alleys at each `k`. -/
abbrev Alley : Type := ℕ ⊕ (Σ k : ℕ, Fin (4 ^ k))

/-- `k` is connected with `k + 1` and with the ends of the blind alleys at `k`. -/
def alleys : SimpleGraph Alley where
  Adj
    | .inl k, .inl l => l = k + 1 ∨ k = l + 1
    | .inl k, .inr e => e.1 = k
    | .inr e, .inl k => e.1 = k
    | .inr _, .inr _ => False
  symm := ⟨by rintro (k | e) (l | e') h <;> simp_all [or_comm]⟩
  loopless := ⟨by rintro (k | e) h <;> simp at h⟩

/-- The vertex of the half-line at which one stands, or at which the blind alley begins. -/
def base : Alley → ℕ
  | .inl k => k
  | .inr e => e.1

instance : LF alleys := ⟨fun x => by
  refine (((Set.finite_singleton (Sum.inl (base x + 1) : Alley)).union
    (Set.finite_singleton (Sum.inl (base x - 1)))).union ((Set.finite_singleton
      (Sum.inl (base x))).union (Set.finite_range fun i : Fin (4 ^ base x) =>
        (Sum.inr ⟨base x, i⟩ : Alley)))).subset ?_
  intro y hy
  rcases x with k | ⟨k, i⟩ <;> rcases y with l | ⟨l, j⟩
  · rcases hy with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  · obtain rfl : l = k := hy
    exact Or.inr (Or.inr ⟨j, rfl⟩)
  · obtain rfl : k = l := hy
    exact Or.inr (Or.inl rfl)
  · exact hy.elim⟩

/-- The distance from the vertex `0`. -/
def height : Alley → ℕ
  | .inl k => k
  | .inr e => e.1 + 1

lemma alleys_dist : alleys.Connected ∧ ∀ x, alleys.dist (.inl 0) x = height x := by
  refine dist_of height rfl ?_ ?_
  · rintro (k | ⟨k, i⟩) (l | ⟨l, j⟩) h
    · rcases h with h | h <;> simp only [height] <;> omega
    · have h : l = k := h
      simp only [height]; omega
    · have h : k = l := h
      simp only [height]; omega
    · exact h.elim
  · rintro (k | ⟨k, i⟩) h
    · rcases k with _ | k
      · exact absurd rfl h
      · exact ⟨.inl k, Or.inr rfl, rfl⟩
    · exact ⟨.inl k, rfl, rfl⟩

/-- There are `1 + 4 ^ n` edges between the distances `n` and `n + 1`. -/
lemma alleys_count (n : ℕ) : c alleys (.inl 0) (n + 1) = 1 + 4 ^ n := by
  classical
  obtain ⟨-, dist⟩ := alleys_dist
  let S : Finset Alley := insert (.inl (n + 1))
    (Finset.univ.image fun i : Fin (4 ^ n) => (.inr ⟨n, i⟩ : Alley))
  have hS : ∀ y, y ∈ S ↔ alleys.dist (.inl 0) y = n + 1 := by
    rintro (k | ⟨k, i⟩)
    · simp [S, dist, height]
    · simp only [S, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Finset.mem_univ,
        true_and, dist, height, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨j, h⟩; cases h; rfl
      · rintro rfl; exact ⟨i, rfl⟩
  have card : S.card = 1 + 4 ^ n := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ fun i j h => by
      cases h; rfl]
    simp [add_comm]
  rw [(layer_eq _ _ S hS).2, ← card, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy := (hS y).1 hy
  rw [dist] at hy
  -- the only nearer neighbour is `n`
  refine Finset.card_eq_one.2 ⟨.inl n, ?_⟩
  ext x
  simp only [Finset.mem_filter, mem_nb, Finset.mem_singleton, dist]
  rcases y with k | ⟨k, i⟩ <;> rcases x with l | ⟨l, j⟩ <;> simp only [height] at hy ⊢
  · constructor
    · rintro ⟨_, h⟩; rw [Nat.add_right_cancel h]
    · intro h; cases h; exact ⟨Or.inr hy, rfl⟩
  · constructor
    · rintro ⟨h, h'⟩
      have h : l = k := h
      omega
    · intro h; cases h
  · constructor
    · rintro ⟨_, h⟩; rw [Nat.add_right_cancel h]
    · intro h; cases h; exact ⟨Nat.add_right_cancel hy, rfl⟩
  · constructor
    · rintro ⟨h, _⟩; exact h.elim
    · intro h; cases h

/-- The sum of the numbers `1 / c n` is less than `4/3`. -/
lemma alleys_sum : Summable (fun n => 1 / (c alleys (.inl 0) (n + 1) : ℝ)) ∧
    ∑' n, 1 / (c alleys (.inl 0) (n + 1) : ℝ) < 4 / 3 := by
  have geo : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (4 / 3) := by
    have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have lt (n : ℕ) : 1 / (c alleys (.inl 0) (n + 1) : ℝ) < (1 / 4 : ℝ) ^ n := by
    rw [alleys_count, one_div_pow]
    push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have s : Summable (fun n => 1 / (c alleys (.inl 0) (n + 1) : ℝ)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => (lt n).le) geo.summable
  exact ⟨s, (s.tsum_lt_tsum (fun n => (lt n).le) (lt 0) geo.summable).trans_eq geo.tsum_eq⟩

/-- The function that falls from `1` to `0` on the first `N` edges of the half-line and is constant
along each blind alley. -/
def fall (N : ℕ) (x : Alley) : ℝ := if base x ≤ N then 1 - base x / N else 0

/-- Only `N` edges of the half-line contribute to its energy. -/
lemma fall_energy (N : ℕ) (hN : 1 ≤ N) : energy alleys (fall N) = 1 / N := by
  classical
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let edge (k : ℕ) : Sym2 Alley := s(.inl k, .inl (k + 1))
  have inj : Function.Injective edge := by
    intro k l h
    rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, h'⟩
    · exact Sum.inl_injective h
    · have h := Sum.inl_injective h
      have h' := Sum.inl_injective h'
      omega
  have val (k : ℕ) (hk : k < N) : square (fall N) (edge k) = (1 / N) ^ 2 := by
    simp only [edge, square, Sym2.lift_mk, fall, base, show k ≤ N by omega,
      show k + 1 ≤ N by omega, ite_true]
    push_cast; field_simp; ring
  have late (k : ℕ) (hk : N ≤ k) : fall N (.inl k) = 0 := by
    rcases hk.eq_or_lt with rfl | lt
    · simp [fall, base, div_self N0]
    · simp [fall, base, not_le.2 lt]
  rw [energy, finsum_mem_eq_sum_of_inter_support_eq (t := (Finset.range N).image edge),
    Finset.sum_image inj.injOn, Finset.sum_congr rfl fun k hk => val k (Finset.mem_range.1 hk),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · field_simp
  · ext e
    simp only [mem_inter_iff, and_congr_left_iff, Finset.coe_image, mem_image, Finset.mem_coe,
      Finset.mem_range]
    intro hs
    constructor
    · intro he
      have up (k : ℕ) (h : edge k ∈ (square (fall N)).support) : k < N := by
        by_contra! h'
        exact h (by simp [edge, square, late k h', late (k + 1) (by omega)])
      induction e with | _ x y => ?_
      rcases x with k | ⟨k, i⟩ <;> rcases y with l | ⟨l, j⟩
      · rcases he with rfl | rfl
        · exact ⟨k, up k hs, rfl⟩
        · have sw : s((.inl (l + 1) : Alley), .inl l) = edge l := Sym2.eq_swap
          rw [sw] at hs ⊢
          exact ⟨l, up l hs, rfl⟩
      · obtain rfl : l = k := he
        exact absurd (by simp [square, show fall N (.inr ⟨l, j⟩) = fall N (.inl l) from rfl]) hs
      · obtain rfl : k = l := he
        exact absurd (by simp [square, show fall N (.inr ⟨k, i⟩) = fall N (.inl k) from rfl]) hs
      · exact he.elim
    · rintro ⟨k, _, rfl⟩
      exact Or.inl rfl

/-- A return to `0` is certain all the same. -/
lemma alleys_return {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Alley}
    (walk : IsWalk alleys (.inl 0) P X) : P.real (returns X (.inl 0)) = 1 := by
  have := walk.prob
  have conn := alleys_dist.1
  have le : deg alleys (.inl 0) * (1 - P.real (returns X (.inl 0))) ≤ 0 := by
    refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
    have := fall_energy (n + 1) (by omega)
    push_cast at this
    rw [← this]
    refine (infimum conn walk).1 ⟨_, by simp [fall, base], ?_, rfl⟩
    refine (near_finite conn (.inl 0) (n + 3)).subset fun x hx hf => hx ?_
    have hf : n + 3 ≤ height x := by rw [← alleys_dist.2]; exact hf
    have : ¬ base x ≤ n + 1 := by
      rcases x with k | ⟨k, i⟩ <;> simp only [height, base] at hf ⊢ <;> omega
    simp [fall, this]
  have d : (1 : ℝ) ≤ deg alleys (.inl 0) := by exact_mod_cast deg_pos conn _
  have p : P.real (returns X (.inl 0)) ≤ 1 := measureReal_le_one
  nlinarith

/-! ## Step 3: the tree -/

section tree
variable {V : Type*} {T : SimpleGraph V} [LF T] {d : ℕ}

lemma tree_count (hT : T.IsTree) (reg : ∀ v, deg T v = d) (a : V) (n : ℕ) :
    c T a (n + 1) = d * (d - 1) ^ n := by
  rw [TreeLayers.c_eq hT, TreeLayers.card_sphere hT reg]

/-- The sum of the numbers `1 / c n` for the tree. -/
lemma tree_sum (hT : T.IsTree) (hd : 3 ≤ d) (reg : ∀ v, deg T v = d) (a : V) :
    HasSum (fun n => 1 / (c T a (n + 1) : ℝ)) (((d : ℝ) - 1) / (d * (d - 2))) := by
  have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have g := (hasSum_geometric_of_lt_one (r := 1 / ((d : ℝ) - 1)) (by
    exact one_div_nonneg.2 (by linarith)) (by
    rw [div_lt_one (by linarith)]; linarith)).mul_left (1 / (d : ℝ))
  have e : 1 / (d : ℝ) * (1 - 1 / ((d : ℝ) - 1))⁻¹ = ((d : ℝ) - 1) / (d * (d - 2)) := by
    have : 1 - 1 / ((d : ℝ) - 1) = (d - 2) / (d - 1) := by field_simp; ring
    rw [this]; field_simp
  rw [e] at g
  refine g.congr_fun fun n => ?_
  rw [tree_count hT reg]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  rw [one_div_pow, one_div_mul_one_div]

/-- What the bound with the numbers `c n` says about a chance `F` of a return: exactly
`F ≥ 1/(d-1)`. -/
lemma tree_bound (hT : T.IsTree) (hd : 3 ≤ d) (reg : ∀ v, deg T v = d) (a : V) (F : ℝ) :
    (∀ n, 1 ≤ n → d * (1 - F) ≤ (∑ k ∈ Finset.Icc 1 n, 1 / (c T a k : ℝ))⁻¹) ↔
      1 / ((d : ℝ) - 1) ≤ F := by
  have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < d - 1 := by linarith
  have h2 : (0 : ℝ) < d - 2 := by linarith
  have h0 : (0 : ℝ) < d := by linarith
  have s := tree_sum hT hd reg a
  have pos (n : ℕ) : (0 : ℝ) < 1 / (c T a (n + 1) : ℝ) := by
    rw [tree_count hT reg]
    have : 0 < d * (d - 1) ^ n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact one_div_pos.2 (by exact_mod_cast this)
  have shift (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, 1 / (c T a k : ℝ) =
      ∑ k ∈ Finset.range n, 1 / (c T a (k + 1) : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
  have e : d * (1 - F) ≤ (((d : ℝ) - 1) / (d * (d - 2)))⁻¹ ↔ 1 / ((d : ℝ) - 1) ≤ F := by
    rw [inv_div, mul_div_assoc, mul_le_mul_iff_right₀ h0, le_div_iff₀ h1, div_le_iff₀ h1]
    constructor <;> intro h <;> nlinarith
  rw [← e]
  constructor
  · intro h
    refine ge_of_tendsto (s.tendsto_sum_nat.inv₀ (by positivity)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← shift]; exact h n hn
  · intro h n hn
    refine h.trans ?_
    rw [shift]
    exact inv_anti₀ (Finset.sum_pos (fun k _ => pos k) ⟨0, Finset.mem_range.2 hn⟩)
      (sum_le_hasSum _ (fun k _ => (pos k).le) s)

end tree

/-- `x.prob.walks.blind-alleys.solution`. (a) In the grid of triangles `c n = 12 n - 6`, and a return
is certain. (b) On the half-line with `4 ^ k` blind alleys at each `k` the sum of the `1 / c n` is less
than `4/3`, and a return to `0` is certain. (c) In the infinite tree with `d ≥ 3` streets at every
corner the bound says that the chance of a return is at least `1/(d-1)`, and this is the chance. -/
theorem blind_alleys.{u, v} :
    (∀ a : ℤ × ℤ, (∀ n, 1 ≤ n → c triangles a n = 12 * n - 6) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ × ℤ},
        IsWalk triangles a P X → P.real (returns X a) = 1) ∧
    ((∀ n, 1 ≤ n → c alleys (.inl 0) n = 1 + 4 ^ (n - 1)) ∧
      Summable (fun n => 1 / (c alleys (.inl 0) (n + 1) : ℝ)) ∧
      ∑' n, 1 / (c alleys (.inl 0) (n + 1) : ℝ) < 4 / 3 ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Alley},
        IsWalk alleys (.inl 0) P X → P.real (returns X (.inl 0)) = 1) ∧
    ∀ {V : Type u} [Infinite V] (T : SimpleGraph V) [LF T], T.IsTree → ∀ d : ℕ, 3 ≤ d →
      (∀ v, (T.neighborSet v).ncard = d) → ∀ a : V,
      (∀ n, 1 ≤ n → c T a n = d * (d - 1) ^ (n - 1)) ∧
      HasSum (fun n => 1 / (c T a (n + 1) : ℝ)) (((d : ℝ) - 1) / (d * (d - 2))) ∧
      (∀ F : ℝ, (∀ n, 1 ≤ n → d * (1 - F) ≤ (∑ k ∈ Finset.Icc 1 n, 1 / (c T a k : ℝ))⁻¹) ↔
        1 / ((d : ℝ) - 1) ≤ F) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V}, IsWalk T a P X →
        (∀ n, 1 ≤ n →
          d * (1 - P.real (returns X a)) ≤ (∑ k ∈ Finset.Icc 1 n, 1 / (c T a k : ℝ))⁻¹) ∧
        P.real (returns X a) = 1 / ((d : ℝ) - 1) := by
  refine ⟨fun a => ?_, ⟨fun n hn => ?_, alleys_sum.1, alleys_sum.2, alleys_return⟩, ?_⟩
  · obtain ⟨conn, count⟩ := triangles_count a
    exact ⟨count, fun walk => certain conn walk
      (linear_diverges (m := 12) (fun n hn => by rw [count n hn]; omega) (c_pos conn a))⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact alleys_count m
  · intro V _ T _ hT d hd reg a
    have reg' := TreeLayers.deg_eq reg
    refine ⟨fun n hn => ?_, tree_sum hT hd reg' a, tree_bound hT hd reg' a, fun {Ω _ P X} walk =>
      ⟨fun n hn => ?_, (Tree.tree T hT d (by omega) reg a).1 P X walk⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact tree_count hT reg' a m
    · have := bound hT.connected walk n hn
      rwa [reg'] at this

end Arche.Lessons.Next.N12Walks.BlindAlleys
