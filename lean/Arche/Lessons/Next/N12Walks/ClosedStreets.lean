import Arche.Lessons.Next.N12Walks.Layers
import Mathlib.Analysis.PSeries

/-!
# No plan of closed streets can lose a walker in the plane

A function of the distance that falls from `k - 1` to `k` by an amount inversely proportional to the
number of the edges there has a small energy. The numbers `c G a n` are those of
`Next/N12Walks/Layers.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.ClosedStreets
open MeasureTheory Set Filter Topology GraphWalk Escape FewerStreets Layers

variable {V : Type*} {G : SimpleGraph V} [LF G]

/-- The energy of a function `r` of the distance that is constant from the distance `n` on. The edges
within one distance contribute `0`. -/
lemma radial (conn : G.Connected) (a : V) (r : ℕ → ℝ) (n : ℕ) (hr : ∀ k, n ≤ k → r k = r n) :
    energy G (fun x => r (G.dist a x)) =
      ∑ k ∈ Finset.range n, c G a (k + 1) * (r k - r (k + 1)) ^ 2 := by
  classical
  have fin (k : ℕ) := layer_finite conn a k
  let T := (Finset.range n).biUnion fun k => (fin (k + 1)).toFinset
  have val {k : ℕ} {e : Sym2 V} (h : e ∈ layer G a (k + 1)) :
      square (fun x => r (G.dist a x)) e = (r k - r (k + 1)) ^ 2 := by
    obtain ⟨_, x, y, rfl, hx, hy⟩ := h
    have : G.dist a x = k := by omega
    simp [square, this, hy]
  rw [energy, finsum_mem_eq_sum_of_inter_support_eq (t := T), Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun e he => val ((fin _).mem_toFinset.1 he), Finset.sum_const,
      nsmul_eq_mul, c, ncard_eq_toFinset_card _ (fin _)]
  · intro k _ k' _ ne
    refine Finset.disjoint_left.2 fun e h h' => ne ?_
    obtain ⟨_, x, y, rfl, hx, hy⟩ := (fin _).mem_toFinset.1 h
    obtain ⟨_, x', y', e, hx', hy'⟩ := (fin _).mem_toFinset.1 h'
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · ext e
    simp only [mem_inter_iff, and_congr_left_iff, T, Finset.coe_biUnion, Finite.coe_toFinset,
      mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_range]
    intro hs
    refine ⟨fun he => ?_, fun ⟨k, _, h⟩ => h.1⟩
    induction e with | _ x y => ?_
    have key : ∀ x y : V, G.Adj x y → G.dist a x < G.dist a y → s(x, y) ∈ (square fun x =>
        r (G.dist a x)).support → ∃ k < n, s(x, y) ∈ layer G a (k + 1) := by
      intro x y adj lt hs
      have := dist_step conn a adj
      refine ⟨G.dist a x, ?_, adj, x, y, rfl, rfl, by omega⟩
      by_contra! h
      exact hs (by simp [square, hr _ h, hr _ (h.trans lt.le)])
    rcases lt_trichotomy (G.dist a x) (G.dist a y) with h | h | h
    · exact key x y he h hs
    · exact absurd (by simp [square, h]) hs
    · have sw : s(x, y) = s(y, x) := Sym2.eq_swap
      rw [sw] at hs ⊢
      exact key y x (SimpleGraph.Adj.symm he) h hs

section walk
variable [Infinite V] {a : V} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V}

/-- Step 1, part (a). -/
theorem bound (conn : G.Connected) (walk : IsWalk G a P X) (n : ℕ) (hn : 1 ≤ n) :
    deg G a * (1 - P.real (returns X a)) ≤ (∑ k ∈ Finset.Icc 1 n, 1 / (c G a k : ℝ))⁻¹ := by
  have hc (k : ℕ) : (0 : ℝ) < c G a (k + 1) := by exact_mod_cast c_pos conn a k
  let R : ℕ → ℝ := fun j => ∑ k ∈ Finset.range j, 1 / (c G a (k + 1) : ℝ)
  have hR : ∑ k ∈ Finset.Icc 1 n, 1 / (c G a k : ℝ) = R n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
  have R0 : 0 < R n := Finset.sum_pos (fun k _ => one_div_pos.2 (hc k)) ⟨0, Finset.mem_range.2 hn⟩
  let r : ℕ → ℝ := fun j => if j ≤ n then 1 - R j / R n else 0
  have rn : r n = 0 := by simp [r, div_self R0.ne']
  have late (k : ℕ) (hk : n ≤ k) : r k = r n := by
    rcases hk.eq_or_lt with rfl | lt
    · rfl
    · rw [rn]; simp [r, not_le.2 lt]
  have value : energy G (fun x => r (G.dist a x)) = (R n)⁻¹ := by
    rw [radial conn a r n late]
    have : ∀ k ∈ Finset.range n, (c G a (k + 1) : ℝ) * (r k - r (k + 1)) ^ 2 =
        1 / (c G a (k + 1) : ℝ) * (1 / R n ^ 2) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have s : R (k + 1) = R k + 1 / (c G a (k + 1) : ℝ) := Finset.sum_range_succ _ _
      have := (hc k).ne'
      have := R0.ne'
      simp only [r, show k ≤ n by omega, show k + 1 ≤ n by omega, ite_true, s]
      field_simp
      ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    change R n * _ = _
    field_simp
  rw [hR, ← value]
  refine (infimum conn walk).1 ⟨_, ?_, ?_, rfl⟩
  · simp [r, R]
  · refine (near_finite conn a n).subset fun x hx hf => hx ?_
    change r (G.dist a x) = 0
    rw [late _ hf, rn]

/-- Step 2, the first half of part (b). -/
theorem certain (conn : G.Connected) (walk : IsWalk G a P X)
    (div : ¬ Summable fun n => 1 / (c G a (n + 1) : ℝ)) : P.real (returns X a) = 1 := by
  have := walk.prob
  have lim := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => by positivity).1 div
  have le : deg G a * (1 - P.real (returns X a)) ≤ 0 := by
    refine ge_of_tendsto (tendsto_inv_atTop_zero.comp lim) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (bound conn walk n hn).trans_eq ?_
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [add_comm])
  have d : (1 : ℝ) ≤ deg G a := by exact_mod_cast deg_pos conn a
  have p : P.real (returns X a) ≤ 1 := measureReal_le_one
  nlinarith

end walk

/-! ## The square grid -/

/-- The four directions of the square grid. -/
def four : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The square grid: `(x, y)` is connected with `(x ± 1, y)` and `(x, y ± 1)`. -/
def grid : SimpleGraph (ℤ × ℤ) := lattice four (by decide) (by decide)

instance : LF grid := inferInstanceAs (LF (lattice _ _ _))

/-- The point number `i` of the side number `s` of the square `|x| + |y| = n`. -/
def side (n : ℕ) (s : Fin 4) (i : ℕ) : ℤ × ℤ :=
  match s with
  | 0 => (n - i, i)
  | 1 => (-i, n - i)
  | 2 => (i - n, -i)
  | 3 => (i, i - n)

lemma sum_four (f : ℤ × ℤ → ℕ) :
    ∑ d ∈ four, f d = f (1, 0) + (f (-1, 0) + (f (0, 1) + f (0, -1))) := by
  rw [four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Step 3. The distance of `(x, y)` from `0` is `|x| + |y|`, and `c n = 8 n - 4`. -/
theorem grid_count (a : ℤ × ℤ) : grid.Connected ∧
    (∀ x, grid.dist a x = (x - a).1.natAbs + (x - a).2.natAbs) ∧
    ∀ n, 1 ≤ n → c grid a n = 8 * n - 4 := by
  obtain ⟨h1, h2, h3⟩ := Lattice.count (D := four) (sym := by decide) (irr := by decide)
    (fun v => v.1.natAbs + v.2.natAbs) 4 side rfl
    (by
      rintro ⟨x, y⟩ d hd
      simp only [four, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp only [Prod.mk_add_mk] <;> omega)
    (by
      rintro ⟨x, y⟩ h
      have h : x ≠ 0 ∨ y ≠ 0 := by
        by_contra! h'; exact h (by rw [h'.1, h'.2]; rfl)
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact ⟨(1, 0), by decide, by simp only [Prod.mk_add_mk]; omega⟩
      · rcases lt_or_ge y 0 with hy | hy
        · exact ⟨(0, 1), by decide, by simp only [Prod.mk_add_mk]; omega⟩
        · exact ⟨(0, -1), by decide, by simp only [Prod.mk_add_mk]; omega⟩
      · exact ⟨(-1, 0), by decide, by simp only [Prod.mk_add_mk]; omega⟩)
    (by intro n s i hi; fin_cases s <;> simp only [side] <;> omega)
    (by
      rintro ⟨x, y⟩ h
      simp only at h ⊢
      by_cases h1 : 0 < x ∧ 0 ≤ y
      · exact ⟨0, y.natAbs, by omega, by simp only [side, Prod.mk.injEq]; omega⟩
      by_cases h2 : x ≤ 0 ∧ 0 < y
      · exact ⟨1, x.natAbs, by omega, by simp only [side, Prod.mk.injEq]; omega⟩
      by_cases h3 : x < 0 ∧ y ≤ 0
      · exact ⟨2, y.natAbs, by omega, by simp only [side, Prod.mk.injEq]; omega⟩
      · exact ⟨3, x.natAbs, by omega, by simp only [side, Prod.mk.injEq]; omega⟩)
    (by
      intro n s i s' i' hi hi' h
      fin_cases s <;> fin_cases s' <;> simp only [side, Prod.mk.injEq] at h <;>
        first | exact ⟨rfl, by omega⟩ | (exfalso; omega))
    (by
      intro n s i hi
      rw [sum_four]
      fin_cases s <;> simp only [side, Prod.mk_add_mk] <;> grind)
    a
  exact ⟨h1, h2, fun n hn => by have := h3 n hn; change c grid a n = _ at this; omega⟩

lemma linear_diverges {f : ℕ → ℕ} {m : ℕ} (h : ∀ n, 1 ≤ n → f n ≤ m * n) (pos : ∀ n, 0 < f (n + 1)) :
    ¬ Summable fun n => 1 / (f (n + 1) : ℝ) := by
  intro s
  have hm : (0 : ℝ) < m := by
    have := (pos 0).trans_le (h 1 le_rfl)
    exact_mod_cast (by omega : 0 < m)
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (s.mul_left (m : ℝ))
  have h1 : (0 : ℝ) < f (n + 1) := by exact_mod_cast pos n
  have h2 : (f (n + 1) : ℝ) ≤ m * (n + 1 : ℕ) := by exact_mod_cast h (n + 1) (by omega)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) h1, one_mul]
  exact h2

/-- `prob.walks.closed-streets.proof`. Parts (a) and (b) for an infinite connected graph `G` in which
every vertex has only finitely many neighbours and a walk `X` from `a`; `c G a k` is the number of the
edges between the distances `k - 1` and `k`. In (b) the walk `Y` goes on a connected subgraph that
contains `a` and at least one edge. Part (c) is about the connected subgraphs of the square grid with
at least one edge, and any vertex `b` of them. -/
theorem closed_streets.{u, v, v'} :
    (∀ {V : Type u} [Infinite V] {G : SimpleGraph V} [LF G], G.Connected → ∀ (a : V)
      {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V}, IsWalk G a P X →
      (∀ n, 1 ≤ n →
        deg G a * (1 - P.real (returns X a)) ≤ (∑ k ∈ Finset.Icc 1 n, 1 / (c G a k : ℝ))⁻¹) ∧
      ((¬ Summable fun n => 1 / (c G a (n + 1) : ℝ)) → P.real (returns X a) = 1 ∧
        ∀ (H : G.Subgraph) (ha : a ∈ H.verts), H.Connected → H.edgeSet.Nonempty →
          ∀ {Ω' : Type v'} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y : ℕ → Ω' → H.verts},
            IsWalk H.coe ⟨a, ha⟩ Q Y → Q.real (returns Y ⟨a, ha⟩) = 1)) ∧
    ∀ (H : grid.Subgraph), H.Connected → H.edgeSet.Nonempty → ∀ (b : H.verts)
      {Ω' : Type v'} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y : ℕ → Ω' → H.verts},
        IsWalk H.coe b Q Y → Q.real (returns Y b) = 1 := by
  refine ⟨fun {V} _ {G} _ conn a Ω _ P X walk => ⟨bound conn walk, fun div => ?_⟩, ?_⟩
  · have one := certain conn walk div
    exact ⟨one, fun H ha hconn hedge Ω' _ Q Y walk' =>
      ((fewer_streets conn walk).2 H ha hconn hedge walk').2 one⟩
  · intro H hconn hedge b Ω' _ Q Y walk'
    obtain ⟨conn, -, count⟩ := grid_count b
    have div : ¬ Summable fun n => 1 / (c grid (b : ℤ × ℤ) (n + 1) : ℝ) :=
      linear_diverges (m := 8) (fun n hn => by rw [count n hn]; omega) (c_pos conn _)
    -- there is a walk on the whole grid
    obtain ⟨_, P, walk⟩ := exists_walk grid (deg_pos conn) b
    exact ((fewer_streets conn walk).2 H b.2 hconn hedge walk').2 (certain conn walk div)

end Arche.Lessons.Next.N12Walks.ClosedStreets
