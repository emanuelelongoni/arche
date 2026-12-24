import Mathlib
import Arche.Lessons.Percolation.EvenCycles
import Arche.Lessons.Percolation.Paths

/-! Auxiliary for `Bounds`: the number of the cycles in the dual grid that surround a large square,
and the probability that one of them crosses closed edges only (Peierls). -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.ContourCount
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Crossings Arche.Lessons.Percolation.EvenCycles
open Arche.Lessons.Percolation.Paths

variable {p : I}

/-- The points with coordinates between `-N` and `N`. -/
def square (N : ℕ) : Set Pt := {v | |v.1| ≤ N ∧ |v.2| ≤ N}

/-- `T` consists of the edges of a cycle in the dual grid that surrounds all points of the square. -/
def Around (N : ℕ) (T : Finset (Sym2 Pt)) : Prop :=
  IsCycleSet dual T ∧ ∀ v ∈ square N, Surrounds (T : Set (Sym2 Pt)) v

/-- All edges that are crossed by `T` are closed. -/
def closedOn (T : Finset (Sym2 Pt)) : Set (grid.edgeSet → Bool) :=
  {ω | ∀ e : grid.edgeSet, (cross e).1 ∈ T → ω e = false}

/-- Some cycle around the square crosses closed edges only. -/
def Bad (N : ℕ) : Set (grid.edgeSet → Bool) := ⋃ T ∈ {T | Around N T}, closedOn T

/-- A cycle around the square of length `n` has `n > k ≥ N` for some `k` such that it passes the dual
edge that crosses the edge from `(k, 0)` to `(k + 1, 0)`. Started there it is a word of length `n`
that begins with "up" and does not turn back. -/
lemma around_word {N : ℕ} {T : Finset (Sym2 Pt)} (h : Around N T) :
    ∃ n k : ℕ, N ≤ k ∧ k ≤ n ∧ ∃ l ∈ words n 1, (trace (k, -1) l).Nodup ∧
      ∀ e, e ∈ trace (k, -1) l ↔ e ∈ T := by
  obtain ⟨⟨c, w, hw, hT⟩, s⟩ := h
  have zero_mem : ((0, 0) : Pt) ∈ square N := by simp [square]
  obtain ⟨g, g1, g2, -⟩ := s _ zero_mem
  have inside : ∀ v ∈ square N, g v = 1 := fun v hv => by
    obtain ⟨g', a, b, c⟩ := s v hv
    rwa [unique g1 a g2 b]
  have cr := changes_iff.mp g1
  have edge_mem : ∀ j : ℤ, g (j, 0) ≠ g (j + 1, 0) → s(((j, -1) : Pt), (j, 0)) ∈ T := by
    intro j hj
    have := cr (false, j, 0)
    simp only [ends, χ] at this
    split_ifs at this with a
    · simpa [crossName, edge_val, ends] using a
    · exact absurd (by rw [this, add_zero]) hj
  -- far away on the axis the function is `0`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j : ℤ, M ≤ |j| → g (j, 0) = 0 := by
    obtain ⟨M, hM⟩ := (g2.image fun v => |v.1|).bddAbove
    refine ⟨(M + 1).toNat, fun j hj => ?_⟩
    by_contra c
    have : |j| ≤ M := hM ⟨(j, 0), c, rfl⟩
    omega
  -- a change on the positive axis
  obtain ⟨k, hNk, hk⟩ : ∃ k : ℕ, N ≤ k ∧ s((((k : ℤ), -1) : Pt), ((k : ℤ), 0)) ∈ T := by
    by_contra! c
    have : ∀ i : ℕ, g (((N + i : ℕ) : ℤ), 0) = 1 := fun i => by
      induction i with
      | zero => exact inside _ (by simp [square])
      | succ i ih =>
        by_contra d
        refine c (N + i) (by omega) (edge_mem _ fun e => d ?_)
        rw [← ih, e]; push_cast; rw [add_assoc]
    have a := this M
    rw [hM _ (by rw [abs_of_nonneg (by omega)]; push_cast; omega)] at a
    exact zero_ne_one a
  -- a change on the negative axis
  obtain ⟨j, hj0, hj⟩ : ∃ j : ℤ, j < 0 ∧ s(((j, -1) : Pt), (j, 0)) ∈ T := by
    by_contra! c
    have : ∀ i : ℕ, g (-(i : ℤ), 0) = 1 := fun i => by
      induction i with
      | zero => simpa using inside _ zero_mem
      | succ i ih =>
        by_contra d
        refine c (-((i + 1 : ℕ) : ℤ)) (by omega) (edge_mem _ fun e => d ?_)
        rw [e, ← ih]; push_cast; congr 2; ring
    have a := this M
    rw [hM _ (by rw [abs_neg, abs_of_nonneg (by omega)])] at a
    exact zero_ne_one a
  obtain ⟨q, perm⟩ := start_with w ((hT _).mp hk)
  obtain ⟨l, hl⟩ := exists_word q
  have tr : trace ((k : ℤ), -1) (1 :: l) = s((((k : ℤ), -1) : Pt), ((k : ℤ), 0)) :: q.edges := by
    rw [trace, ← hl]; simp [vec]
  have nd : (trace ((k : ℤ), -1) (1 :: l)).Nodup := by
    rw [tr]; exact perm.nodup_iff.mpr hw.isTrail.edges_nodup
  have mem : ∀ e, e ∈ trace ((k : ℤ), -1) (1 :: l) ↔ e ∈ T := fun e => by
    rw [tr, hT]; exact perm.mem_iff
  refine ⟨l.length, k, hNk, ?_, _, mem_words l 1 _ nd, nd, mem⟩
  -- the cycle also comes to the left of `0`
  have hj := (mem _).mpr hj
  rw [tr, List.mem_cons] at hj
  rcases hj with e | e
  · have := Sym2.eq_iff.mp e
    simp only [Prod.mk.injEq] at this; omega
  · have sup := q.fst_mem_support_of_mem_edges e
    have a := (le_length (q.takeUntil _ sup)).1
    have b := q.length_takeUntil_le_length sup
    have c : l.length = q.length := by
      rw [← length_trace l ((k : ℤ), 0), hl, SimpleGraph.Walk.length_edges]
    rw [abs_of_nonneg (by simp only; omega)] at a
    simp only at a; omega

/-- There are at most `n * 3 ^ (n - 1)` cycles of length `n` around the square, so the probability
that one of them crosses closed edges only is at most the sum of `n * 3 ^ (n - 1) * (1 - p) ^ n` over
`n > N`. Here `n` is `N + i + 1`. -/
lemma prob_bad (N : ℕ) : law grid.edgeSet p (Bad N) ≤
    ∑' i : ℕ, ENNReal.ofReal ((N + i + 1 : ℕ) * 3 ^ (N + i) * (1 - p : ℝ) ^ (N + i + 1)) := by
  let W : ℕ → ℕ → Finset (List (Fin 4)) := fun n k =>
    (words n 1).filter fun l => (trace ((k : ℤ), -1) l).Nodup
  let U : ℕ → Set (grid.edgeSet → Bool) := fun n => ⋃ k ∈ Finset.range (n + 1), ⋃ l ∈ W n k,
    {ω | ∀ e : grid.edgeSet, (cross e).1 ∈ trace ((k : ℤ), -1) l → ω e = false}
  have sub : Bad N ⊆ ⋃ i, U (N + i) := by
    intro ω h
    obtain ⟨T, hT, o⟩ := mem_iUnion₂.mp h
    obtain ⟨n, k, a, b, l, hl, nd, m⟩ := around_word hT
    refine mem_iUnion.mpr ⟨n - N, ?_⟩
    rw [Nat.add_sub_cancel' (a.trans b)]
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), mem_iUnion₂.mpr
      ⟨l, Finset.mem_filter.mpr ⟨hl, nd⟩, fun e he => o e ((m _).mp he)⟩⟩
  have q : (0 : ℝ) ≤ 1 - p := sub_nonneg.mpr p.2.2
  have each : ∀ n, law grid.edgeSet p (U n) ≤
      ENNReal.ofReal ((n + 1 : ℕ) * 3 ^ n * (1 - p : ℝ) ^ (n + 1)) := by
    intro n
    have one : ∀ k, law grid.edgeSet p (⋃ l ∈ W n k,
        {ω | ∀ e : grid.edgeSet, (cross e).1 ∈ trace ((k : ℤ), -1) l → ω e = false}) ≤
        3 ^ n * ENNReal.ofReal (1 - p) ^ (n + 1) := fun k => by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have : ∀ l ∈ W n k, law grid.edgeSet p
          {ω | ∀ e : grid.edgeSet, (cross e).1 ∈ trace ((k : ℤ), -1) l → ω e = false} =
          ENNReal.ofReal (1 - p) ^ (n + 1) := fun l hl => by
        obtain ⟨a, b⟩ := Finset.mem_filter.mp hl
        rw [prob_closed p _ l b, length_of_mem_words n 1 l a]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_words n 1)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => one k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow q, mul_assoc]
    simp
  exact (measure_mono sub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun i => each _))

/-- For `p > 2/3` the sum of `n * (3 (1 - p)) ^ n` over `n > N` is less than `1` for a large `N`. -/
lemma exists_large (hp : (2 : ℝ) / 3 < p) : ∃ N, law grid.edgeSet p (Bad N) < 1 := by
  set ρ : ℝ := 3 * (1 - p) with hρ
  have q : (0 : ℝ) ≤ 1 - p := sub_nonneg.mpr p.2.2
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ < 1 := by rw [hρ]; linarith
  let f : ℕ → ℝ := fun n => n * ρ ^ n
  have sf : Summable f := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
      (by rwa [Real.norm_of_nonneg ρ0])
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add f).eventually_lt_const one_pos).exists_forall_of_atTop
  refine ⟨N, (prob_bad N).trans_lt ?_⟩
  have sg : Summable fun i => f (i + (N + 1)) := (summable_nat_add_iff (N + 1)).mpr sf
  have f0 : ∀ i, 0 ≤ f (i + (N + 1)) := fun i => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ρ0 _)
  refine (tsum_le_tsum (g := fun i => ENNReal.ofReal (f (i + (N + 1)))) fun i => ?_).trans_lt ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ ((i + (N + 1) : ℕ) : ℝ) * (3 * (1 - p : ℝ)) ^ (i + (N + 1))
    rw [show i + (N + 1) = N + i + 1 by omega, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg q _))
      (Nat.cast_nonneg _)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  · rw [← ENNReal.ofReal_tsum_of_nonneg f0 sg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (hN (N + 1) (Nat.le_succ N))

end Arche.Lessons.Percolation.ContourCount
