import Arche.Lessons.Convex.Hull
import Arche.Lessons.First.G1Between.Separation

set_option autoImplicit false

/-!
The convex hull of a closed set need not be closed. The example is the line `y = 0` in the plane
together with the point `E = (0, 1)`. The hull of a closed and bounded set is closed and bounded.
-/

open Set Filter Topology

namespace Arche.Lessons.First.G1Between.ClosedHull

open Arche.Lessons.First.G1Between.Separation (weights weights_compact)

/-- The line `y = 0`. -/
def axis : Set (Fin 2 → ℝ) := {p | p 1 = 0}

/-- The point `E = (0, 1)`. -/
def top : Fin 2 → ℝ := ![0, 1]

/-- The line `y = 0` and the point `(0, 1)`. -/
def S : Set (Fin 2 → ℝ) := axis ∪ {top}

theorem S_closed : IsClosed S :=
  (isClosed_eq (continuous_apply 1) continuous_const).union isClosed_singleton

theorem axis_convex : Convex ℝ axis := by
  intro p hp q hq s t _ _ _
  have h1 : p 1 = 0 := hp
  have h2 : q 1 = 0 := hq
  simp [axis, h1, h2]

/-- By geo.between.join the hull consists of the points `(1 - t)(s, 0) + t(0, 1) = ((1 - t)s, t)`. -/
theorem mem_hull_iff (p : Fin 2 → ℝ) :
    p ∈ convexHull ℝ S ↔ ∃ s t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = ![(1 - t) * s, t] := by
  rw [S, axis_convex.convexHull_union (convex_singleton _) ⟨0, rfl⟩ (singleton_nonempty _),
    mem_convexJoin]
  constructor
  · rintro ⟨q, hq, e, rfl, a, t, ha, ht, hat, rfl⟩
    have hq : q 1 = 0 := hq
    refine ⟨q 0, t, ht, by linarith, ?_⟩
    obtain rfl : a = 1 - t := by linarith
    funext i; fin_cases i <;> simp [top, hq]
  · rintro ⟨s, t, h0, h1, rfl⟩
    refine ⟨![s, 0], rfl, top, rfl, 1 - t, t, by linarith, h0, by ring, ?_⟩
    funext i; fin_cases i <;> simp [top]

/-- For `t < 1` these are all points at the height `t`, and for `t = 1` it is the point `E`. So the
hull is the strip `0 ≤ y < 1` together with `E`. -/
theorem hull_eq : convexHull ℝ S = {p | 0 ≤ p 1 ∧ p 1 < 1} ∪ {top} := by
  ext p
  rw [mem_hull_iff]
  constructor
  · rintro ⟨s, t, h0, h1, rfl⟩
    rcases h1.lt_or_eq with h | rfl
    · exact Or.inl ⟨by simpa using h0, by simpa using h⟩
    · right; simp [top]
  · rintro (⟨h0, h1⟩ | rfl)
    · refine ⟨p 0 / (1 - p 1), p 1, h0, h1.le, ?_⟩
      have : 1 - p 1 ≠ 0 := by linarith
      funext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp
      · simp
    · exact ⟨0, 1, zero_le_one, le_rfl, by simp [top]⟩

/-- The points `(1, 1 - 1/k)`. -/
noncomputable def run (k : ℕ) : Fin 2 → ℝ := ![1, 1 - 1 / (k : ℝ)]

theorem run_mem {k : ℕ} (hk : 1 ≤ k) : run k ∈ convexHull ℝ S := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [hull_eq]
  refine Or.inl ⟨?_, ?_⟩
  · simpa [run] using inv_le_one_of_one_le₀ h
  · simpa [run] using (by linarith : (0 : ℝ) < k)

theorem run_lim : Tendsto run atTop (𝓝 ![1, 1]) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact tendsto_const_nhds
  · simpa [run] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat

theorem lim_notMem : (![1, 1] : Fin 2 → ℝ) ∉ convexHull ℝ S := by
  rw [hull_eq]
  rintro (⟨-, h⟩ | h)
  · simp at h
  · simpa [top] using congrFun (mem_singleton_iff.1 h) 0

/-- Where the argument breaks: `(1, 1 - 1/k)` is on the segment from `E` to `(k, 0)`. -/
theorem run_segment {k : ℕ} (hk : 1 ≤ k) : run k ∈ segment ℝ top ![(k : ℝ), 0] := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : (k : ℝ) ≠ 0 := by linarith
  refine ⟨1 - 1 / (k : ℝ), 1 / k, ?_, by positivity, by ring, ?_⟩
  · simpa using inv_le_one_of_one_le₀ h
  · funext i; fin_cases i <;> simp [run, top, h']

/-- By geo.convex.caratheodory every point of the hull is an average of exactly `n + 1` points of `S`,
where some weights may be `0`. So the hull is an image of the set of pairs of lists. -/
theorem hull_image {n : ℕ} {T : Set (Fin n → ℝ)} (hT : T.Nonempty) :
    convexHull ℝ T = (fun q : (Fin (n + 1) → Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      ∑ i, q.2 i • q.1 i) '' ((univ.pi fun _ => T) ×ˢ weights (n + 1)) := by
  obtain ⟨p₀, hp₀⟩ := hT
  apply Subset.antisymm
  · intro p hp
    obtain ⟨α, _, z, I, x, hI, hz, hx, h1, rfl⟩ :=
      (Arche.Lessons.Convex.Hull.caratheodory (Fin n → ℝ)).1 T p hp
    rw [Module.finrank_fin_fun] at hI
    obtain ⟨e⟩ : Nonempty (I ↪ Fin (n + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hI)
    -- the places that are not used get the point `p₀` and the weight `0`
    let y : Fin (n + 1) → Fin n → ℝ := Function.extend e (fun i : I => z i) fun _ => p₀
    let l : Fin (n + 1) → ℝ := Function.extend e (fun i : I => x i) 0
    have ye : ∀ i : I, y (e i) = z i := fun i => e.injective.extend_apply _ _ _
    have le : ∀ i : I, l (e i) = x i := fun i => e.injective.extend_apply _ _ _
    have yn : ∀ j ∉ range e, y j = p₀ := fun j hj => Function.extend_apply' _ _ _ hj
    have ln : ∀ j ∉ range e, l j = 0 := fun j hj => Function.extend_apply' _ _ _ hj
    refine ⟨(y, l), ⟨fun j _ => ?_, fun j => ?_, ?_⟩, ?_⟩
    · by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        change y (e i) ∈ T; rw [ye]; exact hz i i.2
      · change y j ∈ T; rw [yn j hj]; exact hp₀
    · by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact (hx i i.2).trans_eq (le i).symm
      · exact (ln j hj).ge
    · rw [← h1, ← Finset.sum_coe_sort I]
      exact (Fintype.sum_of_injective e e.injective _ _ ln fun i => (le i).symm).symm
    · change ∑ j, l j • y j = _
      rw [← Finset.sum_coe_sort I]
      exact (Fintype.sum_of_injective e e.injective _ _ (fun j hj => by rw [ln j hj, zero_smul])
        fun i => by rw [le, ye]).symm
  · rintro _ ⟨⟨y, l⟩, ⟨hy, hl⟩, rfl⟩
    exact (convex_convexHull ℝ T).sum_mem (fun i _ => hl.1 i) hl.2 fun i _ =>
      subset_convexHull ℝ T (hy i trivial)

/-- What is true: the hull of a closed and bounded set is closed and bounded. -/
theorem hull_compact {n : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompact T) :
    IsCompact (convexHull ℝ T) := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simp
  · rw [hull_image ne]
    exact ((isCompact_univ_pi fun _ => hT).prod (weights_compact _)).image (by fun_prop)

/-- geo.between.false-closed-hull.witness. The claim is false. The set `S` of the line `y = 0` and the
point `(0, 1)` is closed, its hull is the strip `0 ≤ y < 1` with the point `(0, 1)`, and the points
`(1, 1 - 1/k)` of the hull converge to `(1, 1)`, which is not in it. They lie on the segments from
`(0, 1)` to `(k, 0)`. The hull of a closed and bounded set in `ℝⁿ` is closed and bounded. -/
theorem false_closed_hull :
    (¬ ∀ (n : ℕ) (T : Set (Fin n → ℝ)), IsClosed T → IsClosed (convexHull ℝ T)) ∧
    (IsClosed S ∧ convexHull ℝ S = {p | 0 ≤ p 1 ∧ p 1 < 1} ∪ {![0, 1]} ∧
      (∀ k : ℕ, 1 ≤ k → ![1, 1 - 1 / (k : ℝ)] ∈ convexHull ℝ S) ∧
      Tendsto (fun k : ℕ => ![1, 1 - 1 / (k : ℝ)]) atTop (𝓝 ![1, 1]) ∧
      ![1, 1] ∉ convexHull ℝ S) ∧
    (∀ k : ℕ, 1 ≤ k → ![1, 1 - 1 / (k : ℝ)] ∈ segment ℝ ![0, 1] ![(k : ℝ), 0]) ∧
    ∀ (n : ℕ) (T : Set (Fin n → ℝ)), IsClosed T → Bornology.IsBounded T →
      IsClosed (convexHull ℝ T) ∧ Bornology.IsBounded (convexHull ℝ T) := by
  refine ⟨fun h => ?_, ⟨S_closed, hull_eq, fun k => run_mem, run_lim, lim_notMem⟩,
    fun k => run_segment, fun n T hc hb => ?_⟩
  · exact lim_notMem ((h 2 S S_closed).mem_of_tendsto run_lim
      ((eventually_ge_atTop 1).mono fun k => run_mem))
  · have := hull_compact (Metric.isCompact_of_isClosed_isBounded hc hb)
    exact ⟨this.isClosed, this.isBounded⟩

end Arche.Lessons.First.G1Between.ClosedHull
