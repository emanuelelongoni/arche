import Mathlib
import Arche.Lessons.Percolation.Critical
import Arche.Lessons.Percolation.Contours
import Arche.Lessons.Percolation.ContourCount

/-! The critical value of the square grid lies between `1/3` and `2/3`: count paths and contours. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Bounds
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Crossings
open Arche.Lessons.Percolation.Paths Arche.Lessons.Percolation.ContourCount

lemma grid_connected : grid.Connected :=
  { preconnected := Grid.connected, nonempty := ⟨(0, 0)⟩ }

variable {p : I}

/-! ### Step 1: `1/3 ≤ p_c` -/

/-- If the cluster of `0` is infinite, there is an open path of length `n` from `0`. -/
lemma exists_open_path {ω : grid.edgeSet → Bool} (h : (cluster ω (0, 0)).Infinite) (n : ℕ) :
    ∃ l ∈ Finset.univ.biUnion (words n), (trace (0, 0) l).Nodup ∧
      ∀ e : grid.edgeSet, e.1 ∈ trace (0, 0) l → ω e = true := by
  obtain ⟨w, hw, far⟩ := h.exists_notMem_finset (finite_square n).toFinset
  obtain ⟨⟨q, hq⟩⟩ : Nonempty ((openGraph ω).Path (0, 0) w) := ⟨(Classical.choice hw).toPath⟩
  obtain ⟨l, hl⟩ := exists_word (q.mapLe (openGraph_le ω))
  have edges : trace (0, 0) l = q.edges := hl.trans (SimpleGraph.Walk.edges_mapLe_eq_edges _ _)
  have len : n + 1 ≤ l.length := by
    rw [← length_trace l (0, 0), edges, SimpleGraph.Walk.length_edges]
    have := le_length (q.mapLe (openGraph_le ω))
    rw [SimpleGraph.Walk.length_mapLe] at this
    simp only [zero_sub, abs_neg] at this
    by_contra c
    refine far (by rw [Finite.mem_toFinset]; constructor <;> omega)
  have nd : (trace (0, 0) (l.take (n + 1))).Nodup := by
    rw [trace_take, edges]; exact hq.isTrail.edges_nodup.sublist (List.take_sublist _ _)
  have ln : (l.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
  refine ⟨l.take (n + 1), ?_, nd, fun e he => ?_⟩
  · cases hc : l.take (n + 1) with
    | nil => rw [hc] at ln; simp at ln
    | cons d m =>
      rw [hc] at nd ln
      have := mem_words m d _ nd
      rw [show m.length = n by simpa using ln] at this
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, this⟩
  · rw [trace_take, edges] at he
    have he := List.mem_of_mem_take he
    obtain ⟨⟨u, v⟩, a⟩ := e
    exact (q.edges_subset_edgeSet he).2

/-- `θ_0(p) ≤ 4 * 3 ^ (n - 1) * p ^ n`, here with `n + 1` for `n`. -/
lemma θ_le (n : ℕ) : θ grid (0, 0) p ≤ 4 * 3 ^ n * (p : ℝ) ^ (n + 1) := by
  let W := (Finset.univ.biUnion (words n)).filter fun l => (trace (0, 0) l).Nodup
  have sub : {ω : grid.edgeSet → Bool | (cluster ω (0, 0)).Infinite} ⊆
      ⋃ l ∈ W, {ω | ∀ e : grid.edgeSet, e.1 ∈ trace (0, 0) l → ω e = true} := by
    intro ω h
    obtain ⟨l, hl, nd, o⟩ := exists_open_path h n
    exact mem_iUnion₂.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, nd⟩, o⟩
  have le := (measureReal_mono (μ := law grid.edgeSet p) sub
    (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have each : ∀ l ∈ W, (law grid.edgeSet p).real
      {ω | ∀ e : grid.edgeSet, e.1 ∈ trace (0, 0) l → ω e = true} = (p : ℝ) ^ (n + 1) := by
    intro l hl
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hl
    obtain ⟨d, -, c⟩ := Finset.mem_biUnion.mp a
    rw [measureReal_def, prob_open p _ l b, length_of_mem_words n d l c, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal p.2.1]
  rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul] at le
  refine le.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 _))
  exact_mod_cast (Finset.card_filter_le _ _).trans (card_all_words n)

/-- Step 1. -/
theorem lower : (1 : ℝ) / 3 ≤ pc grid := by
  refine le_of_forall_lt fun c hc => ?_
  have hc : max c 0 < 1 / 3 := max_lt hc (by norm_num)
  obtain ⟨q, q0, q1⟩ := exists_between hc
  have h0 : 0 < q := (le_max_right _ _).trans_lt q0
  let p : I := ⟨q, h0.le, by linarith⟩
  have zero : θ grid (0, 0) p = 0 := by
    have lim : Tendsto (fun n : ℕ => 4 * q * (3 * q) ^ n) atTop (𝓝 (4 * q * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul _
    rw [mul_zero] at lim
    refine le_antisymm (ge_of_tendsto' lim fun n => (θ_le n).trans_eq ?_) measureReal_nonneg
    change 4 * 3 ^ n * q ^ (n + 1) = _
    rw [mul_pow, pow_succ]; ring
  have none : ∀ᵐ ω ∂law grid.edgeSet p, ¬ Percolates ω := by
    refine (Critical.percolates_iff p).2 fun v => ?_
    rcases (Critical.critical grid_connected).2.1 p h0 with a | a
    · exact absurd zero (a _).ne'
    · exact a v
  have le : p ≤ pc grid := le_sSup (by simpa [ae_iff] using none)
  exact ((le_max_left _ _).trans_lt q0).trans_le le

/-! ### Step 2: `p_c ≤ 2/3` -/

/-! #### The square and its outside -/

/-- The edges between points of the square. -/
def inner (N : ℕ) : Set grid.edgeSet := {e | ∀ v ∈ e.1, v ∈ square N}

lemma inner_finite (N : ℕ) : (inner N).Finite := by
  have fin : (Set.image2 (fun u v => s(u, v)) (square N) (square N)).Finite :=
    (finite_square N).image2 _ (finite_square N)
  refine (fin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨u, v⟩, a⟩ h
  exact ⟨u, h u (Sym2.mem_mk_left _ _), v, h v (Sym2.mem_mk_right _ _), rfl⟩

/-- A cycle around the square crosses no edge inside of the square. -/
lemma not_inner {N : ℕ} {T : Finset (Sym2 Pt)} (h : Around N T) {e : grid.edgeSet}
    (he : (cross e).1 ∈ T) : e ∉ inner N := by
  intro c
  obtain ⟨⟨u, v⟩, a⟩ := e
  obtain ⟨g, g1, g2, x⟩ := h.2 u (c u (Sym2.mem_mk_left _ _))
  obtain ⟨g', g1', g2', y⟩ := h.2 v (c v (Sym2.mem_mk_right _ _))
  obtain rfl := unique g1 g1' g2 g2'
  exact (g1 _ u v rfl).mpr he (x.trans y.symm)

lemma measurableSet_bad (N : ℕ) : MeasurableSet (Bad N) := by
  refine .biUnion (Set.to_countable _) fun T _ => ?_
  have : closedOn T = ⋂ e : grid.edgeSet, ⋂ _ : (cross e).1 ∈ T, {ω | ω e = false} := by
    ext ω; simp [closedOn]
  rw [this]
  exact .iInter fun e => .iInter fun _ =>
    (by fun_prop : Measurable fun ω : grid.edgeSet → Bool => ω e) (measurableSet_singleton false)

/-- The event that there is no such cycle depends only on the edges that are not inside of the
square. -/
lemma dependsOn_bad (N : ℕ) : DependsOn (· ∈ (Bad N)ᶜ) (inner N)ᶜ := by
  intro x y h
  refine congrArg Not (propext ?_)
  change x ∈ Bad N ↔ y ∈ Bad N
  simp only [Bad, mem_iUnion]
  refine exists_congr fun T => exists_congr fun hT => ?_
  exact forall_congr' fun e => forall_congr' fun he => by rw [h e (not_inner hT he)]

lemma int_square {N : ℕ} {f : ℤ → Prop} (h0 : f 0)
    (h : ∀ k : ℤ, |k| ≤ N → |k + 1| ≤ N → (f k ↔ f (k + 1))) (k : ℤ) (hk : |k| ≤ N) : f k := by
  replace hk := abs_le.mp hk
  have m : ∀ j : ℤ, -N ≤ j → j ≤ N → |j| ≤ N := fun j a b => abs_le.mpr ⟨a, b⟩
  induction k using Int.induction_on with
  | zero => exact h0
  | succ k ih =>
    exact (h k (m _ (by omega) (by omega)) (m _ (by omega) (by omega))).mp
      (ih ⟨by omega, by omega⟩)
  | pred k ih =>
    refine (h (-k - 1) (m _ (by omega) (by omega)) (m _ (by omega) (by omega))).mpr ?_
    rw [sub_add_cancel]; exact ih ⟨by omega, by omega⟩

/-- If all edges inside of the square are open, the square lies in one cluster. -/
lemma square_subset {N : ℕ} {ω : grid.edgeSet → Bool} (h : ∀ e ∈ inner N, ω e = true) :
    square N ⊆ cluster ω (0, 0) := by
  have step : ∀ n : Name, (ends n).1 ∈ square N → (ends n).2 ∈ square N →
      (openGraph ω).Adj (ends n).1 (ends n).2 := fun n a b =>
    ⟨adj_ends n, h ⟨_, adj_ends n⟩ fun v hv => by
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      exacts [a, b]⟩
  have eqv : ∀ n : Name, (ends n).1 ∈ square N → (ends n).2 ∈ square N →
      ((ends n).1 ∈ cluster ω (0, 0) ↔ (ends n).2 ∈ cluster ω (0, 0)) := fun n a b =>
    ⟨fun r => SimpleGraph.Reachable.trans r (step n a b).reachable,
      fun r => SimpleGraph.Reachable.trans r (step n a b).reachable.symm⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have z : |(0 : ℤ)| ≤ N := by simp
  have row : (x, (0 : ℤ)) ∈ cluster ω (0, 0) := int_square (f := fun k => (k, (0 : ℤ)) ∈ cluster ω (0, 0))
    (mem_cluster_self _ _) (fun k a b => eqv (false, k, 0) ⟨a, z⟩ ⟨b, z⟩) x hx
  exact int_square (f := fun k => (x, k) ∈ cluster ω (0, 0)) row
    (fun k a b => eqv (true, x, k) ⟨hx, a⟩ ⟨hx, b⟩) y hy

lemma cluster_connected (ω : grid.edgeSet → Bool) (v : Pt) :
    (grid.induce (cluster ω v)).Connected := by
  have r : ∀ w (h : w ∈ cluster ω v),
      (grid.induce (cluster ω v)).Reachable ⟨v, mem_cluster_self ω v⟩ ⟨w, h⟩ := by
    intro w h
    have h' := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    induction h' with
    | refl => exact .refl _
    | @tail x y a b ih =>
      have hx : x ∈ cluster ω v := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr a
      have adj : (grid.induce (cluster ω v)).Adj ⟨x, hx⟩ ⟨y, h⟩ := openGraph_le ω b
      exact (ih hx).trans adj.reachable
  exact { preconnected := fun x y => (r x.1 x.2).symm.trans (r y.1 y.2)
          nonempty := ⟨⟨v, mem_cluster_self ω v⟩⟩ }

/-- If no cycle around the square crosses closed edges only and all edges inside of the square are
open, the cluster that contains the square is infinite. -/
lemma infinite_of_good {N : ℕ} {ω : grid.edgeSet → Bool} (a : ω ∉ Bad N)
    (h : ∀ e ∈ inner N, ω e = true) : (cluster ω (0, 0)).Infinite := by
  intro fin
  obtain ⟨c, w, hw, s, b⟩ := Contours.part_b _ fin (cluster_connected ω (0, 0))
  have e : ((w.edges.toFinset : Finset (Sym2 Pt)) : Set (Sym2 Pt)) = {f | f ∈ w.edges} := by
    ext; simp
  refine a (mem_iUnion₂.mpr ⟨w.edges.toFinset, ⟨⟨c, w, hw, fun _ => List.mem_toFinset⟩,
    fun v hv => by rw [e]; exact s v (square_subset h hv)⟩, fun f hf => ?_⟩)
  obtain ⟨u, hu, v, hv, g⟩ := b f (List.mem_toFinset.mp hf)
  obtain ⟨f, hf'⟩ := f
  subst g
  by_contra o
  have adj : (openGraph ω).Adj u v := ⟨hf', by simpa using o⟩
  exact hv (SimpleGraph.Reachable.trans hu adj.reachable)

lemma θ_pos (hp : (2 : ℝ) / 3 < p) : 0 < θ grid (0, 0) p := by
  obtain ⟨N, hN⟩ := exists_large hp
  let B : Set (grid.edgeSet → Bool) := {ω | ∀ e ∈ (inner_finite N).toFinset, ω e = true}
  have mB : MeasurableSet B := by
    have : B = Set.pi ((inner_finite N).toFinset : Set grid.edgeSet) fun _ => {true} := rfl
    rw [this]; exact .pi (Finset.countable_toSet _) fun _ _ => .of_discrete
  have hB : DependsOn (· ∈ B) (inner N) := fun x y h => propext
    (forall₂_congr fun e he => by rw [h e ((inner_finite N).mem_toFinset.mp he)])
  have i := law_inter (p := p) (measurableSet_bad N).compl mB (dependsOn_bad N) hB
    disjoint_compl_left
  have p0 : (0 : ℝ) < p := by linarith
  have pos : 0 < law grid.edgeSet p ((Bad N)ᶜ ∩ B) := by
    rw [i, law_open]
    refine ENNReal.mul_pos ?_ (pow_ne_zero _ (ENNReal.ofReal_pos.mpr p0).ne')
    rw [prob_compl_eq_one_sub (measurableSet_bad N)]
    exact (tsub_pos_of_lt hN).ne'
  refine ENNReal.toReal_pos (pos.trans_le (measure_mono fun ω h => ?_)).ne' (measure_ne_top _ _)
  exact infinite_of_good h.1 fun e he => h.2 e ((inner_finite N).mem_toFinset.mpr he)

/-- Step 2. -/
theorem upper : (pc grid : ℝ) ≤ 2 / 3 := by
  have : pc grid ≤ ⟨2 / 3, by norm_num, by norm_num⟩ := by
    refine sSup_le fun q hq => not_lt.mp fun a => ?_
    have a : (2 : ℝ) / 3 < q := a
    have yes := (Critical.percolates_iff q).1 ⟨_, θ_pos a⟩
    have none : ∀ᵐ ω ∂law grid.edgeSet q, ¬ Percolates ω := by simpa [ae_iff] using hq
    obtain ⟨ω, b, c⟩ := (yes.and none).exists
    exact c b
  exact this

/-- prob.percolation.bounds.proof. -/
theorem bounds : (1 : ℝ) / 3 ≤ pc grid ∧ (pc grid : ℝ) ≤ 2 / 3 := ⟨lower, upper⟩

end Arche.Lessons.Percolation.Bounds
