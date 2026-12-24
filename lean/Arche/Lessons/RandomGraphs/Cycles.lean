import Mathlib
import Arche.Lessons.RandomGraphs.Labelled

/-! The cycles of the random graph `G(n, c/n)` with `0 < c < 1`: the probability that there is one,
and the expected number of vertices on cycles. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Cycles
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.RandomGraphs.Copies Arche.Lessons.RandomGraphs.Labelled

/-! ### Step 1: the number of the cycles with `k` vertices

A cycle with `k` vertices is a subgraph isomorphic to `cycleGraph k`, and a sequence of `k` different
vertices that gives it is an injective map from `Fin k`. -/

lemma card_edges (n : ℕ) [Fintype (cycleGraph (n + 3)).edgeSet] :
    #(cycleGraph (n + 3)).edgeFinset = n + 3 := by
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  have d : ∀ v, (cycleGraph (n + 3)).degree v = 2 := fun v => by
    rw [← cycleGraph_degree_three_le (n := n) (v := v)]
  rw [sum_congr rfl fun v _ => d v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h : 2 * #(cycleGraph (n + 3)).edgeFinset = 2 * (n + 3) := by
    rw [mul_comm 2 (n + 3), h]; congr!
  exact Nat.eq_of_mul_eq_mul_left two_pos h

/-- One can choose the first vertex `r` and the direction `b`. -/
def symmetry (n : ℕ) (z : Fin (n + 3) × Bool) : cycleGraph (n + 3) ≃g cycleGraph (n + 3) where
  toEquiv := if z.2 then Equiv.addLeft z.1 else Equiv.subLeft z.1
  map_rel_iff' {a b} := by
    rcases z with ⟨r, b'⟩
    cases b'
    · simp only [cycleGraph_adj, Bool.false_eq_true, ite_false, Equiv.subLeft_apply,
        sub_sub_sub_cancel_left]
      exact or_comm
    · simp only [cycleGraph_adj, ite_true, Equiv.coe_addLeft, add_sub_add_left_eq_sub]

lemma symmetry_injective (n : ℕ) : Function.Injective (symmetry n) := by
  have ne : (1 : Fin (n + 3)) ≠ -1 := by
    intro h
    have h : (1 : Fin (n + 3)) + 1 = 0 := by nth_rw 1 [h]; exact neg_add_cancel 1
    have := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this
  have t : ∀ r x, symmetry n (r, true) x = r + x := fun r x => rfl
  have f : ∀ r x, symmetry n (r, false) x = r - x := fun r x => rfl
  rintro ⟨r, b⟩ ⟨r', b'⟩ h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  cases b <;> cases b' <;> simp only [t, f, sub_zero, add_zero] at h0 h1 <;> subst h0
  · rfl
  · rw [sub_eq_add_neg] at h1; exact (ne (add_left_cancel h1).symm).elim
  · rw [sub_eq_add_neg] at h1; exact (ne (add_left_cancel h1)).elim
  · rfl

/-- So each cycle comes from (at least) `2 k` sequences. -/
lemma two_mul_le (n : ℕ) : 2 * (n + 3) ≤ Nat.card (cycleGraph (n + 3) ≃g cycleGraph (n + 3)) := by
  have : Finite (cycleGraph (n + 3) ≃g cycleGraph (n + 3)) := DFunLike.finite _
  have h := Nat.card_le_card_of_injective _ (symmetry_injective n)
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_bool, mul_comm] at h

variable {V : Type} [Fintype V]

/-- Step 1. The expected number of cycles with `k` vertices is at most `c ^ k / (2 k)`. -/
lemma mean_cycles {c : ℝ} (hc : 0 ≤ c) (hp : c / Fintype.card V ≤ 1) {k : ℕ} (hk : 3 ≤ k) :
    mean (c / Fintype.card V) (fun G : SimpleGraph V => (G.copyCount (cycleGraph k) : ℝ)) ≤
      c ^ k / (2 * k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have p0 : 0 ≤ c / Fintype.card V := by positivity
  have h := mean_copyCount (V := V) (cycleGraph (n + 3)) (c / Fintype.card V)
  rw [Fintype.card_fin, card_edges] at h
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ mean (c / Fintype.card V) (fun G : SimpleGraph V =>
          (G.copyCount (cycleGraph (n + 3)) : ℝ)) *
          Nat.card (cycleGraph (n + 3) ≃g cycleGraph (n + 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mean_nonneg p0 hp fun G => Nat.cast_nonneg _)
        exact_mod_cast two_mul_le n
    _ = _ := h
    _ ≤ (Fintype.card V : ℝ) ^ (n + 3) * (c / Fintype.card V) ^ (n + 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p0 _)
        exact_mod_cast Nat.descFactorial_le_pow _ _
    _ ≤ c ^ (n + 3) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rcases eq_or_ne (Fintype.card V : ℝ) 0 with h | h
        · rw [h, zero_mul]; exact hc
        · rw [mul_div_cancel₀ _ h]

/-- The vertex `v` lies on a cycle. -/
def OnCycle (G : SimpleGraph V) (v : V) : Prop := ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ v ∈ w.support

omit [Fintype V] in
/-- The vertices of a cycle with `k` vertices form a copy of `cycleGraph k`. -/
lemma exists_copy {G : SimpleGraph V} {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    ∃ U : (cycleGraph w.length).UnlabeledCopy G, ∀ v ∈ w.support, v ∈ U.1.verts := by
  have key {i j : Fin w.length} (h : (j - i).val = 1) : G.Adj (w.getVert i) (w.getVert j) := by
    rcases Nat.lt_or_ge j i with hij | hij
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
      rw [show (i : ℕ) = w.length - 1 by lia, show (j : ℕ) = 0 by lia, Walk.getVert_zero]
      exact w.adj_penultimate hw.not_nil
    · grind [Walk.adj_getVert_succ, Fin.sub_val_of_le]
  let f : Copy (cycleGraph w.length) G := ⟨⟨fun i => w.getVert i, fun {i j} hij =>
      cycleGraph_adj'.mp hij |>.elim (fun h => (key h).symm) key⟩, fun i j hij =>
      Fin.ext (hw.getVert_injOn' i.2 j.2 hij)⟩
  refine ⟨⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩, fun v hv => ?_⟩
  obtain ⟨m, hm, le⟩ := (Walk.mem_support_iff_exists_getVert).mp hv
  have pos := hw.three_le_length
  rcases le.lt_or_eq with lt | e
  · exact ⟨⟨m, lt⟩, trivial, hm⟩
  · refine ⟨⟨0, by omega⟩, trivial, ?_⟩
    change w.getVert 0 = v
    rw [← hm, e, Walk.getVert_zero, Walk.getVert_length]

omit [Fintype V] in
lemma length_le [Fintype V] {G : SimpleGraph V} {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    w.length ∈ Icc 3 (Fintype.card V) := by
  refine mem_Icc.mpr ⟨hw.three_le_length, ?_⟩
  have := Fintype.card_le_of_injective (fun i : Fin w.length => w.getVert i) fun i j hij =>
    Fin.ext (hw.getVert_injOn' i.2 j.2 hij)
  rwa [Fintype.card_fin] at this

/-- The probability of a cycle is at most the sum of the expectations. -/
lemma prob_cycle {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    prob p (fun G : SimpleGraph V => ∃ v, ∃ w : G.Walk v v, w.IsCycle) ≤
      ∑ k ∈ Icc 3 (Fintype.card V), mean p fun G : SimpleGraph V => (G.copyCount (cycleGraph k) : ℝ) := by
  refine (prob_mono h0 h1 (B := fun G => ∃ k ∈ Icc 3 (Fintype.card V),
    1 ≤ G.copyCount (cycleGraph k)) ?_).trans ((prob_exists_le h0 h1 _ _).trans
      (sum_le_sum fun k _ => prob_pos_le h0 h1 fun G => G.copyCount (cycleGraph k)))
  rintro G ⟨v, w, hw⟩
  obtain ⟨U, -⟩ := exists_copy hw
  exact ⟨_, length_le hw, copyCount_pos.mpr ⟨U.1.coeCopy.comp (Iso.toCopy U.2.some)⟩⟩

/-! ### Step 2: the vertices on cycles -/

/-- A cycle with `k` vertices contributes at most `k` vertices. -/
lemma card_onCycle (G : SimpleGraph V) : #(univ.filter fun v => OnCycle G v) ≤
    ∑ k ∈ Icc 3 (Fintype.card V), G.copyCount (cycleGraph k) * k := by
  have sub : (univ.filter fun v => OnCycle G v) ⊆ (Icc 3 (Fintype.card V)).biUnion fun k =>
      (univ : Finset ((cycleGraph k).UnlabeledCopy G)).biUnion fun U => U.1.verts.toFinset := by
    intro v hv
    obtain ⟨u, w, hw, hv⟩ := (mem_filter.mp hv).2
    obtain ⟨U, hU⟩ := exists_copy hw
    simp only [mem_biUnion, mem_univ, true_and, Set.mem_toFinset]
    exact ⟨_, length_le hw, U, hU v hv⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun k _ => ?_))
  refine card_biUnion_le.trans (le_of_eq ?_)
  have c : ∀ U : (cycleGraph k).UnlabeledCopy G, #U.1.verts.toFinset = k := fun U => by
    rw [Set.toFinset_card]
    exact (Fintype.card_congr U.2.some.toEquiv).symm.trans (Fintype.card_fin k)
  rw [sum_congr rfl fun U _ => c U, sum_const, smul_eq_mul, card_univ, copyCount]

/-- The terms of the series are those with `k ≥ 3`. -/
lemma sum_le_tsum {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (hf : Summable f) (n : ℕ) :
    ∑ k ∈ Icc 3 n, f k ≤ ∑' k, f (k + 3) := by
  have := ((summable_nat_add_iff 3).mpr hf).sum_le_tsum (range (n - 2)) fun k _ => h0 _
  refine le_trans (le_of_eq ?_) this
  rw [range_eq_Ico, sum_Ico_add' f 0 (n - 2) 3]
  refine sum_congr ?_ fun _ _ => rfl
  ext k; simp only [mem_Icc, mem_Ico]; omega

/-- x.prob.graphs.cycles.solution, for all `n`. For `n = 0` the graph is empty; for `n ≥ 1` the number
`c / n` is a probability. The series are `∑ c ^ k / (2 k)` and `∑ k c ^ k / (2 k)` for `k ≥ 3`. -/
theorem few_cycles {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) :
    prob (c / n) (fun G : SimpleGraph (Fin n) => ∃ v, ∃ w : G.Walk v v, w.IsCycle) ≤
      ∑' k : ℕ, c ^ (k + 3) / (2 * (k + 3 : ℕ)) ∧
    mean (c / n) (fun G : SimpleGraph (Fin n) => (#(univ.filter fun v => OnCycle G v) : ℝ)) ≤
      c ^ 3 / (2 * (1 - c)) := by
  have p0 : 0 ≤ c / n := by positivity
  have p1 : c / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (by exact_mod_cast hn)]
      exact h1.le.trans (by exact_mod_cast hn)
  have m : ∀ k ∈ Icc 3 n, mean (c / n) (fun G : SimpleGraph (Fin n) =>
      (G.copyCount (cycleGraph k) : ℝ)) ≤ c ^ k / (2 * k) := fun k hk => by
    have := mean_cycles (V := Fin n) h0.le (by rwa [Fintype.card_fin]) (mem_Icc.mp hk).1
    rwa [Fintype.card_fin] at this
  have geo := summable_geometric_of_lt_one h0.le h1
  constructor
  · have h := prob_cycle (V := Fin n) p0 p1
    rw [Fintype.card_fin] at h
    refine h.trans ((sum_le_sum m).trans (sum_le_tsum (f := fun k : ℕ => c ^ k / (2 * k))
      (fun k => by positivity) (geo.of_nonneg_of_le (fun k => by positivity) fun k => ?_) n))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_le_self (by positivity) (by linarith)
  · calc _ ≤ ∑ k ∈ Icc 3 n, mean (c / n) (fun G : SimpleGraph (Fin n) =>
            (G.copyCount (cycleGraph k) : ℝ)) * k := by
          have e : ∀ k : ℕ, mean (c / n) (fun G : SimpleGraph (Fin n) =>
              (G.copyCount (cycleGraph k) : ℝ)) * k =
              mean (c / n) fun G : SimpleGraph (Fin n) => (k * G.copyCount (cycleGraph k) : ℝ) :=
            fun k => by rw [mean_smul, mul_comm]
          simp_rw [e, ← mean_sum]
          refine mean_mono p0 p1 fun G => ?_
          have := card_onCycle G
          rw [Fintype.card_fin] at this
          calc _ ≤ ((∑ k ∈ Icc 3 n, G.copyCount (cycleGraph k) * k : ℕ) : ℝ) := by
                exact_mod_cast this
            _ = _ := by push_cast; exact sum_congr rfl fun k _ => mul_comm _ _
      _ ≤ ∑ k ∈ Icc 3 n, c ^ k / (2 * k) * k :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (m k hk) (Nat.cast_nonneg k)
      _ = ∑ k ∈ Icc 3 n, c ^ k / 2 := sum_congr rfl fun k hk => by
          have : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
          field_simp
      _ ≤ ∑' k : ℕ, c ^ (k + 3) / 2 :=
          sum_le_tsum (f := fun k => c ^ k / 2) (fun k => by positivity) (geo.div_const 2) n
      _ = c ^ 3 / (2 * (1 - c)) := by
          have : 1 - c ≠ 0 := by linarith
          simp_rw [pow_add, mul_div_assoc]
          rw [tsum_mul_right, tsum_geometric_of_lt_one h0.le h1]
          field_simp

end Arche.Lessons.RandomGraphs.Cycles
