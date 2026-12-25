import Arche.Lessons.Heights.Basic
import Arche.Lessons.First.W9Graphs.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-!
# Differences come from heights if every round trip adds up to zero

The proof `comb.heights.loops.proof`, step by step. A cycle is Mathlib's `Walk.IsCycle`, and
`isCycle_iff` says that this is a closed walk of length `k ≥ 3` in which `v₁, …, v_k` are different.
-/

namespace Arche.Lessons.Heights.Loops

open Arche.Lessons.Heights.Basic SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A : Type*} [AddCommGroup A] {d : V → V → A}

/-- A closed walk is a cycle in the sense of the text if and only if it is one in Mathlib. -/
theorem isCycle_iff {x : V} (p : G.Walk x x) :
    p.IsCycle ↔ 3 ≤ p.length ∧ Set.InjOn p.getVert {i | 1 ≤ i ∧ i ≤ p.length} := by
  refine ⟨fun h => ⟨h.three_le_length, h.getVert_injOn⟩, fun ⟨h3, hinj⟩ => ?_⟩
  cases p with
  | nil => simp at h3
  | cons e q =>
    rw [Walk.length_cons] at h3 hinj
    have hq : q.IsPath := by
      rw [← Walk.IsPath.getVert_injOn_iff]
      intro i hi j hj hij
      have := @hinj (i + 1) ⟨by omega, by simpa using hi⟩ (j + 1) ⟨by omega, by simpa using hj⟩
        (by simpa using hij)
      omega
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq, fun hm => ?_⟩
    have := hq.length_eq_one_of_mem_edges (by rwa [Sym2.eq_swap])
    omega

/-- Step 1. If `d` comes from heights, two walks with the same ends have the same sum. -/
theorem step1 (H : FromHeights G d) (x y : V) (p q : G.Walk x y) : sum d p = sum d q := by
  obtain ⟨h, hh⟩ := H
  rw [sum_of_heights hh p, sum_of_heights hh q]

/-- Step 2. If two walks with the same ends have the same sum, closed walks have the sum `0`. -/
theorem step2 (H : ∀ (x y : V) (p q : G.Walk x y), sum d p = sum d q) (x : V) (p : G.Walk x x) :
    sum d p = 0 := by
  rw [H x x p .nil, sum_nil]

/-- The cut in step 3: if `v_i = v_j` for `i < j`, the closed walk consists of the closed walk
`v_i, …, v_j` of length `j - i` and the closed walk `v₀, …, v_i, v_{j+1}, …, v_k`. -/
theorem cut {x y : V} (p : G.Walk x y) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) :
    ∃ (b : G.Walk (p.getVert i) (p.getVert i)) (c : G.Walk x y), b.length = j - i ∧
      c.length = p.length - (j - i) ∧ sum d p = sum d b + sum d c := by
  have hv : (p.drop i).getVert (j - i) = p.getVert i := by
    rw [Walk.drop_getVert, h]; congr 1; omega
  refine ⟨((p.drop i).take (j - i)).copy rfl hv,
    (p.take i).append (((p.drop i).drop (j - i)).copy hv rfl), ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · have copy_sum : ∀ {a b a' b' : V} (q : G.Walk a b) (ha : a = a') (hb : b = b'),
        sum d (q.copy ha hb) = sum d q := by
      rintro a b _ _ q rfl rfl; rfl
    conv_lhs => rw [← p.append_take_drop_eq i, ← (p.drop i).append_take_drop_eq (j - i)]
    rw [sum_append, sum_append, sum_append, copy_sum, copy_sum]
    abel

/-- Step 3. If the sum along every cycle is `0`, then the sum along every closed walk is `0`:
a shortest closed walk with another sum would be a cycle. -/
theorem step3 (hd : IsDiff G d) (H : ∀ (x : V) (p : G.Walk x x), p.IsCycle → sum d p = 0)
    (x : V) (p : G.Walk x x) : sum d p = 0 := by
  classical
  by_contra hp
  have hex : ∃ k, ∃ (x : V) (p : G.Walk x x), p.length = k ∧ sum d p ≠ 0 := ⟨_, x, p, rfl, hp⟩
  obtain ⟨v, w, hk, hw⟩ := Nat.find_spec hex
  have short : ∀ (y : V) (q : G.Walk y y), q.length < w.length → sum d q = 0 := by
    intro y q hq
    by_contra hne
    exact Nat.find_min hex (hk ▸ hq) ⟨y, q, rfl, hne⟩
  -- the lengths `0`, `1` and `2` are impossible
  have h3 : 3 ≤ w.length := by
    match w, hw with
    | .nil, hw => exact absurd sum_nil hw
    | .cons e .nil, _ => exact absurd rfl e.ne
    | .cons e (.cons f .nil), hw => exact absurd (by simp [hd _ _ e]) hw
    | .cons e (.cons f (.cons g q)), _ => simp only [Walk.length_cons]; omega
  -- the walk is not a cycle, so a vertex occurs twice
  have hnc : ¬ Set.InjOn w.getVert {i | 1 ≤ i ∧ i ≤ w.length} := fun hinj =>
    hw (H v w ((isCycle_iff w).2 ⟨h3, hinj⟩))
  obtain ⟨i, j, hi, hj, hij, hv⟩ : ∃ i j, 1 ≤ i ∧ j ≤ w.length ∧ i < j ∧
      w.getVert i = w.getVert j := by
    simp only [Set.InjOn, not_forall] at hnc
    obtain ⟨i, hi, j, hj, hv, hne⟩ := hnc
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hi.1, hj.2, hlt, hv⟩
    · exact ⟨j, i, hj.1, hi.2, hlt, hv.symm⟩
  -- both parts are shorter
  obtain ⟨b, c, hb, hc, hs⟩ := cut (d := d) w hij hj hv
  exact hw (by rw [hs, short _ b (by omega), short _ c (by omega), add_zero])

/-- Step 4. If the sum along every closed walk is `0`, then `d` comes from heights: choose a vertex
`o` in each component and let `h x` be the sum along a walk from `o` to `x`. -/
theorem step4 (hd : IsDiff G d) (H : ∀ (x : V) (p : G.Walk x x), sum d p = 0) :
    FromHeights G d := by
  classical
  let o : V → V := fun x => (G.connectedComponentMk x).out
  have ho : ∀ x, G.Reachable (o x) x := fun x =>
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk x))
  let w : ∀ x, G.Walk (o x) x := fun x => (ho x).some
  -- the sum does not depend on the walk
  have indep : ∀ {a x : V} (p q : G.Walk a x), sum d p = sum d q := by
    intro a x p q
    have := H a (p.append q.reverse)
    rw [sum_append, sum_reverse hd] at this
    exact add_neg_eq_zero.1 this
  refine ⟨fun x => sum d (w x), fun x y e => ?_⟩
  have hoxy : o x = o y := by
    simp only [o, ConnectedComponent.sound e.reachable]
  have key : ∀ (a : V) (ha : a = o y) (p : G.Walk a x), sum d (w y) = sum d p + d x y := by
    rintro a rfl p
    rw [indep (w y) (p.append (.cons e .nil)), sum_append]
    simp
  change d x y = sum d (w y) - sum d (w x)
  rw [key _ hoxy (w x), add_sub_cancel_left]

/-- Step 5. On a connected graph the heights are determined by one value, which is arbitrary. -/
theorem step5 (H : FromHeights G d) (hG : G.Connected) (o : V) (a : A) :
    ∃! h : V → A, (∀ x y, G.Adj x y → d x y = h y - h x) ∧ h o = a := by
  obtain ⟨h, hh⟩ := H
  refine ⟨fun x => h x + (a - h o), ⟨fun x y e => by rw [hh x y e, add_sub_add_right_eq_sub], by simp⟩, ?_⟩
  rintro h' ⟨hh', ho'⟩
  have same : ∀ x y, G.Adj x y → h' x - h x = h' y - h y := by
    intro x y e
    have : h y - h x = h' y - h' x := (hh x y e).symm.trans (hh' x y e)
    exact (sub_eq_sub_iff_sub_eq_sub.1 this.symm).symm
  funext x
  have const := First.W9Graphs.Connected.constant hG A (fun x => h' x - h x) same x o
  change h' x - h x = h' o - h o at const
  rw [ho'] at const
  rw [← const]; abel

/-- `comb.heights.loops`, first part: the four statements are equivalent. -/
theorem tfae (hd : IsDiff G d) : List.TFAE [
    FromHeights G d,
    ∀ (x : V) (p : G.Walk x x), sum d p = 0,
    ∀ (x : V) (p : G.Walk x x), p.IsCycle → sum d p = 0,
    ∀ (x y : V) (p q : G.Walk x y), sum d p = sum d q] := by
  tfae_have 1 → 4 := step1
  tfae_have 4 → 2 := step2
  tfae_have 2 → 3 := fun H x p _ => H x p
  tfae_have 3 → 2 := step3 hd
  tfae_have 2 → 1 := step4 hd
  tfae_finish

/-- `comb.heights.loops.proof`: the four statements are equivalent, and if they hold and `G` is
connected, exactly one `h` has the differences `d` and a given value at a given vertex. -/
theorem loops (hd : IsDiff G d) :
    List.TFAE [
      FromHeights G d,
      ∀ (x : V) (p : G.Walk x x), sum d p = 0,
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → sum d p = 0,
      ∀ (x y : V) (p q : G.Walk x y), sum d p = sum d q] ∧
    (FromHeights G d → G.Connected → ∀ (o : V) (a : A),
      ∃! h : V → A, (∀ x y, G.Adj x y → d x y = h y - h x) ∧ h o = a) :=
  ⟨tfae hd, step5⟩

/-- The form used most often: (a) and (c) are equivalent. -/
theorem fromHeights_iff_cycles (hd : IsDiff G d) :
    FromHeights G d ↔ ∀ (x : V) (p : G.Walk x x), p.IsCycle → sum d p = 0 :=
  (tfae hd).out 1 3

/-- If `d` comes from heights, the sum along every closed walk is `0`. -/
theorem closed (H : FromHeights G d) {x : V} (p : G.Walk x x) : sum d p = 0 :=
  step2 (step1 H) x p

end Arche.Lessons.Heights.Loops
