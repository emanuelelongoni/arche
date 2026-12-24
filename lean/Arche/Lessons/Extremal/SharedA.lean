import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
open SimpleGraph Finset
/-! Weights on the vertices of a graph: the quadratic form of the edges, and the moves that
collect the weight on a clique. The weights may be real numbers or natural numbers. -/
namespace Arche.Lessons.Extremal.SharedA
open scoped Classical
variable {V R : Type*} [Fintype V] (G : SimpleGraph V)

/-- The sum of `p x * p y` over all edges `xy`, each edge counted once. -/
noncomputable def edgeSum [CommSemiring R] (p : V → R) : R :=
  ∑ e ∈ G.edgeFinset, (e.map p).mul

/-- The sum of the weights of the neighbours. -/
noncomputable def near [CommSemiring R] (p : V → R) (x : V) : R :=
  ∑ y ∈ G.neighborFinset x, p y

/-- The edges at one vertex contribute its weight times the weight of its neighbours. -/
lemma edgesAt [CommSemiring R] (p : V → R) (x : V) :
    ∑ e ∈ G.edgeFinset with x ∈ e, (e.map p).mul = p x * near G p x := by
  have e : (G.edgeFinset.filter (x ∈ ·)) = (G.neighborFinset x).image (fun y => s(x,y)) := by
    ext e
    induction e with | _ a b
    simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, mem_image,
      mem_neighborFinset, Sym2.eq_iff]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · exact ⟨b, h, by simp⟩
      · exact ⟨a, h.symm, by simp⟩
    · rintro ⟨y, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨h, by simp⟩
      · exact ⟨h.symm, by simp⟩
  rw [e, sum_image (fun a _ b _ h => Sym2.congr_right.mp h), near, mul_sum]
  simp

/-- Each edge has two ends. -/
lemma twice [CommSemiring R] (p : V → R) :
    2 * edgeSum G p = ∑ x, p x * near G p x := by
  simp_rw [← edgesAt, sum_filter]
  rw [sum_comm, edgeSum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e with | _ a b
  have ne : a ≠ b := (mem_edgeFinset.mp he).ne
  rw [← sum_filter]
  have : univ.filter (fun x => x ∈ s(a,b)) = {a,b} := by ext; simp
  rw [this, sum_pair ne, two_mul]

/-- If all vertices of positive weight are neighbours, then twice the sum over the edges and the
sum of the squares make up the square of the total weight. -/
lemma onClique [CommSemiring R] (p : V → R)
    (cl : ∀ x y, x ≠ y → p x ≠ 0 → p y ≠ 0 → G.Adj x y) :
    2 * edgeSum G p + ∑ x, p x ^ 2 = (∑ x, p x) ^ 2 := by
  rw [twice, ← sum_add_distrib, sq (∑ x, p x), sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sq, ← mul_add]
  by_cases hx : p x = 0
  · simp [hx]
  congr 1
  rw [near, ← sum_erase_add _ _ (mem_univ x)]
  congr 1
  refine sum_subset (fun y hy => by simp [((G.mem_neighborFinset x y).mp hy).ne']) ?_
  intro y hy hn
  by_contra h
  exact hn ((G.mem_neighborFinset x y).mpr (cl x y (ne_of_mem_erase hy).symm hx h))

/-- The terms of the form that contain two vertices which are not neighbours. -/
lemma splitTwo [CommSemiring R] (p : V → R) {x y : V} (ne : x ≠ y) (na : ¬G.Adj x y) :
    edgeSum G p = p x * near G p x + p y * near G p y +
      ∑ e ∈ G.edgeFinset with x ∉ e ∧ y ∉ e, (e.map p).mul := by
  rw [← edgesAt, ← edgesAt, edgeSum, ← sum_filter_add_sum_filter_not _ (x ∈ ·), add_assoc]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (y ∈ ·), filter_filter, filter_filter]
  congr 1
  refine sum_congr (filter_congr fun e he => ?_) fun _ _ => rfl
  refine ⟨And.right, fun hy => ⟨fun hx => ?_, hy⟩⟩
  rw [(Sym2.mem_and_mem_iff ne).mp ⟨hx, hy⟩] at he
  exact na (mem_edgeFinset.mp he)

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Move the whole weight of `y` to `x`, whose neighbours weigh at least as much. -/
lemma move (p : V → R) (pos : ∀ v, 0 ≤ p v) {x y : V} (ne : x ≠ y) (na : ¬G.Adj x y)
    (hx : p x ≠ 0) (hy : p y ≠ 0) (le : near G p y ≤ near G p x) :
    ∃ q : V → R, (∀ v, 0 ≤ q v) ∧ ∑ v, q v = ∑ v, p v ∧ edgeSum G p ≤ edgeSum G q ∧
      #{v | q v ≠ 0} < #{v | p v ≠ 0} := by
  let q := Function.update (Function.update p y 0) x (p x + p y)
  have qx : q x = p x + p y := by simp [q]
  have qy : q y = 0 := by simp [q, ne.symm]
  have qo (v) (h : v ≠ x) (h' : v ≠ y) : q v = p v := by simp [q, h, h']
  refine ⟨q, fun v => ?_, ?_, ?_, ?_⟩
  · by_cases h : v = x
    · rw [h, qx]; exact add_nonneg (pos x) (pos y)
    by_cases h' : v = y
    · rw [h', qy]
    rw [qo v h h']; exact pos v
  · rw [← add_sum_erase _ q (mem_univ x), ← add_sum_erase _ p (mem_univ x),
      ← add_sum_erase _ q (mem_erase.mpr ⟨ne.symm, mem_univ y⟩),
      ← add_sum_erase _ p (mem_erase.mpr ⟨ne.symm, mem_univ y⟩), qx, qy, zero_add, add_assoc]
    congr 2
    exact sum_congr rfl fun v hv => qo v (by simp_all) (by simp_all)
  · have nx : near G q x = near G p x := sum_congr rfl fun v hv => by
      have a := (G.mem_neighborFinset x v).mp hv
      exact qo v a.ne' (fun h => na (h ▸ a))
    have rest : ∑ e ∈ G.edgeFinset with x ∉ e ∧ y ∉ e, (e.map q).mul =
        ∑ e ∈ G.edgeFinset with x ∉ e ∧ y ∉ e, (e.map p).mul := by
      refine sum_congr rfl fun e he => ?_
      induction e with | _ a b
      simp only [mem_filter, Sym2.mem_iff, not_or] at he
      simp [qo a (Ne.symm he.2.1.1) (Ne.symm he.2.2.1), qo b (Ne.symm he.2.1.2) (Ne.symm he.2.2.2)]
    rw [splitTwo G p ne na, splitTwo G q ne na, rest, nx, qx, qy, zero_mul, add_zero, add_mul]
    gcongr
    exact pos y
  · apply card_lt_card
    refine ⟨fun v hv => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      by_cases h : v = x
      · rwa [h]
      by_cases h' : v = y
      · rwa [h']
      rwa [qo v h h'] at hv
    · have := h (show y ∈ _ by simpa using hy)
      simp [qy] at this

/-- After finitely many moves all vertices of nonzero weight are neighbours of each other. -/
lemma collect (p : V → R) (pos : ∀ v, 0 ≤ p v) :
    ∃ q : V → R, (∀ v, 0 ≤ q v) ∧ ∑ v, q v = ∑ v, p v ∧ edgeSum G p ≤ edgeSum G q ∧
      ∀ x y, x ≠ y → q x ≠ 0 → q y ≠ 0 → G.Adj x y := by
  induction h : #{v | p v ≠ 0} using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases cl : ∀ x y, x ≠ y → p x ≠ 0 → p y ≠ 0 → G.Adj x y
    · exact ⟨p, pos, rfl, le_rfl, cl⟩
    push Not at cl
    obtain ⟨x, y, ne, hx, hy, na⟩ := cl
    have step : ∃ q : V → R, (∀ v, 0 ≤ q v) ∧ ∑ v, q v = ∑ v, p v ∧ edgeSum G p ≤ edgeSum G q ∧
        #{v | q v ≠ 0} < #{v | p v ≠ 0} := by
      rcases le_total (near G p y) (near G p x) with le | le
      · exact move G p pos ne na hx hy le
      · exact move G p pos ne.symm (fun a => na a.symm) hy hx le
    obtain ⟨q, q0, qs, qf, qc⟩ := step
    obtain ⟨r, r0, rs, rf, rc⟩ := ih _ (h ▸ qc) q q0 rfl
    exact ⟨r, r0, rs.trans qs, qf.trans rf, rc⟩
end Arche.Lessons.Extremal.SharedA
