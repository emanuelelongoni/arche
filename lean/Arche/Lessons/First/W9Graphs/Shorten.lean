import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! A walk `v₀, …, v_k` is a `SimpleGraph.Walk`, and `w.getVert i` is `v_i`. -/

namespace Arche.Lessons.First.W9Graphs.Shorten
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x y z : V}

/-- The walk `v₀, …, v_i, v_{j+1}, …, v_m`, if `v_i = v_j`. -/
def leaveOut (p : G.Walk x y) (i j : ℕ) (same : p.getVert i = p.getVert j) : G.Walk x y :=
  (p.take i).append ((p.drop j).copy same.symm rfl)

/-- For `i < j ≤ m` it is shorter. -/
lemma leaveOut_length (p : G.Walk x y) {i j : ℕ} (same : p.getVert i = p.getVert j)
    (lt : i < j) (le : j ≤ p.length) : (leaveOut p i j same).length < p.length := by
  rw [leaveOut, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]
  omega

/-- It uses only vertices of the old walk. -/
lemma leaveOut_support (p : G.Walk x y) (i j : ℕ) (same : p.getVert i = p.getVert j) :
    (leaveOut p i j same).support ⊆ p.support := by
  intro v hv
  rw [leaveOut, Walk.mem_support_append_iff, Walk.support_copy] at hv
  rcases hv with hv | hv
  · exact (p.isSubwalk_take i).support_subset hv
  · exact (p.isSubwalk_drop j).support_subset hv

/-- It uses only edges of the old walk. -/
lemma leaveOut_edges (p : G.Walk x y) (i j : ℕ) (same : p.getVert i = p.getVert j) :
    (leaveOut p i j same).edges ⊆ p.edges := by
  intro e he
  rw [leaveOut, Walk.edges_append, Walk.edges_copy, List.mem_append, Walk.edges_take,
    Walk.edges_drop] at he
  exact he.elim List.mem_of_mem_take List.mem_of_mem_drop

/-- Step 1, part (a). Take a shortest walk among those that use only vertices and edges of `w`. -/
theorem path (w : G.Walk x y) : ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ w.length ∧
    p.support ⊆ w.support ∧ p.edges ⊆ w.edges := by
  classical
  let Inside (p : G.Walk x y) : Prop := p.support ⊆ w.support ∧ p.edges ⊆ w.edges
  have some : ∃ m, ∃ p, Inside p ∧ p.length = m :=
    ⟨_, w, ⟨List.Subset.refl _, List.Subset.refl _⟩, rfl⟩
  obtain ⟨p, inside, len⟩ := Nat.find_spec some
  have least (q : G.Walk x y) (hq : Inside q) : p.length ≤ q.length :=
    len ▸ Nat.find_min' some ⟨q, hq, rfl⟩
  have different (i j : ℕ) (lt : i < j) (le : j ≤ p.length) : p.getVert i ≠ p.getVert j := by
    intro same
    have short := leaveOut_length p same lt le
    have := least (leaveOut p i j same)
      ⟨(leaveOut_support p i j same).trans inside.1, (leaveOut_edges p i j same).trans inside.2⟩
    omega
  refine ⟨p, (Walk.IsPath.getVert_injOn_iff p).mp ?_,
    least w ⟨List.Subset.refl _, List.Subset.refl _⟩, inside⟩
  intro i hi j hj same
  rcases lt_trichotomy i j with lt | eq | lt
  · exact (different i j lt hj same).elim
  · exact eq
  · exact (different j i lt hi same.symm).elim

/-- The distance: the least length of a walk from `x` to `y`. -/
noncomputable def d (G : SimpleGraph V) (x y : V) : ℕ :=
  sInf {k | ∃ w : G.Walk x y, w.length = k}

lemma d_le (w : G.Walk x y) : d G x y ≤ w.length := Nat.sInf_le ⟨w, rfl⟩

/-- In a connected graph the least length is attained. -/
lemma shortest (con : G.Connected) (x y : V) : ∃ w : G.Walk x y, w.length = d G x y := by
  obtain ⟨w⟩ := con.preconnected x y
  exact Nat.sInf_mem (s := {k | ∃ w : G.Walk x y, w.length = k}) ⟨_, w, rfl⟩

/-- Step 2, part (b), first rule: a walk of length `0` is one vertex. -/
lemma zero (con : G.Connected) (x y : V) : d G x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := shortest con x y
    exact Walk.eq_of_length_eq_zero (hw.trans h)
  · rintro rfl
    exact Nat.le_zero.mp (d_le (Walk.nil : G.Walk x x))

/-- Second rule: read a shortest walk backwards. -/
lemma symmetric (con : G.Connected) (x y : V) : d G x y = d G y x := by
  have half (a b : V) : d G a b ≤ d G b a := by
    obtain ⟨w, hw⟩ := shortest con b a
    rw [← hw, ← w.length_reverse]
    exact d_le _
  exact (half x y).antisymm (half y x)

/-- Third rule: join two shortest walks. -/
lemma triangle (con : G.Connected) (x y z : V) : d G x z ≤ d G x y + d G y z := by
  obtain ⟨u, hu⟩ := shortest con x y
  obtain ⟨w, hw⟩ := shortest con y z
  rw [← hu, ← hw, ← Walk.length_append]
  exact d_le _

/-- `comb.walks.shorten.proof`. -/
theorem shorten (G : SimpleGraph V) :
    (∀ (x y : V) (w : G.Walk x y), ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ w.length ∧
      p.support ⊆ w.support ∧ p.edges ⊆ w.edges) ∧
    (G.Connected → ∀ x y z : V, (d G x y = 0 ↔ x = y) ∧ d G x y = d G y x ∧
      d G x z ≤ d G x y + d G y z) :=
  ⟨fun _ _ w => path w, fun con x y z => ⟨zero con x y, symmetric con x y, triangle con x y z⟩⟩

end Arche.Lessons.First.W9Graphs.Shorten
