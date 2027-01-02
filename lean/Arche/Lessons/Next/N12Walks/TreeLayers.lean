import Arche.Lessons.Next.N12Walks.Layers
import Arche.Lessons.Next.N12Walks.Tree

/-!
# Counting in a tree

In a tree in which every vertex has `d ≥ 2` neighbours there are `d (d - 1) ^ n` vertices at the
distance `n + 1` from `a`, and each of them has one neighbour at the distance `n`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.TreeLayers
open Set GraphWalk FewerStreets Layers

variable {V : Type*} {T : SimpleGraph V} [LF T] {d : ℕ}

/-- The vertices at the distance `n` from `a`. -/
def sphere (hT : T.IsTree) (a : V) (n : ℕ) : Finset V := (sphere_finite hT.connected a n).toFinset

lemma mem_sphere (hT : T.IsTree) {a x : V} {n : ℕ} : x ∈ sphere hT a n ↔ T.dist a x = n := by
  simp [sphere]

omit [LF T] in
/-- A vertex `x ≠ a` has one neighbour that is nearer to `a`, and all others are farther away. -/
lemma nearer (hT : T.IsTree) {x a : V} (ne : x ≠ a) :
    ∃ z, T.Adj x z ∧ T.dist a z + 1 = T.dist a x ∧
      ∀ y, T.Adj x y → y ≠ z → T.dist a y = T.dist a x + 1 := by
  simpa only [SimpleGraph.dist_comm (u := a)] using Tree.neighbours hT ne

/-- So the edges to the distance `n + 1` are as many as the vertices there. -/
lemma c_eq (hT : T.IsTree) (a : V) (n : ℕ) : c T a (n + 1) = (sphere hT a (n + 1)).card := by
  classical
  rw [(layer_eq a (n + 1) (sphere hT a (n + 1)) fun y => mem_sphere hT).2, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy := (mem_sphere hT).1 hy
  obtain ⟨z, adj, hz, far⟩ := nearer hT (a := a) (x := y) (by rintro rfl; simp at hy)
  refine Finset.card_eq_one.2 ⟨z, ?_⟩
  ext x
  simp only [Finset.mem_filter, mem_nb, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hx⟩
    by_contra ne
    have := far x h ne
    omega
  · rintro rfl; exact ⟨adj, by omega⟩

/-- The number of the vertices at the distance `n + 1`. -/
lemma card_sphere (hT : T.IsTree) (reg : ∀ v, deg T v = d) (a : V) (n : ℕ) :
    (sphere hT a (n + 1)).card = d * (d - 1) ^ n := by
  classical
  induction n with
  | zero =>
    have : sphere hT a 1 = nb T a := by ext x; simp [mem_sphere]
    rw [zero_add, this, pow_zero, mul_one]; exact reg a
  | succ n ih =>
    have e : sphere hT a (n + 1 + 1) = (sphere hT a (n + 1)).biUnion fun x =>
        (nb T x).filter fun y => T.dist a y = n + 1 + 1 := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_sphere, mem_nb]
      refine ⟨fun hy => ?_, fun ⟨x, _, _, h⟩ => h⟩
      obtain ⟨z, adj, hz, -⟩ := nearer hT (a := a) (x := y) (by rintro rfl; simp at hy)
      exact ⟨z, by omega, adj.symm, hy⟩
    rw [e, Finset.card_biUnion, Finset.sum_congr rfl (g := fun _ => d - 1), Finset.sum_const, ih,
      smul_eq_mul, pow_succ, mul_assoc]
    · intro x hx
      have hx := (mem_sphere hT).1 hx
      obtain ⟨z, adj, hz, far⟩ := nearer hT (a := a) (x := x) (by rintro rfl; simp at hx)
      have : (nb T x).filter (fun y => T.dist a y = n + 1 + 1) = (nb T x).erase z := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, mem_nb]
        constructor
        · rintro ⟨h, hy⟩; exact ⟨by rintro rfl; omega, h⟩
        · rintro ⟨ne, h⟩; exact ⟨h, by rw [far y h ne, hx]⟩
      rw [this, Finset.card_erase_of_mem (mem_nb.2 adj)]
      exact congrArg (· - 1) (reg x)
    · intro x hx x' hx' ne
      refine Finset.disjoint_left.2 fun y h h' => ne ?_
      simp only [Finset.mem_filter, mem_nb] at h h'
      have hx := (mem_sphere hT).1 hx
      have hx' := (mem_sphere hT).1 hx'
      obtain ⟨z, -, -, far⟩ := nearer hT (a := a) (x := y) (by rintro rfl; simp at h)
      have one {u : V} (adj : T.Adj u y) (hu : T.dist a u = n + 1) : u = z := by
        by_contra ne
        have := far u adj.symm ne
        omega
      rw [one h.1 hx, one h'.1 hx']

/-- Such a tree is infinite, since every distance occurs. -/
lemma infinite (hT : T.IsTree) (hd : 2 ≤ d) (reg : ∀ v, deg T v = d) : Infinite V := by
  by_contra h
  have : Finite V := not_infinite_iff_finite.1 h
  obtain ⟨a⟩ := hT.connected.nonempty
  obtain ⟨n, hn⟩ := (Set.finite_range (T.dist a)).bddAbove
  have : 0 < (sphere hT a (n + 1)).card := by
    rw [card_sphere hT reg]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  obtain ⟨x, hx⟩ := Finset.card_pos.1 this
  have h1 := (mem_sphere hT).1 hx
  have h2 : T.dist a x ≤ n := hn ⟨x, rfl⟩
  omega

lemma deg_eq (reg : ∀ v, (T.neighborSet v).ncard = d) (v : V) : deg T v = d := by
  rw [← reg v, ncard_eq_toFinset_card _ (LF.fin v)]; rfl

end Arche.Lessons.Next.N12Walks.TreeLayers
