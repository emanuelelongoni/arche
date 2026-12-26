import Arche.Lessons.Graphs.Prufer
import Arche.Lessons.Graphs.Tree
import Arche.Lessons.First.W9Counting.Multinomial

/-!
# Trees with given degrees, and trees through a given edge

The number of trees with prescribed degrees is read off from Prüfer's words. The number of trees
that contain a given edge is found by renaming the vertices and counting twice.
-/

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Arche.Lessons.Next.N7Degrees.Trees

open Arche.Lessons.Graphs Arche.Lessons.First.W9Counting

/-- The trees whose vertices are the elements of `V`. -/
abbrev TreesOn (V : Type) := Prufer.Trees V

/-! ### Given degrees -/

section Given
variable {V : Type} [Fintype V]

/-- Step 1. No vertex of a tree with at least two vertices has degree `0`. -/
lemma degree_pos (hV : 2 ≤ Fintype.card V) (T : TreesOn V) (v : V) : 1 ≤ T.val.degree v := by
  have := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := T.property.connected.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons a _ => exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset _ _ _).mpr a⟩

/-- A tree has `n - 1` edges, by `comb.graphs.tree`. -/
lemma card_edges [Nonempty V] (T : TreesOn V) :
    T.val.edgeFinset.card = Fintype.card V - 1 := by
  have h := ((Tree.equivalent T.val).1.mp T.property).2
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card] at h

/-- Step 1. Each of the `n - 1` edges has two ends. -/
lemma sum_degrees [Nonempty V] (T : TreesOn V) :
    ∑ v, T.val.degree v = 2 * (Fintype.card V - 1) := by
  rw [T.val.sum_degrees_eq_twice_card_edges, card_edges]

end Given

/-- `comb.degrees.trees.proof`. Let `n ≥ 2` and let `d₁, …, dₙ` be integers. If all `dᵢ ≥ 1` and
their sum is `2n - 2`, then `(n-2)! / ∏ (dᵢ - 1)!` trees on `n` given vertices have the degrees
`dᵢ`. Otherwise there is none. -/
theorem trees {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℤ) :
    (((∀ i, 1 ≤ d i) ∧ ∑ i, d i = 2 * n - 2) →
      (Nat.card {T : TreesOn (Fin n) // ∀ i, (T.val.degree i : ℤ) = d i} : ℚ) =
        (n - 2).factorial / ∏ i, ((d i - 1).toNat.factorial : ℚ)) ∧
    (¬ ((∀ i, 1 ≤ d i) ∧ ∑ i, d i = 2 * n - 2) →
      Nat.card {T : TreesOn (Fin n) // ∀ i, (T.val.degree i : ℤ) = d i} = 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · -- Step 2. Count the words in which `i` occurs `dᵢ - 1` times.
    rintro ⟨pos, sum⟩
    obtain ⟨e, he⟩ := Prufer.code (V := Fin n) (n := n - 2) (by rw [Fintype.card_fin]; omega)
    have occurs (T : TreesOn (Fin n)) (i : Fin n) :
        T.val.degree i = 1 + Nat.card {p // e T p = i} := by
      rw [he T i, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    have words : Nat.card {T : TreesOn (Fin n) // ∀ i, (T.val.degree i : ℤ) = d i} =
        Multinomial.multinom (n - 2) (fun i => (d i - 1).toNat) := by
      refine Nat.card_congr (e.subtypeEquiv fun T => forall_congr' fun i => ?_)
      have := pos i
      rw [occurs T i]
      change _ ↔ Nat.card {p // e T p = i} = (d i - 1).toNat
      omega
    have total : n - 2 = ∑ i, (d i - 1).toNat := by
      have h : ((∑ i, (d i - 1).toNat : ℕ) : ℤ) = ∑ i, (d i - 1) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (by linarith [pos i])
      rw [Finset.sum_sub_distrib, sum] at h
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      omega
    rw [words]
    exact Multinomial.formula_by_names total
  · -- Step 1. The conditions are necessary.
    intro no
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨T, hT⟩ => no ⟨fun i => ?_, ?_⟩⟩
    · rw [← hT i]
      exact_mod_cast degree_pos (by rwa [Fintype.card_fin]) T i
    · simp_rw [← hT]
      rw [← Nat.cast_sum, sum_degrees, Fintype.card_fin]
      omega

/-! ### One line is closed -/

section Line
variable {n : ℕ}

/-- The number of trees on `n` towns that contain the road between `x` and `y`. -/
def through (x y : Fin n) : ℕ := Nat.card {T : TreesOn (Fin n) // T.val.Adj x y}

/-- Renaming the towns sends trees to trees. -/
def rename (s : Equiv.Perm (Fin n)) : TreesOn (Fin n) ≃ TreesOn (Fin n) :=
  s.simpleGraph.subtypeEquiv fun G =>
    (Iso.isTree_iff (Iso.comap s.symm G)).symm

/-- Step 1. The number of trees is the same for every pair. -/
lemma alike {x y a b : Fin n} (h : x ≠ y) (h' : a ≠ b) : through x y = through a b := by
  obtain ⟨s, hx, hy⟩ : ∃ s : Equiv.Perm (Fin n), s x = a ∧ s y = b := by
    let t := Equiv.swap x a
    have ht : t x = a := Equiv.swap_apply_left x a
    refine ⟨t.trans (Equiv.swap (t y) b), ?_, Equiv.swap_apply_left _ _⟩
    rw [Equiv.trans_apply, ht]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h (t.injective (ht.trans e))) h'
  refine Nat.card_congr ((rename s).subtypeEquiv fun T => ?_)
  change T.val.Adj x y ↔ T.val.Adj (s.symm a) (s.symm b)
  rw [← hx, ← hy, s.symm_apply_apply, s.symm_apply_apply]

/-- Step 1. Each pair is an edge of `2 n^(n-3)` trees: count the pairs (tree, edge) twice. -/
lemma through_eq (hn : 3 ≤ n) {x y : Fin n} (h : x ≠ y) : through x y = 2 * n ^ (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have all : Fintype.card (TreesOn (Fin (m + 3))) = (m + 3) ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact Prufer.cayley (n := m + 1) (Fintype.card_fin _)
  -- The pairs of towns are the edges of the complete graph.
  let E := (⊤ : SimpleGraph (Fin (m + 3))).edgeFinset
  have byTree : ∑ T : TreesOn (Fin (m + 3)), T.val.edgeFinset.card =
      (m + 3) ^ (m + 1) * (m + 2) := by
    simp_rw [card_edges]
    simp [all]
  have byPair : ∑ T : TreesOn (Fin (m + 3)), T.val.edgeFinset.card = E.card * through x y := by
    have inside (T : TreesOn (Fin (m + 3))) :
        T.val.edgeFinset.card = ∑ e ∈ E, if e ∈ T.val.edgeFinset then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (edgeFinset_mono le_top)]
    simp_rw [inside]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e with | _ a b =>
    have hab : a ≠ b := by simpa [E] using he
    rw [alike h hab, through, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp
  have pairs : E.card * 2 = (m + 3) * (m + 2) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 3)).two_dvd
  rw [byPair] at byTree
  have key : ((m + 3) * (m + 2)) * through x y = ((m + 3) * (m + 2)) * (2 * (m + 3) ^ m) := by
    rw [← pairs, mul_right_comm, byTree, pairs]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key

/-- `x.comb.degrees.missing-line.solution`. For `n ≥ 3` towns, `2 n^(n-3)` trees contain the road
between the first and the second town, and `(n-2) n^(n-3)` do not. Every other pair of towns is an
edge of `2 n^(n-3)` trees as well. -/
theorem missingLine (hn : 3 ≤ n) :
    (∀ x y : Fin n, x ≠ y →
      Nat.card {T : TreesOn (Fin n) // T.val.Adj x y} = 2 * n ^ (n - 3)) ∧
    Nat.card {T : TreesOn (Fin n) // T.val.Adj ⟨0, by omega⟩ ⟨1, by omega⟩} = 2 * n ^ (n - 3) ∧
    Nat.card {T : TreesOn (Fin n) // ¬ T.val.Adj ⟨0, by omega⟩ ⟨1, by omega⟩} =
      (n - 2) * n ^ (n - 3) := by
  have one : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨fun x y h => through_eq hn h, through_eq hn one, ?_⟩
  -- Step 2. The others.
  have h := through_eq hn one
  have all : Nat.card (TreesOn (Fin n)) = n ^ (n - 2) := by
    have := Prufer.cayley (V := Fin n) (n := n - 2) (by rw [Fintype.card_fin]; omega)
    rwa [show n - 2 + 2 = n by omega] at this
  rw [through, Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card] at all ⊢
  rw [Fintype.card_subtype_compl, all, h, Nat.sub_mul]
  congr 1
  rw [← pow_succ']
  congr 1
  omega

end Line
end Arche.Lessons.Next.N7Degrees.Trees
