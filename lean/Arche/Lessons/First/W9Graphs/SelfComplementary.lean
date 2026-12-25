import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

/-!
# Graphs that are isomorphic to their complement

The two graphs have equally many edges, which gives the condition on the number of vertices.
Conversely the vertices of the path `a, b, c, d` are replaced by independent sets and cliques.
-/

namespace Arche.Lessons.First.W9Graphs.SelfComplementary

open Finset SimpleGraph

/-! ### Step 1: the number of edges -/

/-- A graph and its complement together have all pairs as edges. -/
theorem edges_add_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have h : Disjoint G.edgeFinset Gᶜ.edgeFinset := disjoint_edgeFinset.mpr disjoint_compl_right
  rw [← card_union_of_disjoint h, ← card_edgeFinset_top_eq_card_choose_two]
  congr 1
  ext e
  induction e with
  | _ x y =>
    simp only [mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    have := G.ne_of_adj (a := x) (b := y)
    tauto

/-- Step 1. If such a graph exists, then `n` or `n - 1` is divisible by `4`. -/
theorem divisible {n : ℕ} (G : SimpleGraph (Fin n)) (e : G ≃g Gᶜ) : 4 ∣ n ∨ 4 ∣ n - 1 := by
  classical
  have all := edges_add_edges G
  rw [← e.card_edgeFinset_eq, Fintype.card_fin, Nat.choose_two_right] at all
  have even : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have four : 4 ∣ n * (n - 1) := ⟨#G.edgeFinset, by omega⟩
  -- one of the two numbers is odd
  rcases Nat.even_or_odd n with h | h
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp
    have odd : Odd (n - 1) := Nat.Even.sub_odd pos h odd_one
    exact .inl ((Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr odd)).dvd_of_dvd_mul_right four)
  · exact .inr ((Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h)).dvd_of_dvd_mul_left four)

/-! ### Step 2: four groups of vertices -/

/-- The four names of the groups of vertices. -/
inductive Part | A | B | C | D
  deriving DecidableEq, Fintype

open SelfComplementary.Part

/-- Every vertex of the first group is joined with every vertex of the second:
this holds for `A, B`, for `B, C` and for `C, D`. -/
def joined : Part → Part → Prop
  | A, B | B, A | B, C | C, B | C, D | D, C => True
  | _, _ => False

/-- The groups `B` and `C` are cliques, `A` and `D` are independent sets. -/
def isClique : Part → Prop
  | B | C => True
  | A | D => False

/-- The path `a, b, c, d` with each vertex replaced by `k` vertices. -/
def blowUp (k : ℕ) : SimpleGraph (Part × Fin k) where
  Adj x y := joined x.1 y.1 ∨ x.1 = y.1 ∧ isClique x.1 ∧ x.2 ≠ y.2
  symm := ⟨by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    cases p <;> cases q <;> simp_all [joined, isClique, eq_comm]⟩
  loopless := ⟨by rintro ⟨p, i⟩ h; cases p <;> simp_all [joined]⟩

/-- `A` goes to `B`, `B` to `D`, `C` to `A` and `D` to `C`. -/
def turn : Part ≃ Part where
  toFun | A => B | B => D | C => A | D => C
  invFun | B => A | D => B | A => C | C => D
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

/-- Step 2. The map `f` is an isomorphism to the complement. -/
def f (k : ℕ) : blowUp k ≃g (blowUp k)ᶜ where
  toEquiv := turn.prodCongr (Equiv.refl _)
  map_rel_iff' := by
    rintro ⟨p, i⟩ ⟨q, j⟩
    cases p <;> cases q <;> simp [blowUp, turn, joined, isClique]

/-! ### Step 3: one more vertex -/

/-- The graph of Step 2 with a vertex `z = none` that is joined with all vertices of `B` and `C`. -/
def withPoint (k : ℕ) : SimpleGraph (Option (Part × Fin k)) where
  Adj
    | none, none => False
    | none, some x | some x, none => isClique x.1
    | some x, some y => (blowUp k).Adj x y
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    exacts [h, h, h, (blowUp k).adj_symm h]⟩
  loopless := ⟨by
    rintro (_ | x) h
    exacts [h, (blowUp k).irrefl h]⟩

/-- Step 3. The map `f` together with `z ↦ z` is an isomorphism to the complement. -/
def g (k : ℕ) : withPoint k ≃g (withPoint k)ᶜ where
  toEquiv := Equiv.optionCongr (f k).toEquiv
  map_rel_iff' := by
    have point (x : Part × Fin k) : ¬ isClique ((f k) x).1 ↔ isClique x.1 := by
      obtain ⟨p, i⟩ := x
      cases p <;> simp [f, turn, isClique]
    rintro (_ | x) (_ | y)
    · simp
    · simpa [withPoint, compl_adj] using point y
    · simpa [withPoint, compl_adj] using point x
    · simpa [withPoint, compl_adj] using (f k).map_adj_iff (v := x) (w := y)

/-- The names of the vertices do not matter. -/
theorem rename {V : Type*} [Fintype V] {G : SimpleGraph V} (e : G ≃g Gᶜ) {n : ℕ}
    (h : Fintype.card V = n) : ∃ H : SimpleGraph (Fin n), Nonempty (H ≃g Hᶜ) := by
  let s : V ≃ Fin n := Fintype.equivFinOfCardEq h
  refine ⟨G.comap s.symm, ⟨⟨(s.symm.trans e.toEquiv).trans s, ?_⟩⟩⟩
  intro x y
  have := e.map_adj_iff (v := s.symm x) (w := s.symm y)
  simpa [compl_adj] using this

/-- comb.walks.self-complementary.proof. For `n ≥ 1` there is a graph with `n` vertices that is
isomorphic to its complement if and only if `n` or `n - 1` is divisible by `4`. -/
theorem self_complementary (n : ℕ) (hn : 1 ≤ n) :
    (∃ G : SimpleGraph (Fin n), Nonempty (G ≃g Gᶜ)) ↔ 4 ∣ n ∨ 4 ∣ n - 1 := by
  have four : Fintype.card Part = 4 := rfl
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    exact divisible G e
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact rename (f k) (by simp [four, hk])
    · exact rename (g k) (by simp [four]; omega)

end Arche.Lessons.First.W9Graphs.SelfComplementary
