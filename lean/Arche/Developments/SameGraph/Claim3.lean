import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset SimpleGraph

namespace Arche.Developments.SameGraph.Claim3

/-!
Certificate for the claim `m3` of `dev.comb.graphs.maps.same-graph`, stated in the problems "Two with
equally many friends" and "Thirteen points and the squares".

In Mathlib `0` is a square. So two *different* remainders are joined if their difference is a square.
-/

/-- Among at least two people, two different ones have the same number of friends. The numbers lie
between `0` and `n - 1`, and `0` and `n - 1` do not both occur. -/
theorem friends {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) : ∃ v w, v ≠ w ∧ G.degree v = G.degree w := by
  classical
  by_contra no
  push Not at no
  have inj : Function.Injective fun v => (⟨G.degree v, G.degree_lt_card_verts v⟩ :
      Fin (Fintype.card V)) := fun v w e => by
    by_contra ne
    exact no v w ne (congrArg Fin.val e)
  -- then all the numbers from `0` to `n - 1` occur
  have sur := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by simp⟩).surjective
  obtain ⟨a, ha⟩ := sur ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := sur ⟨Fintype.card V - 1, by omega⟩
  have ha : G.degree a = 0 := congrArg Fin.val ha
  have hb : G.degree b = Fintype.card V - 1 := congrArg Fin.val hb
  have ab : a ≠ b := by rintro rfl; omega
  -- the person with `n - 1` friends is a friend of the one without friends
  have all : G.neighborFinset b = univ.erase b := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simpa using ((G.mem_neighborFinset b x).mp hx).ne'
    · rw [card_erase_of_mem (mem_univ b), card_univ, card_neighborFinset_eq_degree, hb]
  have : a ∈ G.neighborFinset b := by rw [all]; simpa using ab
  have pos : 0 < G.degree a :=
    (G.degree_pos_iff_exists_adj a).mpr ⟨b, ((G.mem_neighborFinset b a).mp this).symm⟩
  omega

section Squares

variable (p : ℕ) [Fact p.Prime]

/-- `-1` is a square if `4` divides `p - 1`. -/
theorem neg_one (h : 4 ∣ p - 1) : IsSquare (-1 : ZMod p) := by
  have := (Fact.out : p.Prime).two_le
  rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
  omega

/-- So it does not matter in which direction one takes the difference. -/
theorem direction (h : 4 ∣ p - 1) (x y : ZMod p) : IsSquare (x - y) ↔ IsSquare (y - x) := by
  have key : ∀ z : ZMod p, IsSquare z → IsSquare (-z) := fun z hz => by
    simpa using (neg_one p h).mul hz
  constructor <;> intro s <;> simpa using key _ s

/-- The graph: two different remainders are neighbours if their difference is a square. -/
def squares (h : 4 ∣ p - 1) : SimpleGraph (ZMod p) where
  Adj x y := x ≠ y ∧ IsSquare (x - y)
  symm := ⟨fun x y s => ⟨s.1.symm, (direction p h x y).mp s.2⟩⟩
  loopless := ⟨fun _ s => s.1 rfl⟩

variable {p}

/-- If `a` is not a square, multiplication by `a` turns squares into the others and conversely. -/
theorem exchange {a b : ZMod p} (ha : ¬ IsSquare a) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ ¬ IsSquare b := by
  have a0 : a ≠ 0 := by rintro rfl; exact ha (IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero a0 hb), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha, ← quadraticChar_neg_one_iff_not_isSquare]
  constructor <;> intro e <;> linarith

/-- Multiplication by a number that is not a square is an isomorphism to the complement. -/
noncomputable def times (h : 4 ∣ p - 1) {a : ZMod p} (ha : ¬ IsSquare a) :
    squares p h ≃g (squares p h)ᶜ where
  toEquiv := Equiv.mulLeft₀ a (by rintro rfl; exact ha (IsSquare.zero))
  map_rel_iff' := by
    intro x y
    have a0 : a ≠ 0 := by rintro rfl; exact ha (IsSquare.zero)
    by_cases e : x = y
    · simp [e]
    · have := exchange ha (sub_ne_zero.mpr e)
      rw [mul_sub] at this
      simp [squares, compl_adj, e, a0, this]

/-- Adding a number is an isomorphism from the graph to itself. -/
def plus (h : 4 ∣ p - 1) (c : ZMod p) : squares p h ≃g squares p h where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by intro x y; simp [squares]

/-- Each vertex has `(p - 1) / 2` neighbours: all have equally many, and in the complement equally
many again. -/
theorem half (h : 4 ∣ p - 1) [DecidableRel (squares p h).Adj] (x : ZMod p) :
    (squares p h).degree x = (p - 1) / 2 := by
  classical
  have p2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rintro rfl
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare p2
  have e1 := (times h ha).degree_eq x
  have e2 := (plus h (times h ha x - x)).degree_eq x
  have e3 : plus h (times h ha x - x) x = times h ha x :=
    add_sub_cancel x (times h ha x)
  rw [e3] at e2
  have lt := (squares p h).degree_lt_card_verts x
  rw [degree_compl, e2, ZMod.card] at e1
  rw [ZMod.card] at lt
  omega

end Squares

/-- The claim `m3`. -/
theorem certificate :
    -- in every graph with at least two vertices two different vertices have the same degree
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 2 ≤ Fintype.card V →
      ∃ v w, v ≠ w ∧ G.degree v = G.degree w) ∧
    -- the squares modulo a prime number `p` for which `4` divides `p - 1`
    (∀ (p : ℕ) [Fact p.Prime], 4 ∣ p - 1 →
      -- "the difference is a square" does not depend on the direction, so this is a graph
      (∀ x y : ZMod p, IsSquare (x - y) ↔ IsSquare (y - x)) ∧
      ∃ G : SimpleGraph (ZMod p), (∀ x y, G.Adj x y ↔ x ≠ y ∧ IsSquare (x - y)) ∧
        -- each vertex has `(p - 1) / 2` neighbours
        (∀ x, (G.neighborSet x).ncard = (p - 1) / 2) ∧
        -- multiplication by any number that is not a square is an isomorphism to the complement
        (∀ a : ZMod p, ¬ IsSquare a → ∃ e : G ≃g Gᶜ, ∀ x, e x = a * x) ∧
        -- and there is such a number
        ∃ a : ZMod p, ¬ IsSquare a) ∧
    -- the case `p = 13`
    ((13).Prime ∧ 4 ∣ 13 - 1 ∧
      (∀ x : ZMod 13, x ≠ 0 ∧ IsSquare x ↔ x ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))) ∧
      ¬ IsSquare (2 : ZMod 13)) ∧
    -- the case `p = 5` is the pentagon
    (∀ x y : ZMod 5, x ≠ y ∧ IsSquare (x - y) ↔ x - y = 1 ∨ x - y = -1) ∧
    -- but for `p = 17` the number `2` is a square, and multiplication by `2` keeps the neighbours
    (4 ∣ 17 - 1 ∧ IsSquare (2 : ZMod 17)) := by
  refine ⟨fun V _ G _ h => friends G h, fun p _ h => ⟨direction p h, squares p h,
    fun _ _ => Iff.rfl, fun x => ?_, fun a ha => ⟨times h ha, fun _ => rfl⟩, ?_⟩,
    ⟨by norm_num, by norm_num, by decide, by decide⟩, by decide, by norm_num, by decide⟩
  · classical
    rw [← half h x, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    rfl
  · refine FiniteField.exists_nonsquare ?_
    rw [ZMod.ringChar_zmod_n]
    rintro rfl
    omega

end Arche.Developments.SameGraph.Claim3
