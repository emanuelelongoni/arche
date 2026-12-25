import Mathlib.Algebra.Free
import Mathlib.Tactic
import Arche.Lessons.LatticePaths.Objects

/-!
# Orders of multiplication and bracketings

A bracketing of `n+1` factors is a term with the factors `0, …, n` in this order. An order of the
`n` multiplications is a permutation of the `n` signs, and carrying it out gives a bracketing.
-/

namespace Arche.Lessons.First.W9Series.Orders

open Finset
open LatticePaths.Objects (C C_formula Trees trees number)

/-! ### Bracketings -/

/-- The factors of a term from left to right. -/
def word : FreeMagma ℕ → List ℕ
  | .of a => [a]
  | .mul s t => word s ++ word t

/-- The bracketings of a product of `n+1` factors, numbered from `0` to `n`: every multiplication
has exactly two factors, and the order of the factors is not changed. -/
abbrev Bracketing (n : ℕ) := {t : FreeMagma ℕ // word t = List.range (n+1)}

/-- The tree of a term: the root is the multiplication that is done last. -/
def tree : FreeMagma ℕ → BinaryTree Unit
  | .of _ => .nil
  | .mul s t => .node () (tree s) (tree t)

lemma length_word (t : FreeMagma ℕ) : (word t).length = (tree t).numNodes + 1 := by
  induction t with
  | ih1 a => rfl
  | ih2 s t hs ht =>
    change (word s ++ word t).length = (tree s).numNodes + (tree t).numNodes + 1 + 1
    rw [List.length_append, hs, ht]; omega

/-- The tree and the factors determine the term, one multiplication after the other. -/
lemma tree_injective (s : FreeMagma ℕ) :
    ∀ t, tree s = tree t → word s = word t → s = t := by
  induction s with
  | ih1 a =>
    rintro (b | ⟨t, t'⟩) h w
    · exact congrArg _ (List.singleton_injective w)
    · cases h
  | ih2 s s' hs hs' =>
    rintro (b | ⟨t, t'⟩) h w
    · cases h
    · injection h with _ h h'
      obtain ⟨w, w'⟩ := List.append_inj w (by rw [length_word, length_word, h])
      exact congrArg₂ FreeMagma.mul (hs t h w) (hs' t' h' w')

/-- Every tree with `n` nodes belongs to a bracketing of any `n+1` factors. -/
lemma tree_surjective (b : BinaryTree Unit) :
    ∀ w : List ℕ, w.length = b.numNodes + 1 → ∃ t, word t = w ∧ tree t = b := by
  induction b with
  | nil =>
    intro w h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨.of a, rfl, rfl⟩
  | node _ l r hl hr =>
    intro w h
    rw [BinaryTree.numNodes] at h
    obtain ⟨s, hs, hs'⟩ := hl (w.take (l.numNodes+1)) (by rw [List.length_take]; omega)
    obtain ⟨t, ht, ht'⟩ := hr (w.drop (l.numNodes+1)) (by rw [List.length_drop]; omega)
    refine ⟨.mul s t, ?_, ?_⟩
    · rw [word, hs, ht, List.take_append_drop]
    · rw [tree, hs', ht']

/-- A bracketing of `n+1` factors is a binary tree with `n` nodes. -/
noncomputable def toTree (n : ℕ) : Bracketing n ≃ Trees n :=
  .ofBijective (fun t => ⟨tree t.1, by
    have := length_word t.1
    rw [t.2, List.length_range] at this; omega⟩) <| by
    constructor
    · intro s t h
      exact Subtype.ext (tree_injective _ _ (congrArg Subtype.val h) (s.2.trans t.2.symm))
    · rintro ⟨b, hb⟩
      obtain ⟨t, ht, ht'⟩ := tree_surjective b (List.range (n+1)) (by rw [List.length_range, hb])
      exact ⟨⟨t, ht⟩, Subtype.ext ht'⟩

/-- What is true: the bracketings are counted by the Catalan numbers. -/
theorem bracketings (n : ℕ) :
    (Nat.card (Bracketing n) : ℚ) = 1/((n:ℚ)+1) * ((2*n).choose n : ℕ) := by
  rw [Nat.card_congr (toTree n), trees, C_formula, number]

/-! ### Carrying out the multiplications in a given order -/

/-- What is left of the product: a first factor, and signs with the factor behind each of them. -/
abbrev Product := FreeMagma ℕ × List (ℕ × FreeMagma ℕ)

/-- Do the multiplication at the sign `s`: join the two factors next to it. -/
def multiply (s : ℕ) : FreeMagma ℕ → List (ℕ × FreeMagma ℕ) → Product
  | t, [] => (t, [])
  | t, (r, u) :: l => if r = s then (.mul t u, l) else
      let p := multiply s u l
      (t, (r, p.1) :: p.2)

/-- The product `x₀ x₁ ⋯ xₙ`. The sign `i` stands between `xᵢ` and `xᵢ₊₁`. -/
def start (n : ℕ) : Product := (.of 0, (List.range n).map fun i => (i, .of (i+1)))

/-- Do the multiplications in the order of the list. -/
def carry (l : List ℕ) (p : Product) : Product := l.foldl (fun p s => multiply s p.1 p.2) p

/-- The order `σ` does the multiplication at the sign `σ 0` first, then that at `σ 1`, and so on. -/
def result {n : ℕ} (σ : Equiv.Perm (Fin n)) : FreeMagma ℕ :=
  (carry (List.ofFn fun i => (σ i : ℕ)) (start n)).1

/-- The factors of the whole product. -/
def factors (t : FreeMagma ℕ) (l : List (ℕ × FreeMagma ℕ)) : List ℕ :=
  word t ++ l.flatMap fun x => word x.2

/-- A multiplication does not change the order of the factors, and it uses up its sign. -/
lemma multiply_spec (s : ℕ) (l : List (ℕ × FreeMagma ℕ)) : ∀ t,
    factors (multiply s t l).1 (multiply s t l).2 = factors t l ∧
    (multiply s t l).2.map Prod.fst = (l.map Prod.fst).erase s := by
  induction l with
  | nil => intro t; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨r, u⟩ := x
    intro t
    rw [multiply]
    split_ifs with h
    · subst h
      simp [factors, word]
    · obtain ⟨h₁, h₂⟩ := ih u
      constructor
      · simpa [factors] using h₁
      · simp [h₂, h]

lemma carry_spec (l : List ℕ) : ∀ p : Product,
    factors (carry l p).1 (carry l p).2 = factors p.1 p.2 ∧
    (carry l p).2.map Prod.fst = (p.2.map Prod.fst).diff l := by
  induction l with
  | nil => intro p; exact ⟨rfl, rfl⟩
  | cons s l ih =>
    intro p
    obtain ⟨h₁, h₂⟩ := ih (multiply s p.1 p.2)
    obtain ⟨h₃, h₄⟩ := multiply_spec s p.2 p.1
    exact ⟨h₁.trans h₃, h₂.trans (by rw [h₄, List.diff_cons])⟩

/-- After all `n` multiplications one term is left, a bracketing of the product. -/
lemma result_word {n : ℕ} (σ : Equiv.Perm (Fin n)) : word (result σ) = List.range (n+1) := by
  obtain ⟨h₁, h₂⟩ := carry_spec (List.ofFn fun i => (σ i : ℕ)) (start n)
  have signs : (start n).2.map Prod.fst = List.range n := by simp [start, Function.comp_def]
  have none : (carry (List.ofFn fun i => (σ i : ℕ)) (start n)).2 = [] := by
    rw [← List.map_eq_nil_iff (f := Prod.fst), h₂, signs, List.eq_nil_iff_forall_not_mem]
    intro a ha
    rw [List.nodup_range.mem_sdiff_iff] at ha
    refine ha.2 (List.mem_ofFn.mpr ⟨σ.symm ⟨a, List.mem_range.mp ha.1⟩, by simp⟩)
  rw [none] at h₁
  rw [result, ← List.append_nil (word _)]
  refine h₁.trans ?_
  simp [factors, start, word, List.range_succ_eq_map, List.flatMap_map]
  exact List.map_eq_flatMap.symm

/-- The map from the orders to the bracketings. -/
def bracket {n : ℕ} (σ : Equiv.Perm (Fin n)) : Bracketing n := ⟨result σ, result_word σ⟩

/-! ### Four factors -/

local notation "a" => FreeMagma.of (0:ℕ)
local notation "b" => FreeMagma.of (1:ℕ)
local notation "c" => FreeMagma.of (2:ℕ)
local notation "d" => FreeMagma.of (3:ℕ)

/-- `((ab)c)d`, `(a(bc))d`, `(ab)(cd)`, `a((bc)d)`, `a(b(cd))`. -/
def five : List (Bracketing 3) :=
  [⟨((a * b) * c) * d, rfl⟩, ⟨(a * (b * c)) * d, rfl⟩, ⟨(a * b) * (c * d), rfl⟩,
    ⟨a * ((b * c) * d), rfl⟩, ⟨a * (b * (c * d)), rfl⟩]

lemma count (n k : ℕ) (h : 1/((n:ℚ)+1) * ((2*n).choose n : ℕ) = k) :
    Nat.card (Bracketing n) = k := by
  exact_mod_cast (bracketings n).trans h

lemma three : Nat.card (Bracketing 3) = 5 := count 3 5 (by norm_num [Nat.choose])

lemma five_nodup : five.Nodup := by decide

/-- The five are all bracketings of four factors. -/
lemma five_all (t : Bracketing 3) : t ∈ five := by
  have : Finite (Bracketing 3) := Nat.finite_of_card_ne_zero (by rw [three]; decide)
  have := Fintype.ofFinite (Bracketing 3)
  have e : five.toFinset = univ := by
    rw [← card_eq_iff_eq_univ, List.toFinset_card_of_nodup five_nodup, ← Nat.card_eq_fintype_card,
      three]
    rfl
  exact List.mem_toFinset.mp (e ▸ mem_univ t)

/-- The numbers of orders for the five bracketings, in the order of the list. -/
theorem fibres : five.map (fun t => #{σ : Equiv.Perm (Fin 3) | bracket σ = t}) = [1, 1, 2, 1, 1] := by
  decide

/-- The two orders for `(ab)(cd)`: the middle multiplication is the last one. -/
theorem two_orders (σ : Equiv.Perm (Fin 3)) :
    (bracket σ).1 = (a * b) * (c * d) ↔ (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) := by
  revert σ; decide

/-- `comb.genfun.false-orders.witness`. The orders are `n!` in number, the claim holds for `n = 1`
and `n = 2`, and for `n = 3` there are six orders and five bracketings. The fibres of the map from
orders to bracketings have the sizes `1, 1, 2, 1, 1`. The true number is `C_n`. -/
theorem witness :
    (∀ n, Nat.card (Equiv.Perm (Fin n)) = n.factorial) ∧
    Nat.card (Bracketing 1) = Nat.factorial 1 ∧ Nat.card (Bracketing 2) = Nat.factorial 2 ∧
    Nat.factorial 3 = 6 ∧ Nat.card (Bracketing 3) = 5 ∧
    (five.Nodup ∧ ∀ t, t ∈ five) ∧
    five.map (fun t => #{σ : Equiv.Perm (Fin 3) | bracket σ = t}) = [1, 1, 2, 1, 1] ∧
    (¬ ∀ n, 1 ≤ n → Nat.card (Bracketing n) = n.factorial) ∧
    (∀ n, Nonempty (Bracketing n ≃ Trees n)) ∧
    ∀ n : ℕ, (Nat.card (Bracketing n) : ℚ) = 1/((n:ℚ)+1) * ((2*n).choose n : ℕ) := by
  refine ⟨fun n => by simp [Fintype.card_perm], count 1 1 (by norm_num [Nat.choose]),
    count 2 2 (by norm_num [Nat.choose]), rfl, three, ⟨five_nodup, five_all⟩, fibres, fun h => ?_,
    fun n => ⟨toTree n⟩, bracketings⟩
  have := h 3 (by decide)
  rw [three] at this
  exact absurd this (by decide)

end Arche.Lessons.First.W9Series.Orders
