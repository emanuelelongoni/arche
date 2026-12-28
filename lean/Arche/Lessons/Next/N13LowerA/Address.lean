import Mathlib.Analysis.SpecialFunctions.Log.Base
import Arche.Lessons.LowerBounds.Decision

/-! The address function: the first `k` bits say which of the other `2 ^ k` bits is the value. -/

namespace Arche.Lessons.Next.N13LowerA.Address

open Finset Arche.Lessons.LowerBounds Arche.Lessons.LowerBounds.Query

variable {n k : ℕ}

/-- The numbers that occur at the nodes of a tree. -/
def numbers : Tree n → Finset (Fin n)
  | .leaf _ => ∅
  | .node i t₀ t₁ => insert i (numbers t₀ ∪ numbers t₁)

/-- The number of the inner nodes. -/
def inner : Tree n → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => inner t₀ + inner t₁ + 1

theorem card_numbers (t : Tree n) : (numbers t).card ≤ inner t := by
  induction t with
  | leaf b => simp [numbers]
  | node i t₀ t₁ h₀ h₁ =>
    have h1 := Finset.card_insert_le i (numbers t₀ ∪ numbers t₁)
    have h2 := Finset.card_union_le (numbers t₀) (numbers t₁)
    simp only [numbers, inner]; omega

/-- A tree of the depth `d` has at most `2 ^ d - 1` inner nodes. -/
theorem inner_le (t : Tree n) : inner t + 1 ≤ 2 ^ t.depth := by
  induction t with
  | leaf b => simp [inner, Tree.depth]
  | node i t₀ t₁ h₀ h₁ =>
    have h1 := Nat.pow_le_pow_right two_pos (le_max_left t₀.depth t₁.depth)
    have h2 := Nat.pow_le_pow_right two_pos (le_max_right t₀.depth t₁.depth)
    simp only [inner, Tree.depth, pow_succ]; omega

/-- The bit `i` matters: at some input a change of `x_i` changes the value. -/
def Matters (f : Cube n → Bool) (i : Fin n) : Prop := ∃ x, f (change x i) ≠ f x

/-- The number of a bit that matters occurs at some node. -/
theorem mem_numbers {f : Cube n → Bool} {t : Tree n} (ht : t.Computes f) {i : Fin n}
    (hi : Matters f i) : i ∈ numbers t := by
  obtain ⟨x, hx⟩ := hi
  by_contra h
  refine hx ?_
  rw [← ht, ← ht]
  clear ht hx
  induction t with
  | leaf b => rfl
  | node j t₀ t₁ h₀ h₁ =>
    simp only [numbers, Finset.mem_insert, Finset.mem_union, not_or] at h
    have hj : change x i j = x j := Function.update_of_ne (Ne.symm h.1) _ _
    simp only [Tree.eval, hj, h₀ h.2.1, h₁ h.2.2]

/-- If all `n` bits matter, then `n ≤ 2 ^ D(f) - 1`. -/
theorem all_matter (f : Cube n → Bool) (h : ∀ i, Matters f i) : n + 1 ≤ 2 ^ D f := by
  obtain ⟨t, ht, hd⟩ := D_spec f
  have h1 : numbers t = univ := Finset.eq_univ_of_forall fun i => mem_numbers ht (h i)
  have h2 := card_numbers t
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  rw [← hd]
  exact (Nat.add_le_add_right h2 1).trans (inner_le t)

/-- The number `a` whose binary digits are the first `k` bits, the highest digit first. -/
def number (x : Cube (k + 2 ^ k)) : Fin (2 ^ k) :=
  ⟨Nat.ofBits fun j : Fin k => x (Fin.castAdd _ j.rev), Nat.ofBits_lt_two_pow _⟩

/-- The value is `y_a`. -/
def address (k : ℕ) (x : Cube (k + 2 ^ k)) : Bool := x (Fin.natAdd k (number x))

/-- The input with the digits of `a` and the bits `y`. -/
def input (a : Fin (2 ^ k)) (y : Fin (2 ^ k) → Bool) : Cube (k + 2 ^ k) :=
  Fin.append (fun j => (a : ℕ).testBit j.rev) y

theorem number_input (a : Fin (2 ^ k)) (y : Fin (2 ^ k) → Bool) : number (input a y) = a := by
  refine Fin.ext ?_
  simp only [number, input, Fin.append_left, Fin.rev_rev]
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt a.2]

/-- The number depends only on the first `k` bits, and other digits give another number. -/
theorem number_eq_iff (x y : Cube (k + 2 ^ k)) :
    number x = number y ↔ ∀ j : Fin k, x (Fin.castAdd _ j) = y (Fin.castAdd _ j) := by
  constructor
  · intro h j
    have h1 := congrArg (fun a : Fin (2 ^ k) => (a : ℕ).testBit j.rev) h
    simp only [number, Nat.testBit_ofBits_lt _ _ j.rev.2, Fin.eta, Fin.rev_rev] at h1
    exact h1
  · intro h
    simp only [number, h]

/-- Read the first `k` bits and then the bit `y_a`. -/
theorem few_questions (k : ℕ) : D (address k) ≤ k + 1 := by
  let t : Query.Tree (k + 2 ^ k) := ask ((List.finRange k).map (Fin.castAdd (2 ^ k)))
    (fun a => .node (Fin.natAdd k (number a)) (.leaf false) (.leaf true)) fun _ => false
  have ht : t.Computes (address k) := fun x => by
    simp only [t, ask_eval, Tree.eval]
    have h : number (fun j => if j ∈ (List.finRange k).map (Fin.castAdd (2 ^ k)) then x j
        else false) = number x := (number_eq_iff _ _).2 fun j => by simp
    rw [h, address]
    cases x (Fin.natAdd k (number x)) <;> rfl
  refine (D_le ht).trans ?_
  simpa using ask_depth ((List.finRange k).map (Fin.castAdd (2 ^ k)))
    (fun a => .node (Fin.natAdd k (number a)) (.leaf false) (.leaf true)) (fun _ => false) 1
    fun _ => by simp [Tree.depth]

/-- Every bit matters. -/
theorem every_bit (k : ℕ) (i : Fin (k + 2 ^ k)) : Matters (address k) i := by
  refine Fin.addCases (fun j => ?_) (fun a => ?_) i
  · -- a digit leads from a place with `y_a = 0` to one with `y_a' = 1`
    let a : Fin (2 ^ k) := ⟨0, by positivity⟩
    let x := input a fun b => decide (b ≠ a)
    have hx : number x = a := number_input _ _
    have hne : number (change x (Fin.castAdd _ j)) ≠ a := by
      rw [← hx]
      intro h
      have := (number_eq_iff _ _).1 h j
      simp [change] at this
    have hy : ∀ b, x (Fin.natAdd k b) = decide (b ≠ a) := fun b => Fin.append_right _ _ b
    refine ⟨x, ?_⟩
    have hc : ∀ b, change x (Fin.castAdd _ j) (Fin.natAdd k b) = x (Fin.natAdd k b) := fun b =>
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _ _
    rw [address, address, hc, hy, hy, hx]
    simp [hne]
  · -- `y_a` matters if the first `k` bits give `a`
    refine ⟨input a fun _ => false, ?_⟩
    have h : number (change (input a fun _ => false) (Fin.natAdd k a)) = a := by
      conv_rhs => rw [← number_input a fun _ => false]
      refine (number_eq_iff _ _).2 fun j => Function.update_of_ne (fun h => ?_) _ _
      have := congrArg Fin.val h; simp at this; omega
    rw [address, address, h, number_input]
    simp [change]

/-- Fewer questions are not enough. -/
theorem lower (k : ℕ) : k + 1 ≤ D (address k) := by
  by_contra h
  have h1 := all_matter (address k) (every_bit k)
  have h2 : 2 ^ D (address k) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
  omega

/-- `logic.lower-bounds.eg-address`. The address function on `k + 2 ^ k` bits has `D(f) = k + 1`,
for every `k ≥ 1`, and all of its bits matter; for `k = 6` there are `70` bits and `7` questions.
If a function depends on all of its `n` variables, then `D(f) ≥ log₂ (n + 1)`. -/
theorem address_example :
    (∀ k : ℕ, 1 ≤ k → (∀ i, Matters (address k) i) ∧ D (address k) = k + 1) ∧
    (6 + 2 ^ 6 = 70 ∧ D (address 6) = 7) ∧
    ∀ (n : ℕ) (f : Cube n → Bool), (∀ i, Matters f i) → Real.logb 2 (n + 1) ≤ D f := by
  have h : ∀ k : ℕ, 1 ≤ k → D (address k) = k + 1 := fun k _ =>
    le_antisymm (few_questions k) (lower k)
  refine ⟨fun k hk => ⟨every_bit k, h k hk⟩, ⟨by norm_num, h 6 (by norm_num)⟩, fun n f hf => ?_⟩
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast all_matter f hf

end Arche.Lessons.Next.N13LowerA.Address
