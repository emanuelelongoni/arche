import Arche.Lessons.Next.N13QuantumA.Methods

/-! ana.quantum.hidden-word-classical.proof: each answer is one bit. The table for the word `s` has the
places `x ∈ {0,1}^n` and the values `s · x` modulo 2. -/

open Finset
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.HiddenWord

variable {n q : ℕ}

/-- Words with `n` bits. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The table `x ↦ s · x` modulo 2. -/
def table (s : Word n) : Word n → Bool := fun x => decide ((∑ i, (s i).toNat * (x i).toNat) % 2 = 1)

/-- The elements at the leaves. -/
def leaves {P A : Type} [DecidableEq A] : Tree P A → Finset A
  | .leaf a => {a}
  | .node _ t₀ t₁ => leaves t₀ ∪ leaves t₁

theorem leaves_card {P A : Type} [DecidableEq A] (t : Tree P A) : (leaves t).card ≤ 2 ^ t.depth := by
  induction t with
  | leaf a => simp [leaves, Tree.depth]
  | node i t₀ t₁ h₀ h₁ =>
    calc _ ≤ (leaves t₀).card + (leaves t₁).card := Finset.card_union_le _ _
      _ ≤ 2 ^ max t₀.depth t₁.depth + 2 ^ max t₀.depth t₁.depth := by
          refine add_le_add (h₀.trans ?_) (h₁.trans ?_) <;>
            exact Nat.pow_le_pow_right (by norm_num) (by simp)
      _ = _ := by rw [Tree.depth, pow_succ]; ring

theorem eval_mem {P A : Type} [DecidableEq A] (t : Tree P A) (x : P → Bool) : t.eval x ∈ leaves t := by
  induction t with
  | leaf a => simp [leaves, Tree.eval]
  | node i t₀ t₁ h₀ h₁ =>
    simp only [leaves, Tree.eval, Finset.mem_union]
    split_ifs
    · exact Or.inr h₁
    · exact Or.inl h₀

/-- Step 1. A method without coins is right for at most `2^q` words. -/
theorem step1 (t : Tree (Word n) (Word n)) (ht : t.depth ≤ q) :
    (univ.filter fun s => t.eval (table s) = s).card ≤ 2 ^ q := by
  have h : (univ.filter fun s => t.eval (table s) = s) ⊆ leaves t := fun s hs => by
    rw [← (Finset.mem_filter.1 hs).2]; exact eval_mem t _
  exact (Finset.card_le_card h).trans ((leaves_card t).trans (Nat.pow_le_pow_right (by norm_num) ht))

/-- Step 2. The bound with coins. -/
theorem step2 (M : Coins (Word n) (Word n) q) :
    ∑ s, 1 / 2 ^ n * M.prob (table s) s ≤ (2 : ℝ) ^ ((q : ℤ) - n) := by
  rw [← Finset.mul_sum, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [Coins.prob]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine M.mean_le fun ω => ?_
  rw [Finset.sum_boole]
  exact_mod_cast step1 (M.tree ω) (M.depth ω)

/-- The word with a single 1 at the place `i`. -/
def unit (i : Fin n) : Word n := fun j => decide (j = i)

/-- The value at this word is `s_i`. -/
theorem table_unit (s : Word n) (i : Fin n) : table s (unit i) = s i := by
  have : ∑ j, (s j).toNat * (unit i j).toNat = (s i).toNat := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [unit]
  rw [table, this]
  cases s i <;> rfl

/-- Ask for the bits at the places of the list, and name the word with these bits; at the other places it
has the bits of `a`. -/
def read : List (Fin n) → Word n → Tree (Word n) (Word n)
  | [], a => .leaf a
  | i :: l, a => .node (unit i) (read l (Function.update a i false)) (read l (Function.update a i true))

theorem read_depth (l : List (Fin n)) (a : Word n) : (read l a).depth = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [read, Tree.depth, ih]

theorem read_eval (l : List (Fin n)) (a s : Word n) :
    (read l a).eval (table s) = fun j => if j ∈ l then s j else a j := by
  induction l generalizing a with
  | nil => simp [read, Tree.eval]
  | cons i l ih =>
    have e : (read (i :: l) a).eval (table s) =
        (read l (Function.update a i (s i))).eval (table s) := by
      rw [read, Tree.eval, table_unit]; cases s i <;> simp
    rw [e, ih]
    funext j
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hi : j = i
      · subst hi; simp [hj]
      · simp [hj, hi]

/-- Step 3. For `q ≤ n` the first `q` bits can be asked for. -/
theorem step3 (hq : q ≤ n) : ∃ t : Tree (Word n) (Word n), t.depth ≤ q ∧
    (univ.filter fun s => t.eval (table s) = s).card = 2 ^ q := by
  let l := (List.finRange n).take q
  have hl (x : Fin n) : x ∈ l ↔ (x : ℕ) < q := by
    simp only [l, List.mem_take_iff_getElem, List.getElem_finRange, List.length_finRange]
    exact ⟨fun ⟨i, hi, e⟩ => by rw [← e]; simp; omega, fun h => ⟨x, by omega, by ext; simp⟩⟩
  refine ⟨read l fun _ => false, ?_, ?_⟩
  · rw [read_depth]; simp [l]
  · have e : (univ.filter fun s => (read l fun _ => false).eval (table s) = s) =
        Fintype.piFinset fun j : Fin n => if (j : ℕ) < q then univ else {false} := by
      ext s
      simp only [Finset.mem_filter, mem_univ, true_and, read_eval, Fintype.mem_piFinset, funext_iff,
        hl]
      refine forall_congr' fun j => ?_
      by_cases h : (j : ℕ) < q
      · simp only [h, ite_true, mem_univ]
      · simp only [h, ite_false, Finset.mem_singleton]
        exact eq_comm
    rw [e, Fintype.card_piFinset]
    have : ∀ j : Fin n, (if (j : ℕ) < q then univ else {false} : Finset Bool).card =
        if (j : ℕ) < q then 2 else 1 := fun j => by split_ifs <;> simp
    rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_ite, Finset.prod_const,
      Fin.card_filter_val_lt, min_eq_right hq]
    simp

/-- ana.quantum.hidden-word-classical.proof. In the last part the method is a tree, that is, it has no
coins. -/
theorem hidden_word (_hn : 1 ≤ n) :
    (∀ M : Coins (Word n) (Word n) q,
      ∑ s, 1 / 2 ^ n * M.prob (table s) s ≤ (2 : ℝ) ^ ((q : ℤ) - n)) ∧
    (q ≤ n → ∃ t : Tree (Word n) (Word n), t.depth ≤ q ∧
      ∑ s, 1 / 2 ^ n * (if t.eval (table s) = s then 1 else 0) = (2 : ℝ) ^ ((q : ℤ) - n)) := by
  refine ⟨step2, fun hq => ?_⟩
  obtain ⟨t, h, hc⟩ := step3 hq
  refine ⟨t, h, ?_⟩
  rw [← Finset.mul_sum, Finset.sum_boole, hc, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  push_cast
  ring

end Arche.Lessons.Next.N13QuantumA.HiddenWord
