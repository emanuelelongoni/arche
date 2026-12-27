import Arche.Lessons.LowerBounds.Decision

/-! When every bit must be read: the signed number of the inputs with the value `1`. -/

namespace Arche.Lessons.Next.N13LowerA.Balance

open Finset Arche.Lessons.LowerBounds Arche.Lessons.LowerBounds.Query

variable {n : ℕ}

/-- The number of ones in `x`. -/
def ones (x : Cube n) : ℕ := (univ.filter fun i => x i = true).card

/-- The sum of `(-1) ^ |x|` over the inputs `x` with `f(x) = 1`. -/
def e (f : Cube n → Bool) : ℤ := ∑ x ∈ univ.filter (fun x => f x = true), (-1) ^ ones x

/-- The leaves of a decision tree. -/
def Leaf : Tree n → Type
  | .leaf _ => Unit
  | .node _ t₀ t₁ => Leaf t₀ ⊕ Leaf t₁

instance instFintypeLeaf : (t : Tree n) → Fintype (Leaf t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node _ t₀ t₁ =>
    letI := instFintypeLeaf t₀
    letI := instFintypeLeaf t₁
    inferInstanceAs (Fintype (Leaf t₀ ⊕ Leaf t₁))

/-- The bit at a leaf. -/
def label : (t : Tree n) → Leaf t → Bool
  | .leaf b => fun _ => b
  | .node _ t₀ t₁ => Sum.elim (label t₀) (label t₁)

/-- The leaf that `x` reaches. -/
def reach : (t : Tree n) → Cube n → Leaf t
  | .leaf _, _ => ()
  | .node i t₀ t₁, x => if x i then Sum.inr (reach t₁ x) else Sum.inl (reach t₀ x)

/-- The numbers that occur on the path to a leaf. -/
def onPath : (t : Tree n) → Leaf t → Finset (Fin n)
  | .leaf _ => fun _ => ∅
  | .node i t₀ t₁ => Sum.elim (fun l => insert i (onPath t₀ l)) (fun l => insert i (onPath t₁ l))

theorem label_reach (t : Tree n) (x : Cube n) : label t (reach t x) = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ h₀ h₁ => cases h : x i <;> simp [reach, label, Tree.eval, h, h₀, h₁]

theorem onPath_card (t : Tree n) (l : Leaf t) : (onPath t l).card ≤ t.depth := by
  induction t with
  | leaf b => simp [onPath]
  | node i t₀ t₁ h₀ h₁ =>
    rcases l with l | l
    · have h := h₀ l
      refine (Finset.card_insert_le _ _).trans ?_
      simp only [Tree.depth]; omega
    · have h := h₁ l
      refine (Finset.card_insert_le _ _).trans ?_
      simp only [Tree.depth]; omega

theorem change_other (x : Cube n) {i j : Fin n} (h : j ≠ i) : change x i j = x j :=
  Function.update_of_ne h _ _

theorem change_change (x : Cube n) (i : Fin n) : change (change x i) i = x := by
  simp [change]

/-- Step 1. If `i` does not occur on the path to the leaf `l` and `x` reaches `l`, then `x` with the
place `i` changed follows the same path. -/
theorem reach_change (t : Tree n) (l : Leaf t) (i : Fin n) (hi : i ∉ onPath t l) (x : Cube n)
    (hx : reach t x = l) : reach t (change x i) = l := by
  induction t with
  | leaf b => rfl
  | node j t₀ t₁ h₀ h₁ =>
    rcases l with l | l
    · simp only [onPath, Sum.elim_inl, Finset.mem_insert, not_or] at hi
      cases hj : x j
      · simp only [reach, hj, change_other x (Ne.symm hi.1), Bool.false_eq_true] at hx ⊢
        exact congrArg Sum.inl (h₀ l hi.2 (Sum.inl_injective hx))
      · simp [reach, hj] at hx
    · simp only [onPath, Sum.elim_inr, Finset.mem_insert, not_or] at hi
      cases hj : x j
      · simp [reach, hj] at hx
      · simp only [reach, hj, change_other x (Ne.symm hi.1)] at hx ⊢
        exact congrArg Sum.inr (h₁ l hi.2 (Sum.inr_injective hx))

/-- Step 1. The two terms of a pair are `1` and `-1`. -/
theorem sign_change (x : Cube n) (i : Fin n) :
    (-1 : ℤ) ^ ones (change x i) = -(-1) ^ ones x := by
  have h : ∀ y : Cube n, (-1 : ℤ) ^ ones y = ∏ j, if y j = true then -1 else 1 := fun y => by
    rw [ones, Finset.prod_ite]; simp
  rw [h, h, ← Finset.mul_prod_erase _ _ (mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => if x j = true then (-1 : ℤ) else 1) (mem_univ i),
    Finset.prod_congr rfl fun j hj => by rw [change_other x (Finset.ne_of_mem_erase hj)]]
  cases hx : x i <;> simp [change, hx]

/-- Step 1. In a tree of a depth less than `n` the sum over the inputs at a leaf is `0`. -/
theorem step1 (t : Tree n) (ht : t.depth < n) (l : Leaf t) [DecidableEq (Leaf t)] :
    ∑ x ∈ univ.filter (fun x => reach t x = l), (-1 : ℤ) ^ ones x = 0 := by
  -- some number does not occur on the path
  obtain ⟨i, hi⟩ : ∃ i, i ∉ onPath t l := by
    by_contra h
    push Not at h
    have h1 := onPath_card t l
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- the inputs form pairs that differ only in the place `i`
  refine Finset.sum_involution (fun x _ => change x i) (fun x _ => ?_) (fun x _ _ h => ?_)
    (fun x hx => ?_) fun x _ => change_change x i
  · rw [sign_change]; ring
  · have := congrFun h i
    simp [change] at this
  · exact Finset.mem_filter.2 ⟨mem_univ _, reach_change t l i hi x (Finset.mem_filter.1 hx).2⟩

/-- Step 2. `e(f)` is the sum over the leaves with the bit `1`. -/
theorem e_eq_zero (f : Cube n → Bool) (t : Tree n) (h : t.Computes f) (ht : t.depth < n) :
    e f = 0 := by
  classical
  have h1 : e f = ∑ l ∈ univ.filter (fun l : Leaf t => label t l = true),
      ∑ x ∈ univ.filter (fun x => reach t x = l), (-1 : ℤ) ^ ones x := by
    rw [e, ← Finset.sum_fiberwise_of_maps_to (g := reach t)
      (t := univ.filter fun l : Leaf t => label t l = true)]
    · refine Finset.sum_congr rfl fun l hl => Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      rw [← h, ← label_reach]; exact (Finset.mem_filter.1 hl).2
    · intro x hx
      refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [label_reach, h]; exact (Finset.mem_filter.1 hx).2
  rw [h1]
  exact Finset.sum_eq_zero fun l _ => step1 t ht l

theorem D_le_n (f : Cube n → Bool) : D f ≤ n := by
  obtain ⟨t, ht, hd⟩ := exists_tree f
  exact (D_le ht).trans hd

/-- Step 2. `e(f) ≠ 0` gives `D(f) = n`. -/
theorem step2 (f : Cube n → Bool) (h : e f ≠ 0) : D f = n := by
  refine le_antisymm (D_le_n f) (not_lt.1 fun hlt => h ?_)
  obtain ⟨t, ht, hd⟩ := D_spec f
  exact e_eq_zero f t ht (hd ▸ hlt)

/-- Step 3. A sum of an odd number of terms `1` and `-1` is odd. -/
theorem step3 (f : Cube n → Bool) (h : Odd (univ.filter fun x => f x = true).card) : e f ≠ 0 := by
  have h1 : ∀ s : Finset (Cube n), Odd (∑ x ∈ s, (-1 : ℤ) ^ ones x) ↔ Odd s.card := fun s => by
    have h2 : ∀ x : Cube n, Odd ((-1 : ℤ) ^ ones x) := fun x => Odd.pow (by decide)
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have h3 := ih
      rw [Finset.sum_cons, Finset.card_cons, Int.odd_add, Nat.odd_add_one, ← Int.not_odd_iff_even]
      have h4 := h2 a
      tauto
  intro h0
  have h2 := (h1 _).2 h
  rw [e] at h0
  rw [h0] at h2
  exact absurd h2 (by decide)

/-- The function with the value `1` exactly at `(0,0,0)` and `(1,1,1)`. -/
def same (x : Cube 3) : Bool := decide (x = (fun _ => false) ∨ x = fun _ => true)

theorem e_same : e same = 1 - 1 := by decide

/-- Step 4. If at most two places are read on `(0,0,0)`, change a place that has not been read. -/
theorem step4 : D same = 3 := by
  refine le_antisymm (D_le_n same) (not_lt.1 fun hlt => ?_)
  obtain ⟨t, ht, hd⟩ := D_spec same
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Decision.path t (fun _ => false) := by
    by_contra h
    push Not at h
    have h1 := Decision.path_card t (fun _ => false)
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have h := Decision.path_eval t (fun _ => false) (change (fun _ => false) i)
    fun j hj => change_other _ fun h => hi (h ▸ hj)
  rw [ht, ht] at h
  revert h
  clear hi
  revert i
  decide

/-- `logic.lower-bounds.balance.proof`. If `e(f) ≠ 0`, then `D(f) = n`; in particular this holds if
the number of the inputs with the value `1` is odd. The converse is false: for the function on three
bits with the value `1` exactly at `(0,0,0)` and `(1,1,1)` one has `e(f) = 0` and `D(f) = 3`. -/
theorem balance :
    (∀ n : ℕ, 1 ≤ n → ∀ f : Cube n → Bool, (e f ≠ 0 → D f = n) ∧
      (Odd (univ.filter fun x => f x = true).card → D f = n)) ∧
    e same = 0 ∧ D same = 3 :=
  ⟨fun _ _ f => ⟨step2 f, fun h => step2 f (step3 f h)⟩, e_same, step4⟩

end Arche.Lessons.Next.N13LowerA.Balance
