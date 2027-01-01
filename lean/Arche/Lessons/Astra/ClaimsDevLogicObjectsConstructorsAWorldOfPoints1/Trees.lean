import Init

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsConstructorsAWorldOfPoints1.Trees

inductive Tree where
  | leaf
  | fork (left right : Tree)

def evalTree (a : Nat) (g : Nat → Nat → Nat) : Tree → Nat
  | .leaf => a
  | .fork l r => g (evalTree a g l) (evalTree a g r)

def Rules (a : Nat) (g : Nat → Nat → Nat) (h : Tree → Nat) : Prop :=
  h .leaf = a ∧ ∀ l r, h (.fork l r) = g (h l) (h r)

/-- Enumerate all nodes in postorder. A true entry marks a leaf. -/
def nodes : Tree → List Bool
  | .leaf => [true]
  | .fork l r => nodes l ++ nodes r ++ [false]

/-- A path to a leaf with exactly n forks takes one branch at every fork. -/
inductive PathLength : Tree → Nat → Prop where
  | stop : PathLength .leaf 0
  | left {l r : Tree} {n : Nat} : PathLength l n → PathLength (.fork l r) (n + 1)
  | right {l r : Tree} {n : Nat} : PathLength r n → PathLength (.fork l r) (n + 1)

def height := evalTree 0 (fun v w => max v w + 1)

theorem attained (t : Tree) : PathLength t (height t) := by
  induction t with
  | leaf => exact .stop
  | fork l r hl hr =>
    change PathLength (.fork l r) (max (height l) (height r) + 1)
    cases Nat.le_total (height l) (height r) with
    | inl h => rw [Nat.max_eq_right h]; exact .right hr
    | inr h => rw [Nat.max_eq_left h]; exact .left hl

theorem upper {t : Tree} {n : Nat} (p : PathLength t n) : n ≤ height t := by
  induction p with
  | stop => exact Nat.zero_le _
  | left _ ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_left _ _))
  | right _ ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_right _ _))

example : height (.fork .leaf (.fork .leaf .leaf)) = 2 := rfl

theorem certificate :
    (∀ (a : Nat) (g : Nat → Nat → Nat),
      Rules a g (evalTree a g) ∧ ∀ h, Rules a g h → h = evalTree a g) ∧
    (∀ t, evalTree 1 Nat.add t = ((nodes t).filter id).length) ∧
    (∀ t, evalTree 0 (fun v w => v + w + 1) t = ((nodes t).filter Bool.not).length) ∧
    (∀ t, evalTree 1 (fun v w => v + w + 1) t = (nodes t).length) ∧
    (∀ t, PathLength t (height t) ∧ ∀ n, PathLength t n → n ≤ height t) := by
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨attained t, fun _ => upper⟩⟩
  · intro a g
    refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_⟩
    intro h hh
    funext t
    induction t with
    | leaf => exact hh.1
    | fork l r hl hr => rw [hh.2, hl, hr]; rfl
  · intro t
    induction t with
    | leaf => rfl
    | fork l r hl hr => simp [evalTree, nodes, List.filter_append, hl, hr]
  · intro t
    induction t with
    | leaf => rfl
    | fork l r hl hr => simp [evalTree, nodes, List.filter_append, hl, hr]; exact Nat.add_assoc _ _ _
  · intro t
    induction t with
    | leaf => rfl
    | fork l r hl hr => simp [evalTree, nodes, hl, hr]; exact Nat.add_assoc _ _ _

end Arche.Lessons.Astra.ClaimsDevLogicObjectsConstructorsAWorldOfPoints1.Trees
