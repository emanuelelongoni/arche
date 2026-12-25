import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

open Finset BinaryTree

namespace Arche.Developments.SameCut.Claim4

/-!
Certificate for the claim `m4` of `dev.comb.paths.objects.same-cut`, stated in the section "Orders
are more than brackets" and in the problem "How many orders for one bracketing?".

A binary tree is Mathlib's `BinaryTree Unit`: it is `nil` (empty), or `l △ r`, a node with a left
tree `l` and a right tree `r`. An order of its `n` nodes is a bijection of the nodes with the
moments `0, …, n - 1`.
-/

/-- The nodes of a tree. The empty tree has none. The nodes of `l △ r` are the first node, which is
`none`, the nodes of `l` and the nodes of `r`. -/
def Node : BinaryTree Unit → Type
  | .nil => Empty
  | .node _ l r => Option (Node l ⊕ Node r)

/-- `Inside t u v`: the node `u` lies in the part of `t` that begins with the node `v`. Every node
lies in the part of the first node. Two nodes of the same side are compared there. Otherwise the
answer is no. -/
def Inside : (t : BinaryTree Unit) → Node t → Node t → Prop
  | .nil, _, _ => False
  | .node _ _ _, _, none => True
  | .node _ l _, some (.inl u), some (.inl v) => Inside l u v
  | .node _ _ r, some (.inr u), some (.inr v) => Inside r u v
  | .node _ _ _, none, some _ => False
  | .node _ _ _, some (.inl _), some (.inr _) => False
  | .node _ _ _, some (.inr _), some (.inl _) => False

/-- The nodes of a tree form a finite type. -/
@[instance_reducible] def nodeFintype : (t : BinaryTree Unit) → Fintype (Node t)
  | .nil => inferInstanceAs (Fintype Empty)
  | .node _ l r =>
    letI := nodeFintype l
    letI := nodeFintype r
    inferInstanceAs (Fintype (Option (Node l ⊕ Node r)))

instance (t : BinaryTree Unit) : Fintype (Node t) := nodeFintype t

/-- `h(v)`: the number of nodes in the part that begins with `v`, `v` included. -/
noncomputable def h (t : BinaryTree Unit) (v : Node t) : ℕ := Nat.card {u : Node t // Inside t u v}

/-- The bijections `σ` of a set `α` with a set `T` of moments such that `σ u < σ v` whenever
`R u v` and `u ≠ v`. -/
def Order (α : Type) (R : α → α → Prop) (T : Type) [LT T] : Type :=
  {σ : α ≃ T // ∀ u v, R u v → u ≠ v → σ u < σ v}

/-- The allowed orders of the nodes of a tree: every node comes after all other nodes of its
part. -/
abbrev Orders (t : BinaryTree Unit) : Type := Order (Node t) (Inside t) (Fin t.numNodes)

instance {α T : Type} [Finite α] [Finite T] [LT T] (R : α → α → Prop) : Finite (Order α R T) :=
  Subtype.finite

/-- Only the number of the moments matters. -/
lemma card_order_congr {α T : Type} [LinearOrder T] [Fintype T] (R : α → α → Prop) {k : ℕ}
    (hk : Fintype.card T = k) : Nat.card (Order α R T) = Nat.card (Order α R (Fin k)) := by
  let e : T ≃o Fin k := (Fintype.orderIsoFinOfCardEq T hk).symm
  refine Nat.card_congr ((Equiv.equivCongr (Equiv.refl α) e.toEquiv).subtypeEquiv fun _ => ?_)
  simp

/-- The relation of two sides that do not see each other. -/
def Side {α β : Type} (R : α → α → Prop) (S : β → β → Prop) : α ⊕ β → α ⊕ β → Prop
  | .inl u, .inl v => R u v
  | .inr u, .inr v => S u v
  | _, _ => False

/-- An order on the left, an order on the right and the set `s` of the moments at which one works
on the left are put together. -/
def merge {α β : Type} (R : α → α → Prop) (S : β → β → Prop) (a N : ℕ)
    (x : Σ s : {s : Finset (Fin N) // #s = a},
      Order α R {m // m ∈ s.1} × Order β S {m // ¬ m ∈ s.1}) :
    Order (α ⊕ β) (Side R S) (Fin N) :=
  ⟨(Equiv.sumCongr x.2.1.1 x.2.2.1).trans (Equiv.sumCompl (· ∈ x.1.1)), by
    rintro (u | u) (v | v) huv hne
    · exact x.2.1.2 u v huv fun e => hne (congrArg _ e)
    · exact huv.elim
    · exact huv.elim
    · exact x.2.2.2 u v huv fun e => hne (congrArg _ e)⟩

lemma merge_bijective {α β : Type} [Fintype α] (R : α → α → Prop) (S : β → β → Prop) (N : ℕ) :
    Function.Bijective (merge R S (Fintype.card α) N) := by
  classical
  constructor
  · rintro ⟨⟨s, hs⟩, f, g⟩ ⟨⟨s', hs'⟩, f', g'⟩ e
    have hl : ∀ u, (f.1 u : Fin N) = f'.1 u := fun u =>
      congrArg (fun σ : Order (α ⊕ β) (Side R S) (Fin N) => σ.1 (.inl u)) e
    have hr : ∀ u, (g.1 u : Fin N) = g'.1 u := fun u =>
      congrArg (fun σ : Order (α ⊕ β) (Side R S) (Fin N) => σ.1 (.inr u)) e
    have hss : s = s' := by
      apply eq_of_subset_of_card_le _ (hs'.trans hs.symm).le
      intro m hm
      have := hl (f.1.symm ⟨m, hm⟩)
      rw [Equiv.apply_symm_apply] at this
      change m = _ at this
      rw [this]
      exact (f'.1 _).2
    subst hss
    have hf : f = f' := Subtype.ext (Equiv.ext fun u => Subtype.ext (hl u))
    have hg : g = g' := Subtype.ext (Equiv.ext fun u => Subtype.ext (hr u))
    rw [hf, hg]
  · rintro ⟨σ, hσ⟩
    let s : Finset (Fin N) := univ.map ⟨fun u => σ (.inl u), fun u v e => by simpa using e⟩
    have mem (m : Fin N) : m ∈ s ↔ ∃ u, σ (.inl u) = m := by
      simp only [s, mem_map, mem_univ, true_and]
      rfl
    let f : α ≃ {m // m ∈ s} := Equiv.ofBijective
      (fun u => ⟨σ (.inl u), (mem _).2 ⟨u, rfl⟩⟩)
      ⟨fun u v e => by simpa using e, fun ⟨m, hm⟩ => by
        obtain ⟨u, hu⟩ := (mem m).1 hm
        exact ⟨u, Subtype.ext hu⟩⟩
    let g : β ≃ {m // ¬ m ∈ s} := Equiv.ofBijective
      (fun u => ⟨σ (.inr u), fun hm => by
        obtain ⟨v, hv⟩ := (mem _).1 hm
        simp at hv⟩)
      ⟨fun u v e => by simpa using e, fun ⟨m, hm⟩ => by
        rcases hx : σ.symm m with u | u
        · exact absurd ((mem m).2 ⟨u, by rw [← hx, Equiv.apply_symm_apply]⟩) hm
        · exact ⟨u, Subtype.ext (by change σ _ = m; rw [← hx, Equiv.apply_symm_apply])⟩⟩
    refine ⟨⟨⟨s, by simp [s]⟩, ⟨f, fun u v huv hne => ?_⟩, ⟨g, fun u v huv hne => ?_⟩⟩, ?_⟩
    · exact hσ (.inl u) (.inl v) huv (by simpa using hne)
    · exact hσ (.inr u) (.inr v) huv (by simpa using hne)
    · apply Subtype.ext
      apply Equiv.ext
      rintro (u | u) <;> rfl

/-- The three choices on the two sides are independent. -/
lemma card_side {α β : Type} [Fintype α] [Fintype β] (R : α → α → Prop) (S : β → β → Prop)
    (a b : ℕ) (ha : Fintype.card α = a) :
    Nat.card (Order (α ⊕ β) (Side R S) (Fin (a + b))) =
      (a + b).choose a * (Nat.card (Order α R (Fin a)) * Nat.card (Order β S (Fin b))) := by
  classical
  subst ha
  rw [← Nat.card_eq_of_bijective _ (merge_bijective R S (Fintype.card α + b)), Nat.card_sigma,
    sum_congr rfl (g := fun _ => Nat.card (Order α R (Fin (Fintype.card α))) *
      Nat.card (Order β S (Fin b)))]
  · rw [sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]
  · rintro ⟨s, hs⟩ -
    rw [Nat.card_prod, card_order_congr R (k := Fintype.card α) (by simpa using hs),
      card_order_congr S (k := b) (by
        rw [Fintype.card_subtype_compl]
        simp [hs])]

/-- The relation with one more element that comes after all others. -/
def Top {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | _, none => True
  | some u, some v => R u v
  | none, some _ => False

/-- The last moment is given to the new element. -/
def addLast {α : Type} (R : α → α → Prop) (N : ℕ) (τ : Order α R (Fin N)) :
    Order (Option α) (Top R) (Fin (N + 1)) :=
  ⟨(Equiv.optionCongr τ.1).trans finSuccEquivLast.symm, by
    rintro (_ | u) (_ | v) huv hne
    · exact (hne rfl).elim
    · exact huv.elim
    · simp [Fin.castSucc_lt_last]
    · simpa using τ.2 u v huv (by simpa using hne)⟩

lemma addLast_bijective {α : Type} (R : α → α → Prop) (N : ℕ) :
    Function.Bijective (addLast R N) := by
  constructor
  · intro τ τ' e
    apply Subtype.ext
    apply Equiv.ext
    intro u
    have := congrArg (fun σ : Order (Option α) (Top R) (Fin (N + 1)) => σ.1 (some u)) e
    simpa [addLast] using this
  · rintro ⟨σ, hσ⟩
    have last : σ none = Fin.last N := by
      rcases hx : σ.symm (Fin.last N) with _ | u
      · rw [← hx, Equiv.apply_symm_apply]
      · have := hσ (some u) none trivial (by simp)
        rw [← hx, Equiv.apply_symm_apply] at this
        exact absurd this (Fin.le_last _).not_gt
    let e : Option α ≃ Option (Fin N) := σ.trans finSuccEquivLast
    have he : e none = none := by simp [e, last]
    have hs (u : α) : some (Equiv.removeNone e u) = e (some u) := by
      apply Equiv.removeNone_some
      rcases hx : e (some u) with _ | m
      · exact absurd (e.injective (hx.trans he.symm)) (by simp)
      · exact ⟨m, rfl⟩
    have key (u : α) : (Equiv.removeNone e u).castSucc = σ (some u) := by
      have := congrArg finSuccEquivLast.symm (hs u)
      simpa [e] using this
    refine ⟨⟨Equiv.removeNone e, fun u v huv hne => ?_⟩, ?_⟩
    · rw [← Fin.castSucc_lt_castSucc_iff, key, key]
      exact hσ (some u) (some v) huv (by simpa using hne)
    · apply Subtype.ext
      apply Equiv.ext
      rintro (_ | u)
      · simp [addLast, last]
      · simp [addLast, key]

lemma inside_eq (l r : BinaryTree Unit) :
    Inside (l △ r) = Top (Side (Inside l) (Inside r)) := by
  funext u v
  rcases u with _ | u | u <;> rcases v with _ | v | v <;> rfl

/-- There are as many nodes as Mathlib's `numNodes` says. -/
lemma card_node (t : BinaryTree Unit) : Fintype.card (Node t) = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    change Fintype.card (Option (Node l ⊕ Node r)) = l.numNodes + r.numNodes + 1
    rw [Fintype.card_option, Fintype.card_sum, hl, hr]

/-- Cutting off the outermost node. -/
lemma card_orders_node (l r : BinaryTree Unit) :
    Nat.card (Orders (l △ r)) = (l.numNodes + r.numNodes).choose l.numNodes *
      (Nat.card (Orders l) * Nat.card (Orders r)) := by
  rw [← card_side (Inside l) (Inside r) _ _ (card_node l),
    Nat.card_eq_of_bijective _ (addLast_bijective (Side (Inside l) (Inside r)) _), ← inside_eq]
  rfl

lemma card_orders_nil : Nat.card (Orders nil) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun a b => Subtype.ext (Equiv.ext fun u => (u : Empty).elim)⟩,
    ⟨⟨(Equiv.equivOfIsEmpty Empty (Fin 0) : Empty ≃ Fin 0), fun u => (u : Empty).elim⟩⟩⟩

lemma h_none (l r : BinaryTree Unit) : h (l △ r) none = l.numNodes + r.numNodes + 1 := by
  rw [show l.numNodes + r.numNodes + 1 = (l △ r).numNodes from rfl, ← card_node,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun u => ?_)
  rw [inside_eq]
  rcases u with _ | u <;> trivial

lemma h_left (l r : BinaryTree Unit) (v : Node l) : h (l △ r) (some (.inl v)) = h l v := by
  refine (Nat.card_eq_of_bijective
    (fun u : {u // Inside l u v} => (⟨some (.inl u.1), u.2⟩ :
      {u : Node (l △ r) // Inside (l △ r) u (some (.inl v))})) ⟨fun a b e => ?_, ?_⟩).symm
  · exact Subtype.ext (Sum.inl_injective (Option.some_injective _ (congrArg Subtype.val e)))
  · rintro ⟨_ | u | u, hu⟩
    · exact hu.elim
    · exact ⟨⟨u, hu⟩, rfl⟩
    · exact hu.elim

lemma h_right (l r : BinaryTree Unit) (v : Node r) : h (l △ r) (some (.inr v)) = h r v := by
  refine (Nat.card_eq_of_bijective
    (fun u : {u // Inside r u v} => (⟨some (.inr u.1), u.2⟩ :
      {u : Node (l △ r) // Inside (l △ r) u (some (.inr v))})) ⟨fun a b e => ?_, ?_⟩).symm
  · exact Subtype.ext (Sum.inr_injective (Option.some_injective _ (congrArg Subtype.val e)))
  · rintro ⟨_ | u | u, hu⟩
    · exact hu.elim
    · exact hu.elim
    · exact ⟨⟨u, hu⟩, rfl⟩

lemma prod_h_node (l r : BinaryTree Unit) :
    ∏ v, h (l △ r) v = (l.numNodes + r.numNodes + 1) * ((∏ v, h l v) * ∏ v, h r v) := by
  let f : Option (Node l ⊕ Node r) → ℕ := h (l △ r)
  have e : ∏ v, f v = f none * ((∏ v, f (some (.inl v))) * ∏ v, f (some (.inr v))) := by
    rw [Fintype.prod_option, Fintype.prod_sum_type]
  refine e.trans ?_
  simp only [f, h_none, h_left, h_right]

/-- `(i + j)!` counted by the moments of the left side. -/
lemma factorial_add (i j : ℕ) :
    (i + j).factorial = (i + j).choose i * i.factorial * j.factorial := by
  rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial i j]

/-- The formula without a division, by induction on the tree. -/
lemma orders_mul_prod (t : BinaryTree Unit) :
    Nat.card (Orders t) * ∏ v, h t v = t.numNodes.factorial := by
  induction t with
  | nil =>
    rw [card_orders_nil, one_mul]
    exact Fintype.prod_empty (ι := Empty) _
  | node a l r hl hr =>
    change Nat.card (Orders (l △ r)) * ∏ v, h (l △ r) v = (l.numNodes + r.numNodes + 1).factorial
    rw [card_orders_node, prod_h_node, Nat.factorial_succ, factorial_add, ← hl, ← hr]
    ring

/-- The sum over all trees, by the same cut. -/
lemma sum_orders (n : ℕ) : ∑ t ∈ treesOfNumNodesEq n, Nat.card (Orders t) = n.factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [treesOfNumNodesEq_zero, sum_singleton, card_orders_nil, Nat.factorial_zero]
    | succ n =>
      rw [treesOfNumNodesEq_succ, sum_biUnion]
      · rw [sum_congr rfl (g := fun _ => n.factorial)]
        · rw [sum_const, Nat.card_antidiagonal, smul_eq_mul, Nat.factorial_succ]
        · rintro ⟨i, j⟩ hij
          have hn : i + j = n := mem_antidiagonal.mp hij
          rw [sum_map, sum_product, ← hn, factorial_add i j,
            ← ih i (by omega), ← ih j (by omega), mul_assoc, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun l hl => ?_
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          rw [mem_treesOfNumNodesEq] at hl hr
          change Nat.card (Orders (l △ r)) = _
          rw [card_orders_node, hl, hr]
      · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
        aesop

/-- The tree of `(ab)(cd)`: a first node with one node on each side. -/
def balanced : BinaryTree Unit := (nil △ nil) △ (nil △ nil)

/-- The other four trees with three nodes: those of `a(b(cd))`, `a((bc)d)`, `(a(bc))d` and
`((ab)c)d`. -/
def others : List (BinaryTree Unit) :=
  [nil △ (nil △ (nil △ nil)), nil △ ((nil △ nil) △ nil), (nil △ (nil △ nil)) △ nil,
    ((nil △ nil) △ nil) △ nil]

/-- There are no more than these five, since the third Catalan number is `5`. -/
lemma trees_three (t : BinaryTree Unit) : t.numNodes = 3 ↔ t ∈ balanced :: others := by
  have e : (balanced :: others).toFinset = treesOfNumNodesEq 3 := by
    apply eq_of_subset_of_card_le
    · intro t ht
      rw [mem_treesOfNumNodesEq]
      simp only [List.mem_toFinset, balanced, others, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [treesOfNumNodesEq_card_eq_catalan, catalan_three]
      decide
  rw [← mem_treesOfNumNodesEq, ← e, List.mem_toFinset]

/-- The claim `m4`. -/
theorem certificate :
    -- the number of allowed orders is n! divided by the product of all h(v), without remainder
    (∀ (n : ℕ) (t : BinaryTree Unit), t.numNodes = n →
      ∏ v, h t v ∣ n.factorial ∧ Nat.card (Orders t) = n.factorial / ∏ v, h t v) ∧
    -- the sum of these numbers over all binary trees with n nodes is n!
    (∀ n : ℕ, (∀ t, t ∈ treesOfNumNodesEq n ↔ t.numNodes = n) ∧
      ∑ t ∈ treesOfNumNodesEq n, Nat.card (Orders t) = n.factorial) ∧
    -- for n = 3 there are five trees, with the numbers 2, 1, 1, 1, 1; the 2 belongs to (ab)(cd)
    (balanced :: others).Nodup ∧ (∀ t, t.numNodes = 3 ↔ t ∈ balanced :: others) ∧
    (balanced :: others).map (fun t => Nat.card (Orders t)) = [2, 1, 1, 1, 1] := by
  refine ⟨?_, fun n => ⟨fun t => mem_treesOfNumNodesEq, sum_orders n⟩, by decide, trees_three, ?_⟩
  · rintro n t rfl
    have e := orders_mul_prod t
    have pos : 0 < ∏ v, h t v :=
      Nat.pos_of_ne_zero fun z => t.numNodes.factorial_ne_zero (by rw [← e, z, mul_zero])
    exact ⟨⟨_, by rw [← e, mul_comm]⟩, (Nat.div_eq_of_eq_mul_left pos e.symm).symm⟩
  · simp only [balanced, others, List.map_cons, List.map_nil, card_orders_node, card_orders_nil]
    decide

end Arche.Developments.SameCut.Claim4
