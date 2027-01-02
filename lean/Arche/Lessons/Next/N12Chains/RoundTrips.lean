import Arche.Lessons.Heights.Loops
import Arche.Lessons.MarkovChains.Kac
import Arche.Lessons.Positive.Balance
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.Positive.Field

/-!
# Kolmogorov's test with round trips

The quotients `p_{xy} / p_{yx}` are differences on the graph of the chain with values in the group of
the positive numbers, which is written additively here as `Additive {r : ℝ // 0 < r}`. They come from
heights exactly if the chain is in balance.
-/

set_option autoImplicit false

open Finset SimpleGraph
open Arche.Lessons.MarkovChains.HittingFinite (Chain Reach)
open Arche.Lessons.MarkovChains.ReturnTimes (Stationary)
open Arche.Lessons.Heights.Basic (IsDiff FromHeights)
noncomputable section
namespace Arche.Lessons.Next.N12Chains.RoundTrips

variable {S : Type} [Fintype S] (C : Chain S)

/-- The graph of the chain: `x ≠ y` are neighbours if `p_{xy} > 0`. -/
def graph (sym : ∀ x y, 0 < C.p x y ↔ 0 < C.p y x) : SimpleGraph S where
  Adj x y := x ≠ y ∧ 0 < C.p x y
  symm := ⟨fun x y h => ⟨h.1.symm, (sym x y).1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The product of the chances along a walk. -/
def product {G : SimpleGraph S} : {x y : S} → G.Walk x y → ℝ
  | _, _, .nil => 1
  | x, _, .cons (v := v) _ w => C.p x v * product w

lemma product_append {G : SimpleGraph S} {x y z : S} (v : G.Walk x y) (w : G.Walk y z) :
    product C (v.append w) = product C v * product C w := by
  induction v with
  | nil => simp [product]
  | cons e v ih => simp [product, ih, mul_assoc]

/-- The differences: the quotient of the two chances, for neighbours. -/
def d (x y : S) : Additive {r : ℝ // 0 < r} :=
  if h : 0 < C.p x y ∧ 0 < C.p y x then .ofMul ⟨C.p x y / C.p y x, div_pos h.1 h.2⟩ else 0

/-- An element of the additive group, read as a positive number. -/
abbrev num (a : Additive {r : ℝ // 0 < r}) : ℝ := a.toMul.1

variable {C} (sym : ∀ x y, 0 < C.p x y ↔ 0 < C.p y x)
include sym

lemma num_d {x y : S} (h : 0 < C.p x y) : num (d C x y) = C.p x y / C.p y x := by
  simp only [d, h, (sym x y).1 h, and_self, dite_true]
  rfl

/-- The way back has the inverse value. -/
lemma isDiff : IsDiff (graph C sym) (d C) := by
  intro x y e
  refine Additive.toMul.injective (Subtype.ext ?_)
  change num (d C y x) = (num (d C x y))⁻¹
  rw [num_d sym e.2, num_d sym ((sym x y).1 e.2), inv_div]

/-- Step 2, the first half: along a walk the product of `d` is the product of the chances on the way,
divided by the product on the way back. -/
lemma num_sum {x y : S} (w : (graph C sym).Walk x y) :
    0 < product C w.reverse ∧
      num (Heights.Basic.sum (d C) w) = product C w / product C w.reverse := by
  induction w with
  | nil => exact ⟨one_pos, (div_one (1 : ℝ)).symm⟩
  | @cons u v z e w ih =>
    have back := (sym u v).1 e.2
    have rev : product C (Walk.cons e w).reverse = product C w.reverse * C.p v u := by
      rw [Walk.reverse_cons, product_append]; simp [product]
    refine ⟨rev ▸ mul_pos ih.1 back, ?_⟩
    change num (d C u v) * num (Heights.Basic.sum (d C) w) = C.p u v * product C w / _
    rw [ih.2, num_d sym e.2, rev, div_mul_div_comm, mul_comm (C.p v u)]

/-- So `d` adds up to zero along a walk exactly if both directions have the same product. -/
lemma sum_zero_iff {x y : S} (w : (graph C sym).Walk x y) :
    Heights.Basic.sum (d C) w = 0 ↔ product C w = product C w.reverse := by
  obtain ⟨pos, e⟩ := num_sum sym w
  rw [← div_eq_one_iff_eq pos.ne', ← e]
  exact ⟨fun h => by rw [h]; rfl, fun h => Additive.toMul.injective (Subtype.ext h)⟩

/-- Step 1: balance gives heights, namely `π`. -/
lemma heights_of_balance {π : S → ℝ} (pos : ∀ x, 0 < π x)
    (bal : ∀ x y, π x * C.p x y = π y * C.p y x) : FromHeights (graph C sym) (d C) := by
  refine ⟨fun x => .ofMul ⟨π x, pos x⟩, fun x y e => Additive.toMul.injective (Subtype.ext ?_)⟩
  change num (d C x y) = π y / π x
  rw [num_d sym e.2, div_eq_div_iff ((sym x y).1 e.2).ne' (pos x).ne', mul_comm, bal]

/-- Step 3: heights give balance. The heights, divided by their sum, are a distribution in balance, so
they are stationary, and there is only one stationary distribution. -/
lemma balance_of_heights [DecidableEq S] [Nonempty S] (irr : ∀ x y, Reach C x y) {π : S → ℝ}
    (stat : Stationary C π) (H : FromHeights (graph C sym) (d C)) (x y : S) :
    π x * C.p x y = π y * C.p y x := by
  obtain ⟨h, hh⟩ := H
  let s : ℝ := ∑ x, num (h x)
  have pos (x : S) : 0 < num (h x) := (h x).toMul.2
  have total : 0 < s := sum_pos (fun x _ => pos x) univ_nonempty
  have raw (x y : S) : num (h x) * C.p x y = num (h y) * C.p y x := by
    by_cases ne : x = y
    · rw [ne]
    by_cases e : 0 < C.p x y
    · have q : num (d C x y) = num (h y) / num (h x) := congrArg num (hh x y ⟨ne, e⟩)
      rw [num_d sym e, div_eq_div_iff ((sym x y).1 e).ne' (pos x).ne'] at q
      rw [mul_comm, q]
    · rw [le_antisymm (not_lt.1 e) (C.pos x y),
        le_antisymm (not_lt.1 fun e' => e ((sym x y).2 e')) (C.pos y x), mul_zero, mul_zero]
  let μ : S → ℝ := fun x => num (h x) / s
  have bal (x y : S) : μ x * C.p x y = μ y * C.p y x := by
    simp only [μ, div_mul_eq_mul_div, raw x y]
  have nonneg (x : S) : 0 ≤ μ x := (div_pos (pos x) total).le
  have one : ∑ x, μ x = 1 := by simp only [μ, ← sum_div]; exact div_self total.ne'
  have st : Stationary C μ :=
    ⟨nonneg, one, congrFun (Positive.Balance.detailed C.p C.pos C.row μ nonneg one bal)⟩
  obtain ⟨ρ, -, only, -⟩ := MarkovChains.Kac.kac C irr
  rw [only π stat, ← only μ st]
  exact bal x y

/-- prob.chains.round-trips.proof. The equivalence of (a), (b) and (c); (a) holds if the graph is a
tree, and if the states lie in a row and each step leads at most to the next state on either side. -/
theorem round_trips [DecidableEq S] [Nonempty S] (irr : ∀ x y, Reach C x y) {π : S → ℝ}
    (stat : Stationary C π) :
    List.TFAE [
      ∀ x y, π x * C.p x y = π y * C.p y x,
      ∀ (x : S) (w : (graph C sym).Walk x x), product C w = product C w.reverse,
      ∀ (x : S) (w : (graph C sym).Walk x x), w.IsCycle → product C w = product C w.reverse] ∧
    ((graph C sym).IsTree → ∀ x y, π x * C.p x y = π y * C.p y x) ∧
    (∀ (m : ℕ) (e : S ≃ Fin m),
      (∀ x y, 0 < C.p x y → (e x : ℕ) ≤ e y + 1 ∧ (e y : ℕ) ≤ e x + 1) →
      ∀ x y, π x * C.p x y = π y * C.p y x) := by
  have loops := (Heights.Loops.loops (isDiff sym)).1
  have pos : ∀ x, 0 < π x := by
    obtain ⟨ρ, -, only, h⟩ := MarkovChains.Kac.kac C irr
    rw [only π stat]
    exact fun x => (h x).2
  have ab : (∀ x y, π x * C.p x y = π y * C.p y x) ↔
      ∀ (x : S) (w : (graph C sym).Walk x x), product C w = product C w.reverse := by
    simp only [← sum_zero_iff sym]
    exact ⟨fun bal => (loops.out 1 2).1 (heights_of_balance sym pos bal),
      fun h => balance_of_heights sym irr stat ((loops.out 1 2).2 h)⟩
  have ac : (∀ x y, π x * C.p x y = π y * C.p y x) ↔ ∀ (x : S) (w : (graph C sym).Walk x x),
      w.IsCycle → product C w = product C w.reverse := by
    simp only [← sum_zero_iff sym]
    exact ⟨fun bal => (loops.out 1 3).1 (heights_of_balance sym pos bal),
      fun h => balance_of_heights sym irr stat ((loops.out 1 3).2 h)⟩
  have tree (h : (graph C sym).IsAcyclic) : ∀ x y, π x * C.p x y = π y * C.p y x :=
    ac.2 fun x w c => absurd c (h w)
  refine ⟨?_, fun h => tree h.isAcyclic, fun m e near => tree ?_⟩
  · tfae_have 1 ↔ 2 := ab
    tfae_have 1 ↔ 3 := ac
    tfae_finish
  · -- the graph is a part of a path
    let f : graph C sym →g pathGraph m := ⟨e, fun {x y} a => by
      have ne : (e x : ℕ) ≠ e y := fun h => a.1 (e.injective (Fin.ext h))
      have := near x y a.2
      rw [pathGraph_adj]
      omega⟩
    exact (isAcyclic_pathGraph m).comap f e.injective

end Arche.Lessons.Next.N12Chains.RoundTrips
