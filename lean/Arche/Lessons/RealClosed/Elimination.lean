import Arche.Lessons.RealClosed.OneQuantifier
import Arche.Lessons.RealClosed.ParametricChains
import Arche.Lessons.RealClosed.NoEquation

/-! # Quantifier elimination with Sturm's theorem (logic.real.elimination.proof)

`eliminate φ` is a formula without quantifiers for `φ`. The function is defined without choice and can
be computed. -/

open FirstOrder FirstOrder.Language Polynomial
namespace Arche.Lessons.RealClosed.Elimination
open Formulas Conditions OneQuantifier ParametricDivision ParametricDivision.Tree
  ParametricChains

universe u
variable {α β : Type u}

/-! ### The procedure -/

/-- Add the results. -/
def sumTree : List (Tree β ℤ) → Tree β ℤ
  | [] => .leaf 0
  | t :: l => t.bind fun a => (sumTree l).bind fun b => .leaf (a + b)

/-- All answers are "yes". -/
def allTree : List (Tree β Bool) → Tree β Bool
  | [] => .leaf true
  | t :: l => t.bind fun a => if a then allTree l else .leaf false

/-- Is `F ≠ 0`, and has `F` a root `x` with all `g(x) > 0`? -/
def goodRoot (F : Poly (Option β)) (gs : List (Poly (Option β))) : Tree β Bool :=
  (strip (fracs F)).bind fun f => match f with
    | [] => .leaf false
    | b :: q => (sumTree ((CountSigns.products gs).map (number F (b :: q)))).bind fun n =>
        .leaf (decide (0 < n))

/-- Is `F = 0`? -/
def isZero (F : Poly (Option β)) : Tree β Bool :=
  (strip (fracs F)).bind fun f => .leaf f.isEmpty

/-- Is the highest coefficient of `g` positive (`s = 1`), or `(-1)^deg` times it (`s = -1`)? -/
def topPos (s : ℤ) (g : Poly (Option β)) : Tree β Bool :=
  (strip (fracs g)).bind fun f => match f with
    | [] => .leaf false
    | b :: q => .cases b.signPoly (fun _ => .leaf (decide (s ^ q.length < 0))) (fun _ => .leaf false)
        (fun _ => .leaf (decide (0 < s ^ q.length)))

/-- The product of the list. -/
def product (gs : List (Poly (Option β))) : Poly (Option β) := gs.foldr (· * ·) 1

/-- Is there an `x` with all `g(x) > 0`? -/
def noEquation (gs : List (Poly (Option β))) : Comb β :=
  either (either (allTree (gs.map (topPos 1))).toComb (allTree (gs.map (topPos (-1)))).toComb)
    (goodRoot (deriv (product gs)) gs).toComb

/-- The sum of the squares. -/
def sumSq (fs : List (Poly (Option β))) : Poly (Option β) := fs.foldr (fun p q => p * p + q) 0

/-- Is there an `x` with all `f(x) = 0` and all `g(x) > 0`? If the polynomial `∑ f²` is `0` for the
given parameters, the equation is left out. -/
def system (s : List (Poly (Option β)) × List (Poly (Option β))) : Comb β :=
  either (goodRoot (sumSq s.1) s.2).toComb (both (isZero (sumSq s.1)).toComb (noEquation s.2))

/-- Remove the quantifier `∃` for the variable `none`. -/
def ex (c : Comb (Option β)) : Comb β := any ((systems c).map system)

/-- Remove all quantifiers. -/
def eliminate (φ : L.Formula α) : Comb α := ofFree ex φ

/-! ### The procedure is correct -/

section Correct
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (v : β → R)

omit [IsStrictOrderedRing R] in
lemma run_sumTree (l : List (Tree β ℤ)) : (sumTree l).run v = (l.map (Tree.run v)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [sumTree, Tree.run_bind, Tree.run, ih]

omit [IsStrictOrderedRing R] in
lemma run_allTree (l : List (Tree β Bool)) :
    (allTree l).run v = true ↔ ∀ t ∈ l, t.run v = true := by
  induction l with
  | nil => simp [allTree, Tree.run]
  | cons t l ih =>
    rw [allTree, Tree.run_bind]
    by_cases h : t.run v = true <;> simp [h, ih, Tree.run]

lemma map_products {A B : Type*} [One A] [Mul A] [One B] [Mul B] (φ : A → B) (h1 : φ 1 = 1)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (gs : List A) :
    (CountSigns.products gs).map φ = CountSigns.products (gs.map φ) := by
  induction gs with
  | nil => simp [CountSigns.products, h1]
  | cons g l ih =>
    rw [CountSigns.products, List.map_cons, CountSigns.products, ← ih, List.map_flatMap,
      List.flatMap_map]
    simp [hmul]

/-- The result of removing the highest zeros. -/
lemma strip_cases (F : Poly (Option β)) :
    ((strip (fracs F)).run v = [] ∧ asPoly v F = 0) ∨
      ∃ b q, (strip (fracs F)).run v = b :: q ∧ Proper v (b :: q) ∧ b.val v ≠ 0 ∧
        toPoly v (b :: q) = asPoly v F := by
  obtain ⟨h1, h2⟩ := run_strip (allGood_fracs v F)
  rw [toPoly_fracs] at h1
  rcases h2 with h2 | h2
  · exact .inl ⟨h2, by rw [← h1, h2]; rfl⟩
  · obtain ⟨-, b, q, h, hb⟩ := id h2
    rw [h] at h1 h2
    exact .inr ⟨b, q, h, h2, hb, h1⟩

/-- The case with an equation, by the second and the third step. -/
lemma run_goodRoot [IsRealClosed R] (F : Poly (Option β)) (gs : List (Poly (Option β))) :
    (goodRoot F gs).run v = true ↔ asPoly v F ≠ 0 ∧
      ∃ c, (asPoly v F).eval c = 0 ∧ ∀ g ∈ gs, 0 < (asPoly v g).eval c := by
  rw [goodRoot, Tree.run_bind]
  rcases strip_cases v F with ⟨h, h0⟩ | ⟨b, q, h, hp, hb, hF⟩
  · rw [h]; simp [Tree.run, h0]
  · have h0 : asPoly v F ≠ 0 := hF ▸ toPoly_ne_zero hb
    rw [h, Tree.run_bind, Tree.run, decide_eq_true_iff, run_sumTree, List.map_map]
    have e : (CountSigns.products gs).map (Tree.run v ∘ number F (b :: q)) =
        (CountSigns.products (gs.map (asPoly v))).map (SturmChain.Q (asPoly v F)) := by
      rw [← map_products (asPoly v) (Poly.eval_one _) (fun _ _ => Poly.eval_mul _ _ _), List.map_map]
      exact List.map_congr_left fun g _ => run_number F g hp hF
    rw [e, ← CountSigns.exists_iff h0]
    simp [h0]

lemma run_isZero (F : Poly (Option β)) : (isZero F).run v = true ↔ asPoly v F = 0 := by
  rw [isZero, Tree.run_bind]
  rcases strip_cases v F with ⟨h, h0⟩ | ⟨b, q, h, hp, hb, hF⟩
  · rw [h]; simp [Tree.run, h0]
  · rw [h]; simp [Tree.run, ← hF, toPoly_ne_zero hb]

lemma run_topPos (s : ℤ) (g : Poly (Option β)) :
    (topPos s g).run v = true ↔
      0 < (s : R) ^ (asPoly v g).natDegree * (asPoly v g).leadingCoeff := by
  rw [topPos, Tree.run_bind]
  rcases strip_cases v g with ⟨h, h0⟩ | ⟨b, q, h, hp, hb, hF⟩
  · rw [h]; simp [Tree.run, h0]
  · have hz : (s ^ q.length < 0 ↔ (s : R) ^ q.length < 0) ∧
        (0 < s ^ q.length ↔ 0 < (s : R) ^ q.length) := by
      constructor <;> norm_cast
    rw [h, ← hF, natDegree_toPoly hb, leadingCoeff_toPoly hb]
    dsimp only
    rw [run_cases (hp.1 b (by simp))]
    rcases hb.lt_or_gt with h | h
    · rw [ite_eq_left h, Tree.run, decide_eq_true_iff, hz.1]
      exact ⟨fun h' => mul_pos_of_neg_of_neg h' h, fun h' => neg_of_mul_pos_left h' h.le⟩
    · rw [ite_eq_right h.not_gt, ite_eq_right hb, Tree.run, decide_eq_true_iff, hz.2,
        mul_pos_iff_of_pos_right h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma asPoly_product (gs : List (Poly (Option β))) :
    asPoly v (product gs) = (gs.map (asPoly v)).prod := by
  induction gs with
  | nil => exact Poly.eval_one _
  | cons g l ih => rw [List.map_cons, List.prod_cons, ← ih]; exact Poly.eval_mul _ _ _

/-- The case without an equation, by the fourth step. -/
lemma holds_noEquation [IsRealClosed R] (gs : List (Poly (Option β))) :
    (noEquation gs).Holds v ↔ ∃ x, ∀ g ∈ gs, 0 < (asPoly v g).eval x := by
  have h := NoEquation.exists_iff (gs.map (asPoly v))
  simp only [List.forall_mem_map] at h
  rw [h, noEquation, holds_either, holds_either, Tree.holds_toComb, Tree.holds_toComb, Tree.holds_toComb,
    run_allTree, run_allTree, run_goodRoot, asPoly_deriv, asPoly_product]
  simp [run_topPos]

lemma eval_sumSq (w : Option β → R) (fs : List (Poly (Option β))) :
    0 ≤ (sumSq fs).eval w ∧ ((sumSq fs).eval w = 0 ↔ ∀ p ∈ fs, p.eval w = 0) := by
  induction fs with
  | nil => simp [sumSq]
  | cons p l ih =>
    have e : (sumSq (p :: l)).eval w = p.eval w * p.eval w + (sumSq l).eval w := by
      simp [sumSq]
    rw [e, List.forall_mem_cons, ← ih.2, add_eq_zero_iff_of_nonneg (mul_self_nonneg _) ih.1,
      mul_self_eq_zero]
    exact ⟨add_nonneg (mul_self_nonneg _) ih.1, Iff.rfl⟩

lemma holds_system [IsRealClosed R] (s : List (Poly (Option β)) × List (Poly (Option β))) :
    (system s).Holds v ↔ ∃ x : R, (∀ p ∈ s.1, (p.eval fun o => o.elim x v) = 0) ∧
      ∀ p ∈ s.2, 0 < p.eval fun o => o.elim x v := by
  rw [system, holds_either, holds_both, Tree.holds_toComb, Tree.holds_toComb, run_goodRoot, run_isZero,
    holds_noEquation]
  have e : ∀ x : R, (∀ p ∈ s.1, (p.eval fun o => o.elim x v) = 0) ↔
      (asPoly v (sumSq s.1)).eval x = 0 := fun x => by
    rw [eval_asPoly]; exact (eval_sumSq _ _).2.symm
  simp only [e]
  simp only [← eval_asPoly]
  by_cases h : asPoly v (sumSq s.1) = 0 <;> simp [h]

/-- One quantifier is removed correctly in every real closed field. -/
theorem removes_ex (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    Removes.{u} R ex := by
  intro β c v
  change (any ((systems c).map system)).Holds v ↔ _
  rw [holds_any]
  simp only [List.mem_map, exists_exists_and_eq_and, holds_system, holds_systems (β := Option β)]
  exact ⟨fun ⟨s, hs, x, h⟩ => ⟨x, s, hs, h⟩, fun ⟨x, s, hs, h⟩ => ⟨s, hs, x, h⟩⟩

end Correct

/-- The condition `eliminate φ` holds at `y` if and only if `φ` is true at `y`. -/
theorem holds_eliminate (φ : L.Formula α) {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (y : α → R) :
    (eliminate φ).Holds y ↔ φ.Realize y := holds_ofFree (removes_ex R) φ y

/-- A formula without quantifiers as a combination of conditions `p = 0` and `p > 0`. -/
def combination (φ : L.Formula α) : Comb α := ofFree (fun _ => .ff) φ

/-- logic.real.elimination.proof. For each formula `φ` in the language of ordered rings with the free
variables `y₁, …, y_m` there is one formula without quantifiers, `(eliminate φ).toFormula`, that is true
for the same `y ∈ R^m` as `φ` in every real closed field `R`, in every universe. A formula `φ` without
quantifiers is, in every ordered field, equivalent to `combination φ`, a combination with "and" and
"or" of conditions `p(y) = 0` and `p(y) > 0` with polynomials `p` over `ℤ`. -/
theorem elimination {m : ℕ} (φ : L.Formula (Fin m)) :
    (eliminate φ).toFormula.IsQF ∧
    (∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (y : Fin m → R),
      φ.Realize y ↔ (eliminate φ).toFormula.Realize y) ∧
    (φ.IsQF → ∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (y : Fin m → R),
      φ.Realize y ↔ (combination φ).Holds y) :=
  ⟨Comb.isQF_toFormula _, fun _ _ _ _ _ y =>
    ((Comb.realize_toFormula y _).trans (holds_eliminate φ y)).symm,
    fun h _ _ _ _ y => (holds_ofFree_of_isQF φ h y).symm⟩

end Arche.Lessons.RealClosed.Elimination
