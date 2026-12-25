import Arche.Drills.Claims.NaturalRules
import Mathlib.GroupTheory.Subgroup.Center

/-!
Certificates for the fixed drills of `cat.bidual.transformation`.

Natural rules, lists, orders and permutations are defined as for the claims of the page, in
`Arche.Drills.Claims.NaturalRules`.
-/

set_option autoImplicit false

open CategoryTheory Arche.Drills.Claims.NaturalRules

namespace Arche.Drills.Items.NaturalRules

universe u v w

/-! ### Does it look at the words? -/

/-- The rule `α` gives the same result before and after replacing the items by means of any map. -/
def Agrees (α : ∀ X : Type u, List X → List X) : Prop :=
  ∀ (X Y : Type u) (f : X → Y) (l : List X), (α X l).map f = α Y (l.map f)

open Classical in
/-- Keep only the items that occur exactly once. -/
noncomputable def onlyOnce (X : Type u) (l : List X) : List X :=
  l.filter fun x => decide (l.count x = 1)

/-- Drill `cat.bidual.transformation/which-rules`: the first, third and fourth rule agree with all
maps, the second and fifth do not. For the fifth it does not matter what the rule does with lists of
fewer than two items. The next parts are the counterexample `(1, 2)` with `f(1) = f(2)`, and the
reason: a rule that takes from a list the items at certain places, which depend only on its length,
agrees with all maps. (Places are counted from `0`; a place that the list does not have is skipped.)
The last part says that to agree is to be natural. -/
theorem which_rules :
    Agrees.{u} (fun _ l => l.flatMap fun x => [x, x]) ∧
    ¬ Agrees.{u} onlyOnce ∧
    Agrees.{u} (fun _ l => l.tail) ∧
    Agrees.{u} (fun _ l => if Odd l.length then l.reverse else l) ∧
    (∀ α : ∀ X : Type u, List X → List X,
      (∀ (X : Type u) (x y : X) (t : List X),
        (x = y → α X (x :: y :: t) = x :: y :: t) ∧ (x ≠ y → α X (x :: y :: t) = [])) →
      ¬ Agrees α) ∧
    (∀ (X Y : Type u) (f : X → Y) (x y : X), x ≠ y → f x = f y →
      (onlyOnce X [x, y]).map f = [f x, f x] ∧ onlyOnce Y ([x, y].map f) = []) ∧
    (∀ p : ℕ → List ℕ, Agrees.{u} fun _ l => (p l.length).filterMap fun i => l[i]?) ∧
    ∀ α : ∀ X : Type u, List X → List X, Agrees α ↔ IsNaturalRule lists lists α := by
  have once : ∀ (X Y : Type u) (f : X → Y) (x y : X), x ≠ y → f x = f y →
      (onlyOnce X [x, y]).map f = [f x, f x] ∧ onlyOnce Y ([x, y].map f) = [] := by
    intro X Y f x y h hf
    constructor
    · simp [onlyOnce, h, h.symm, hf]
    · simp [onlyOnce, hf]
  have ne : (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩ := fun h => by simpa using congrArg ULift.down h
  refine ⟨?_, ?_, ?_, ?_, ?_, once, ?_, fun α => (lists_iff α).symm⟩
  · intro X Y f l
    simp [List.map_flatMap, List.flatMap_map]
  · intro h
    have := h (ULift Bool) (ULift Bool) (fun _ => ⟨true⟩) [⟨true⟩, ⟨false⟩]
    obtain ⟨h1, h2⟩ := once (ULift Bool) (ULift Bool) (fun _ => ⟨true⟩) ⟨true⟩ ⟨false⟩ ne rfl
    rw [h1, h2] at this
    simp at this
  · intro X Y f l
    exact List.map_tail
  · intro X Y f l
    simp only [List.length_map]
    split_ifs
    · exact List.map_reverse
    · rfl
  · intro α hα h
    have := h (ULift Bool) (ULift Bool) (fun _ => ⟨true⟩) [⟨true⟩, ⟨false⟩]
    rw [(hα _ _ _ _).2 ne, List.map_cons, List.map_cons, (hα _ _ _ _).1 rfl] at this
    simp at this
  · intro p X Y f l
    simp [List.map_filterMap]

/-- `m` is the smallest number of the list `l`. -/
def IsSmallest (l : List ℤ) (m : ℤ) : Prop := m ∈ l ∧ ∀ x ∈ l, m ≤ x

/-- `f` of the smallest number of a list is always the smallest of the numbers `f(x)`. -/
def KeepsSmallest (f : ℤ → ℤ) : Prop :=
  ∀ (l : List ℤ) (m : ℤ), IsSmallest l m → IsSmallest (l.map f) (f m)

/-- Drill `cat.bidual.transformation/smallest-item`: of the four kinds of maps only the third keeps
the smallest number for every map of the kind. The map `x ↦ -x` is one to one, reverses the order,
does not keep the smallest number, and turns the smallest number of a list into the largest and the
largest into the smallest. -/
theorem smallest_item :
    ¬ (∀ f : ℤ → ℤ, KeepsSmallest f) ∧
    ¬ (∀ f : ℤ → ℤ, (∀ x y, x ≠ y → f x ≠ f y) → KeepsSmallest f) ∧
    (∀ f : ℤ → ℤ, (∀ x y, x ≤ y → f x ≤ f y) → KeepsSmallest f) ∧
    ¬ (∀ f : ℤ → ℤ, (∀ x y, x ≤ y → f y ≤ f x) → KeepsSmallest f) ∧
    (∀ l : List ℤ, l ≠ [] → ∃! m, IsSmallest l m) ∧
    ∀ (l : List ℤ) (m : ℤ),
      (IsSmallest l m → -m ∈ l.map (- ·) ∧ ∀ x ∈ l.map (- ·), x ≤ -m) ∧
      ((m ∈ l ∧ ∀ x ∈ l, x ≤ m) → IsSmallest (l.map (- ·)) (-m)) := by
  have no : ¬ KeepsSmallest (- ·) := by
    intro h
    have := (h [0, 1] 0 (by simp [IsSmallest])).2 (-1) (by simp)
    simp at this
  refine ⟨fun h => no (h _), fun h => no (h _ (by simp)), ?_, fun h => no (h _ (by simp)), ?_, ?_⟩
  · rintro f hf l m ⟨hm, h⟩
    refine ⟨List.mem_map_of_mem hm, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hf _ _ (h x hx)
  · intro l hl
    obtain ⟨m, hm, h⟩ := l.toFinset.exists_min_image id (by simpa using hl)
    refine ⟨m, ⟨by simpa using hm, fun x hx => h x (by simpa using hx)⟩, ?_⟩
    rintro k ⟨hk, h'⟩
    exact le_antisymm (h' m (by simpa using hm)) (h k (by simpa using hk))
  · intro l m
    constructor
    · rintro ⟨hm, h⟩
      refine ⟨List.mem_map_of_mem hm, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact neg_le_neg (h x hx)
    · rintro ⟨hm, h⟩
      refine ⟨List.mem_map_of_mem hm, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact neg_le_neg (h x hx)

open Classical in
/-- The answer for `x` is `x` if `x` commutes with every element of `G`, and `1` otherwise. -/
noncomputable def centreOrNothing (G : Type*) [Group G] (x : G) : G :=
  if ∀ g : G, g * x = x * g then x else 1

/-- The subgroup of the permutations of three things that consists of the identity and one
exchange. -/
def pair : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {g | g = 1 ∨ g = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro _ (rfl | rfl) <;> simp

/-- Drill `cat.bidual.transformation/centre-or-nothing`: no. The second part is the counterexample of
the explanation. -/
theorem centre_or_nothing :
    ¬ (∀ (G H : Type) [Group G] [Group H] (f : G →* H) (x : G),
      f (centreOrNothing G x) = centreOrNothing H (f x)) ∧
    ∃ x : pair, (x : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 ∧ centreOrNothing pair x = x ∧
      (∃ g : Equiv.Perm (Fin 3), g * pair.subtype x ≠ pair.subtype x * g) ∧
      centreOrNothing (Equiv.Perm (Fin 3)) (pair.subtype x) = 1 ∧
      pair.subtype (centreOrNothing pair x) ≠ 1 := by
  let x : pair := ⟨Equiv.swap 0 1, Or.inr rfl⟩
  have h1 : centreOrNothing pair x = x := by
    refine ite_eq_left ?_
    rintro ⟨g, rfl | rfl⟩ <;> ext <;> simp [x]
  have hg : ∃ g : Equiv.Perm (Fin 3), g * pair.subtype x ≠ pair.subtype x * g :=
    ⟨Equiv.swap 1 2, by change Equiv.swap 1 2 * Equiv.swap 0 1 ≠ Equiv.swap 0 1 * Equiv.swap 1 2; decide⟩
  have h2 : centreOrNothing (Equiv.Perm (Fin 3)) (pair.subtype x) = 1 :=
    ite_eq_right (fun h => hg.elim fun g k => k (h g))
  have h3 : pair.subtype (centreOrNothing pair x) ≠ 1 := by
    rw [h1]
    change Equiv.swap (0 : Fin 3) 1 ≠ 1
    decide
  exact ⟨fun h => h3 ((h _ _ pair.subtype x).trans h2), x, rfl, h1, hg, h2, h3⟩

/-! ### Use the square -/

/-- Drill `cat.bidual.transformation/one-value`: the rule names 3, 5 and 1. It names the second
element of every pair in every set, and the rule that does so is of the kind described. -/
theorem one_value :
    (∀ α : ∀ X : Type, X → X → X,
      (∀ (X Y : Type) (f : X → Y) (x y : X), α Y (f x) (f y) = f (α X x y)) →
      α {k : ℤ // k = 1 ∨ k = 2} ⟨1, Or.inl rfl⟩ ⟨2, Or.inr rfl⟩ = ⟨2, Or.inr rfl⟩ →
      (α ℤ 7 3 = 3 ∧ α ℤ 5 5 = 5 ∧ α ℤ 2 1 = 1) ∧ ∀ (X : Type) (x y : X), α X x y = y) ∧
    ∃ α : ∀ X : Type, X → X → X,
      (∀ (X Y : Type) (f : X → Y) (x y : X), α Y (f x) (f y) = f (α X x y)) ∧
      α {k : ℤ // k = 1 ∨ k = 2} ⟨1, Or.inl rfl⟩ ⟨2, Or.inr rfl⟩ = ⟨2, Or.inr rfl⟩ := by
  refine ⟨fun α h h2 => ?_, fun _ _ y => y, fun _ _ _ _ _ => rfl, rfl⟩
  have key : ∀ (X : Type) (x y : X), α X x y = y := by
    intro X x y
    have := h {k : ℤ // k = 1 ∨ k = 2} X (fun k => if k.1 = 1 then x else y)
      ⟨1, Or.inl rfl⟩ ⟨2, Or.inr rfl⟩
    rw [h2] at this
    simpa using this
  exact ⟨⟨key _ _ _, key _ _ _, key _ _ _⟩, key⟩

/-- Drill `cat.bidual.transformation/count-the-rules`: there are 9, 8, 2 and 0 rules, and `n ^ m` in
general. The last part is the reason for the 0: in the empty set there is nothing to name. -/
theorem count_the_rules :
    Nat.card (PlaceRule.{u} 3 2) = 9 ∧ Nat.card (PlaceRule.{u} 2 3) = 8 ∧
    Nat.card (PlaceRule.{u} 2 1) = 2 ∧ Nat.card (PlaceRule.{u} 0 1) = 0 ∧
    (∀ n m : ℕ, Nat.card (PlaceRule.{u} n m) = n ^ m) ∧
    (Nonempty (Fin 0 → PEmpty.{u + 1}) ∧ IsEmpty (Fin 1 → PEmpty.{u + 1})) :=
  ⟨(places 3 2).2, (places 2 3).2, (places 2 1).2, (places 0 1).2, fun n m => (places n m).2,
    ⟨Fin.elim0⟩, ⟨fun x => (x 0).elim⟩⟩

/-- Drill `cat.bidual.transformation/reduce-first`: both remainders are 0, and so 10 divides the
determinant. The other parts are the two reduced matrices and their determinants. -/
theorem reduce_first :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![1003, 502; 251, 1004]
    M.det % 5 = 0 ∧ M.det % 2 = 0 ∧ 10 ∣ M.det ∧
    ((M.map fun a => (a : ZMod 5)) = !![3, 2; 1, 4] ∧
      (3 * 4 - 2 * 1 : ℤ) = 10 ∧ (!![3, 2; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 0) ∧
    ((M.map fun a => (a : ZMod 2)) = !![1, 0; 1, 0] ∧
      (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0) ∧
    ∀ k : ℕ, ((M.det : ℤ) : ZMod k) = (M.map fun a => (a : ZMod k)).det := by
  intro M
  have hM : M.det = 881010 := by
    simp only [M, Matrix.det_fin_two_of]
    norm_num
  refine ⟨by rw [hM]; rfl, by rw [hM]; rfl, by rw [hM]; exact ⟨88101, rfl⟩, ⟨?_, by norm_num, ?_⟩,
    ⟨?_, ?_⟩, fun k => RingHom.map_det (Int.castRingHom (ZMod k)) M⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> rfl
  · rw [Matrix.det_fin_two_of]
    rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> rfl
  · rw [Matrix.det_fin_two_of]
    rfl

/-- Drill `cat.bidual.transformation/undo-each`: yes. If every `α_X` is a bijection, there are inverse
maps `β_X`, and they form a natural transformation. -/
theorem undo_each {C : Type*} [Category C] (F G : C ⥤ Type w) (α : ∀ X, F.obj X → G.obj X)
    (hα : IsNaturalRule F G α) (hb : ∀ X, Function.Bijective (α X)) :
    (∃ β : ∀ X, G.obj X → F.obj X,
      ∀ X, Function.LeftInverse (β X) (α X) ∧ Function.RightInverse (β X) (α X)) ∧
    ∀ β : ∀ X, G.obj X → F.obj X,
      (∀ X, Function.LeftInverse (β X) (α X) ∧ Function.RightInverse (β X) (α X)) →
      IsNaturalRule G F β := by
  refine ⟨⟨fun X => (Equiv.ofBijective _ (hb X)).symm, fun X =>
    ⟨(Equiv.ofBijective _ (hb X)).left_inv, (Equiv.ofBijective _ (hb X)).right_inv⟩⟩, ?_⟩
  intro β hβ
  rw [isNaturalRule_iff] at *
  intro X Y f y
  apply (hb Y).1
  rw [← hα, (hβ X).2, (hβ Y).2]

/-! ### What does renaming change? -/

/-- Drill `cat.bidual.transformation/unchanged`: 6 orders, 6 permutations, 1 permutation that no
bijection changes, namely the identity, and no such order. The other parts: renaming a permutation is
`f ∘ s ∘ f⁻¹`; it leaves `s` as it is exactly if `f` commutes with `s`; an order is changed by every
`f` except the identity. -/
theorem unchanged (X : Type u) (hX : Nat.card X = 3) :
    Nat.card (Orders X) = 6 ∧
    Nat.card (Equiv.Perm X) = 6 ∧
    Nat.card {s : Equiv.Perm X // ∀ f : X ≃ X, renamePerm f s = s} = 1 ∧
    Nat.card {l : Orders X // ∀ f : X ≃ X, renameOrder f l = l} = 0 ∧
    (∀ s : Equiv.Perm X, (∀ f : X ≃ X, renamePerm f s = s) ↔ s = 1) ∧
    (∀ (f s : Equiv.Perm X), renamePerm f s = f * s * f⁻¹ ∧
      (renamePerm f s = s ↔ f * s = s * f)) ∧
    ∀ (f : Equiv.Perm X) (l : Orders X), renameOrder f l = l ↔ f = 1 := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have e : X ≃ Fin 3 := (Finite.equivFin X).trans (finCongr hX)
  have small : ∀ s : Equiv.Perm (Fin 3),
      (∀ f : Equiv.Perm (Fin 3), (f.symm.trans s).trans f = s) → s = 1 := by decide
  have fixed : ∀ s : Equiv.Perm X, (∀ f : X ≃ X, renamePerm f s = s) ↔ s = 1 := by
    intro s
    constructor
    · intro h
      have h' := small ((e.symm.trans s).trans e) fun f => Equiv.ext fun i => by
        have := Equiv.congr_fun (h ((e.trans f).trans e.symm)) (e.symm i)
        simp only [renamePerm, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply, Equiv.symm_apply_eq] at this ⊢
        exact this
      refine Equiv.ext fun x => e.injective ?_
      simpa using Equiv.congr_fun h' (e x)
    · rintro rfl f
      exact Equiv.ext fun x => by simp [renamePerm]
  have order : ∀ (f : Equiv.Perm X) (l : Orders X), renameOrder f l = l ↔ f = 1 := by
    intro f l
    refine ⟨fun h => by_contra fun hf => renameOrder_ne f hf l h, ?_⟩
    rintro rfl
    exact Subtype.ext (List.map_id l.1)
  refine ⟨by rw [card_orders, hX]; rfl, by rw [card_perm, hX]; rfl, ?_, ?_, fixed,
    fun f s => ⟨rfl, ?_⟩, order⟩
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun s t => Subtype.ext (((fixed _).1 s.2).trans ((fixed _).1 t.2).symm)⟩,
      ⟨1, (fixed 1).2 rfl⟩⟩
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun l => ?_⟩
    have h := (order (Equiv.swap (e.symm 0) (e.symm 1)) l.1).1 (l.2 _)
    have := Equiv.swap_eq_one_iff.1 h
    simp at this
  · change f * s * f⁻¹ = s ↔ _
    exact mul_inv_eq_iff_eq_mul

/-- Drill `cat.bidual.transformation/faulty-matching`. The first two lines are right: orders can be
chosen, and `s ↦ s(x_1), …, s(x_n)` is then a bijection. The third line does not follow: whatever
orders were chosen, some bijection does not carry matched pairs to matched pairs. More exactly, `f`
does so (for one `s`, or for all) only if it carries the chosen order to the chosen order. The last
parts say that no other matching helps, and why. -/
theorem faulty_matching :
    Nonempty (∀ (X : Type u) [Finite X], Orders X) ∧
    ∀ o : ∀ (X : Type u) [Finite X], Orders X,
      (∀ (X : Type u) [Finite X],
        Function.Bijective fun s : Equiv.Perm X => renameOrder s (o X)) ∧
      ¬ (∀ (X Y : Type u) [Finite X] [Finite Y] (f : X ≃ Y) (s : Equiv.Perm X),
        renameOrder f (renameOrder s (o X)) = renameOrder (renamePerm f s) (o Y)) ∧
      (∀ (X Y : Type u) [Finite X] [Finite Y] (f : X ≃ Y) (s : Equiv.Perm X),
        renameOrder f (renameOrder s (o X)) = renameOrder (renamePerm f s) (o Y) ↔
          renameOrder f (o X) = o Y) ∧
      (¬ ∃ α : ∀ (X : Type u) [Finite X], Equiv.Perm X ≃ Orders X,
        ∀ (X Y : Type u) [Finite X] [Finite Y] (f : X ≃ Y) (s : Equiv.Perm X),
          renameOrder f (α X s) = α Y (renamePerm f s)) ∧
      renamePerm (Equiv.swap (0 : Fin 2) 1) 1 = 1 ∧
      ∀ l : Orders (Fin 2), renameOrder (Equiv.swap 0 1) l ≠ l := by
  refine ⟨⟨fun X _ => (exists_order X).some⟩, fun o => ⟨fun X _ => matching_bijective _, ?_, ?_, ?_,
    orders.{0}.2.2.2.1.1 1, orders.{0}.2.2.2.1.2⟩⟩
  · intro h
    exact orders.{u}.2.2.2.2 ⟨fun X _ s => renameOrder s (o X), h⟩
  · intro X Y _ _ f s
    have comp : renameOrder f (renameOrder s (o X))
        = renameOrder (renamePerm f s) (renameOrder f (o X)) := by
      refine Subtype.ext ?_
      simp only [renameOrder, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp [renamePerm]
    rw [comp]
    constructor
    · intro h
      refine Subtype.ext ((renamePerm f s).injective.list_map ?_)
      exact congrArg Subtype.val h
    · intro h
      rw [h]
  · rintro ⟨α, h⟩
    exact orders.{u}.2.2.2.2 ⟨fun X _ s => α X s, h⟩

end Arche.Drills.Items.NaturalRules
