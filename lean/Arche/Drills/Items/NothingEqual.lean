import Arche.Developments.NothingEqual.Claim1
import Arche.Lessons.First.W2Laws.NormalForms
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

set_option autoImplicit false

namespace Arche.Drills.Items.NothingEqual

/-!
Certificates for the drills of
`library/drills/dev.alg.laws.free-unique.nothing-equal-without-reason.yaml`.

A group written with addition is an `AddCommGroup`, and `F →+ A` are its homomorphisms. A
homomorphism from a group written with addition to one written with multiplication is Mathlib's
`Multiplicative F →* S`; there `.ofAdd x` is the element `x`.
-/

open Arche.Developments.NothingEqual.Claim1
open Arche.Lessons.First.W2Laws.NormalForms (commMonoid_two monoid_one)

universe u

/-! ### Can they be sent anywhere? -/

/-- The abelian group `F` is free on the chosen elements `c 0, …, c (n - 1)`: for each choice of
values in any abelian group there is exactly one homomorphism with these values. -/
def FreeOn {F : Type} [AddCommGroup F] {n : ℕ} (c : Fin n → F) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (a : Fin n → A), ∃! f : F →+ A, ∀ i, f (c i) = a i

/-- `ℤ` is free on `e` if `e * e = 1`, that is, on `1` and on `-1`. -/
theorem freeOn_unit (e : ℤ) (he : e * e = 1) : FreeOn.{u} ![e] := by
  intro A _ a
  refine ⟨zmultiplesHom A (e • a 0), ?_, fun g hg => ?_⟩
  · intro i
    obtain rfl := Subsingleton.elim i 0
    simp [smul_smul, he]
  · have h : g e = a 0 := hg 0
    refine AddMonoidHom.ext_int ?_
    rw [← h, ← map_zsmul, smul_eq_mul, he]
    simp

/-- The homomorphism `(x, y) ↦ (x - y) g + y h`. -/
def onPairs {A : Type u} [AddCommGroup A] (g h : A) : ℤ × ℤ →+ A where
  toFun p := (p.1 - p.2) • g + p.2 • h
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, sub_smul, add_smul]; abel

/-- It is the only one with `(1, 0) ↦ g` and `(1, 1) ↦ h`. -/
theorem onPairs_unique {A : Type u} [AddCommGroup A] (f : ℤ × ℤ →+ A) :
    f = onPairs (f (1, 0)) (f (1, 1)) := by
  ext p
  change f p = (p.1 - p.2) • f (1, 0) + p.2 • f (1, 1)
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  exact congrArg f (by ext <;> simp)

/-- Drill `dev.alg.laws.free-unique.nothing-equal-without-reason/which-are-free`. Options 0, 2 and 3 are
free on the chosen elements, for values in abelian groups of any size; options 1, 4 and 5 are not,
already for values in `ℤ`. The reasons are those of the explanation. -/
theorem which_are_free :
    (FreeOn.{u} ![(1 : ℤ)] ∧ ¬ FreeOn.{0} ![(2 : ℤ)] ∧ FreeOn.{u} ![(-1 : ℤ)] ∧
      FreeOn.{u} ![((1, 0) : ℤ × ℤ), (1, 1)] ∧ ¬ FreeOn.{0} ![(1 : ℤ), 2] ∧
      ¬ FreeOn.{0} ![(1 : ℚ)]) ∧
    -- if `2` went to `1`, then `1` would go to a half, which is not in `ℤ`
    ((∀ f : ℤ →+ ℤ, 2 * f 1 = f 2) ∧ ¬ ∃ f : ℤ →+ ℤ, f 2 = 1) ∧
    -- for the pairs: the homomorphism `(x, y) ↦ (x - y) g + y h`, and there is no other choice
    (∀ (A : Type u) [AddCommGroup A] (g h : A),
      ∃ f : ℤ × ℤ →+ A, (∀ x y, f (x, y) = (x - y) • g + y • h) ∧ f (1, 0) = g ∧ f (1, 1) = h ∧
        ∀ f' : ℤ × ℤ →+ A, f' (1, 0) = g → f' (1, 1) = h → f' = f) ∧
    -- the value of `2` is twice the value of `1`
    (∀ (A : Type u) [AddCommGroup A] (f : ℤ →+ A), f 2 = f 1 + f 1) ∧
    -- `1` in `ℚ` cannot go to `1` in `ℤ`, for the value of a half would be a half
    ((∀ f : ℚ →+ ℤ, 2 * f (1 / 2) = f 1) ∧ ¬ ∃ f : ℚ →+ ℤ, f 1 = 1) := by
  have two : ∀ (A : Type u) [AddCommGroup A] (f : ℤ →+ A), f 2 = f 1 + f 1 := fun A _ f => by
    rw [← map_add]; rfl
  have twoZ : ∀ f : ℤ →+ ℤ, 2 * f 1 = f 2 := fun f => by
    rw [two_mul, ← map_add]; rfl
  have half : ∀ f : ℚ →+ ℤ, 2 * f (1 / 2) = f 1 := fun f => by
    rw [two_mul, ← map_add]; norm_num
  have no2 : ¬ ∃ f : ℤ →+ ℤ, f 2 = 1 := by
    rintro ⟨f, hf⟩; have := twoZ f; omega
  have noQ : ¬ ∃ f : ℚ →+ ℤ, f 1 = 1 := by
    rintro ⟨f, hf⟩; have := half f; omega
  have pairs : ∀ (A : Type u) [AddCommGroup A] (g h : A),
      onPairs g h (1, 0) = g ∧ onPairs g h (1, 1) = h := fun A _ g h => by simp [onPairs]
  refine ⟨⟨freeOn_unit 1 rfl, fun h => ?_, freeOn_unit (-1) rfl, fun A _ a => ?_, fun h => ?_,
    fun h => ?_⟩, ⟨twoZ, no2⟩, fun A _ g h => ?_, two, half, noQ⟩
  · obtain ⟨f, hf, -⟩ := h ℤ ![1]
    exact no2 ⟨f, hf 0⟩
  · refine ⟨onPairs (a 0) (a 1), Fin.forall_fin_two.2 (pairs A _ _), fun f hf => ?_⟩
    rw [← hf 0, ← hf 1]
    exact onPairs_unique f
  · obtain ⟨f, hf, -⟩ := h ℤ ![0, 1]
    have h1 : f 1 = 0 := hf 0
    have h2 : f 2 = 1 := hf 1
    have := twoZ f
    omega
  · obtain ⟨f, hf, -⟩ := h ℤ ![1]
    exact noQ ⟨f, hf 0⟩
  · refine ⟨onPairs g h, fun _ _ => rfl, (pairs A g h).1, (pairs A g h).2, ?_⟩
    rintro f rfl rfl
    exact onPairs_unique f

/-- The element `1` of the remainders modulo `n` can be sent to `g` exactly if `g ^ n = e`. -/
theorem exists_hom_iff {G : Type*} [Group G] (n : ℕ) [NeZero n] (g : G) :
    (∃ f : Multiplicative (ZMod n) →* G, f (.ofAdd 1) = g) ↔ g ^ n = 1 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  · intro h
    refine ⟨⟨⟨fun x => g ^ x.toAdd.val, by simp⟩, fun x y => ?_⟩, ?_⟩
    · change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
      rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h]
    · change g ^ (1 : ZMod n).val = g
      rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ h, pow_one]

/-- Drill `dev.alg.laws.free-unique.nothing-equal-without-reason/what-has-been-promised`. The numbers
are 4, 3, 6, 6. -/
theorem what_has_been_promised :
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      {g : Equiv.Perm (Fin 3) |
        ∃ f : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3), f (.ofAdd 1) = g}.ncard = 4 ∧
      {g : Equiv.Perm (Fin 3) |
        ∃ f : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3), f (.ofAdd 1) = g}.ncard = 3 ∧
      {g : Equiv.Perm (Fin 3) |
        ∃ f : Multiplicative (ZMod 6) →* Equiv.Perm (Fin 3), f (.ofAdd 1) = g}.ncard = 6 ∧
      {g : Equiv.Perm (Fin 3) |
        ∃ f : Multiplicative ℤ →* Equiv.Perm (Fin 3), f (.ofAdd 1) = g}.ncard = 6) ∧
    -- the value `g` must satisfy `g ^ n = e`, and each such `g` will do, in every group
    (∀ (G : Type u) [Group G] (n : ℕ) [NeZero n] (g : G),
      (∃ f : Multiplicative (ZMod n) →* G, f (.ofAdd 1) = g) ↔ g ^ n = 1) ∧
    -- the identity, three permutations that exchange two things and two that move all three;
    -- `g² = e` holds for the first and the second kind, `g³ = e` for the first and the third
    ((Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g.supportFinset.card = 2).card = 3 ∧
      (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g.supportFinset.card = 3).card = 2 ∧
      (∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 ↔ g = 1 ∨ g.supportFinset.card = 2) ∧
      (∀ g : Equiv.Perm (Fin 3), g ^ 3 = 1 ↔ g = 1 ∨ g.supportFinset.card = 3) ∧
      ∀ g : Equiv.Perm (Fin 3), g ^ 6 = 1) ∧
    -- in `ℤ` the element `1` can go to every element of every group
    (∀ (G : Type u) [Group G] (g : G), ∃ f : Multiplicative ℤ →* G, f (.ofAdd 1) = g) ∧
    -- in the remainders modulo 6 it cannot: it cannot go to `1` in `ℤ`
    ¬ ∃ f : Multiplicative (ZMod 6) →* Multiplicative ℤ, f (.ofAdd 1) = .ofAdd 1 := by
  have six : ∀ g : Equiv.Perm (Fin 3), g ^ 6 = 1 := by decide
  have card6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨card6, ?_, ?_, ?_, ?_⟩, fun G _ n _ g => exists_hom_iff n g,
    ⟨by decide, by decide, by decide, by decide, six⟩,
    fun G _ g => ⟨zpowersHom G g, by simp⟩, ?_⟩
  · simp only [exists_hom_iff]
    rw [Set.ncard_eq_toFinset_card']; decide
  · simp only [exists_hom_iff]
    rw [Set.ncard_eq_toFinset_card']; decide
  · simp only [exists_hom_iff, six, Set.ofPred_true, Set.ncard_univ, card6]
  · have : {g : Equiv.Perm (Fin 3) |
        ∃ f : Multiplicative ℤ →* Equiv.Perm (Fin 3), f (.ofAdd 1) = g} = Set.univ :=
      Set.eq_univ_of_forall fun g => ⟨zpowersHom _ g, by simp⟩
    rw [this, Set.ncard_univ, card6]
  · rw [exists_hom_iff]; decide

/-! ### What is left? -/

/-- The words with four letters, as a finite list of possibilities. -/
def four : Finset (List (Fin 2)) :=
  Finset.univ.image fun p : Fin 2 × Fin 2 × Fin 2 × Fin 2 => [p.1, p.2.1, p.2.2.1, p.2.2.2]

theorem four_eq : {w : List (Fin 2) | w.length = 4} = ↑four := by
  ext w
  match w with
  | [] => simp [four]
  | [x] => simp [four]
  | [x, y] => simp [four]
  | [x, y, z] => simp [four]
  | [x, y, z, t] => simp [four]
  | x :: y :: z :: t :: s :: l => simp [four]

/-- Drill `dev.alg.laws.free-unique.nothing-equal-without-reason/words-with-four-letters`, with
`a = 0` and `b = 1`. The numbers are 16, 5, 3. -/
theorem words_with_four_letters :
    -- the words themselves; up to the order; by the set of the letters
    ({w : List (Fin 2) | w.length = 4}.ncard = 16 ∧
      (List.count 0 '' {w : List (Fin 2) | w.length = 4}).ncard = 5 ∧
      (List.toFinset '' {w : List (Fin 2) | w.length = 4}).ncard = 3) ∧
    -- among these words the number of times that `a` occurs decides whether they differ only in the
    -- order, which is what all commutative monoids make equal
    (∀ v w : List (Fin 2), v.length = 4 → w.length = 4 →
      ((v.count 0 = w.count 0 ↔ v.Perm w) ∧
        (v.Perm w ↔ ∀ (M : Type) [CommMonoid M] (a : Fin 2 → M),
          (v.map a).prod = (w.map a).prod))) ∧
    -- and the set of the letters decides what all semilattices make equal
    (∀ (x y : Fin 2) (l m : List (Fin 2)), (x :: l).toFinset = (y :: m).toFinset ↔
      ∀ (M : Type) [CommSemigroup M], (∀ m : M, m * m = m) →
        ∀ a : Fin 2 → M, value a x l = value a y m) ∧
    -- what is left: the numbers 0 to 4, and only `a`, only `b`, or both
    List.count 0 '' {w : List (Fin 2) | w.length = 4} = {0, 1, 2, 3, 4} ∧
    List.toFinset '' {w : List (Fin 2) | w.length = 4} = {{0}, {1}, {0, 1}} := by
  have len : ∀ w : List (Fin 2), w.length = w.count 0 + w.count 1 := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih => fin_cases x <;> simp [ih] <;> omega
  refine ⟨⟨?_, ?_, ?_⟩, fun v w hv hw => ⟨?_, perm_iff_commMonoids v w⟩,
    letters_iff_semilattices, ?_, ?_⟩
  · rw [four_eq, Set.ncard_coe_finset]; decide
  · rw [four_eq, ← Finset.coe_image, Set.ncard_coe_finset]; decide
  · rw [four_eq, ← Finset.coe_image, Set.ncard_coe_finset]; decide
  · rw [← counts_eq_iff, counts, counts, Prod.mk_inj]
    have h1 := len v
    have h2 := len w
    omega
  · rw [four_eq, ← Finset.coe_image,
      show four.image (List.count 0) = {0, 1, 2, 3, 4} by decide]
    simp
  · rw [four_eq, ← Finset.coe_image,
      show four.image List.toFinset = {{0}, {1}, {0, 1}} by decide]
    simp

section threeLetters

/-- The commutative monoid `F` is free on `i 0, i 1, i 2` among the commutative monoids with the
further law `L`. -/
structure FreeWith (L : ∀ (M : Type) [CommMonoid M], Prop) (F : Type) [CommMonoid F]
    (i : Fin 3 → F) : Prop where
  law : L F
  extend : ∀ (M : Type) [CommMonoid M], L M → ∀ a : Fin 3 → M, ∃! f : F →* M, ∀ k, f (i k) = a k

/-- There and back: two free ones are isomorphic, with generators going to generators. -/
theorem FreeWith.iso {L : ∀ (M : Type) [CommMonoid M], Prop} {F G : Type} [CommMonoid F]
    [CommMonoid G] {i : Fin 3 → F} {j : Fin 3 → G} (hF : FreeWith L F i) (hG : FreeWith L G j) :
    ∃ h : F →* G, Function.Bijective h ∧ ∀ k, h (i k) = j k := by
  obtain ⟨h, hh, -⟩ := hF.extend G hG.law j
  obtain ⟨h', hh', -⟩ := hG.extend F hF.law i
  have e : h'.comp h = MonoidHom.id F :=
    (hF.extend F hF.law i).unique (fun k => by simp [hh, hh']) fun _ => rfl
  have e' : h.comp h' = MonoidHom.id G :=
    (hG.extend G hG.law j).unique (fun k => by simp [hh, hh']) fun _ => rfl
  exact ⟨h, Function.bijective_iff_has_inverse.2
    ⟨h', fun x => DFunLike.congr_fun e x, fun x => DFunLike.congr_fun e' x⟩, hh⟩

/-- Size and normal form pass from one free algebra to every other. The element with the letters
occurring `e 0, e 1, e 2` times is `∏ k, i k ^ e k`. -/
theorem FreeWith.transfer {L : ∀ (M : Type) [CommMonoid M], Prop} {G : Type} [CommMonoid G]
    {j : Fin 3 → G} (hG : FreeWith L G j) {n : ℕ} (card : Nat.card G = n)
    (all : ∀ z : G, ∃ e : Fin 3 → ℕ, z = ∏ k, j k ^ e k)
    {R : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop}
    (same : ∀ e e' : Fin 3 → ℕ, ∏ k, j k ^ e k = ∏ k, j k ^ e' k ↔ R e e')
    (F : Type) [CommMonoid F] (i : Fin 3 → F) (hF : FreeWith L F i) :
    Nat.card F = n ∧ (∀ z : F, ∃ e : Fin 3 → ℕ, z = ∏ k, i k ^ e k) ∧
      ∀ e e' : Fin 3 → ℕ, ∏ k, i k ^ e k = ∏ k, i k ^ e' k ↔ R e e' := by
  obtain ⟨h, bij, hh⟩ := hF.iso hG
  have value : ∀ e : Fin 3 → ℕ, h (∏ k, i k ^ e k) = ∏ k, j k ^ e k := fun e => by
    simp only [map_prod, map_pow, hh]
  refine ⟨(Nat.card_congr (Equiv.ofBijective h bij)).trans card, fun z => ?_, fun e e' => ?_⟩
  · obtain ⟨e, he⟩ := all (h z)
    exact ⟨e, bij.1 (he.trans (value e).symm)⟩
  · rw [← same, ← value, ← value, bij.1.eq_iff]

/-- The subsets of the three letters. The operation is the union, the neutral element the empty
set. -/
def Subsets : Type := Finset (Fin 3)

instance : DecidableEq Subsets := inferInstanceAs (DecidableEq (Finset (Fin 3)))
instance : Fintype Subsets := inferInstanceAs (Fintype (Finset (Fin 3)))

/-- The set itself. -/
def Subsets.set (S : Subsets) : Finset (Fin 3) := S

instance : CommMonoid Subsets where
  mul S T := (S.set ∪ T.set : Finset (Fin 3))
  mul_assoc := Finset.union_assoc
  mul_comm := Finset.union_comm
  one := (∅ : Finset (Fin 3))
  one_mul := Finset.empty_union
  mul_one := Finset.union_empty

/-- The set with the one letter `k`. -/
def single (k : Fin 3) : Subsets := ({k} : Finset (Fin 3))

theorem subsets_letters : ∀ S : Subsets,
    S = ∏ k, single k ^ (if k ∈ S.set then 1 else 0) := by decide

/-- The subsets with the union are free for the law `xx = x`. -/
theorem free_subsets : FreeWith (fun M _ => ∀ x : M, x * x = x) Subsets single := by
  refine ⟨by decide, fun M _ idem a => ?_⟩
  refine ⟨⟨⟨fun S => ∏ k, if k ∈ S.set then a k else 1, ?_⟩, fun S T => ?_⟩,
    fun k => ?_, fun g hg => ?_⟩
  · exact Finset.prod_eq_one fun k _ => ite_eq_right (Finset.notMem_empty k)
  · change (∏ k, if k ∈ S.set ∪ T.set then a k else 1) =
      (∏ k, if k ∈ S.set then a k else 1) *
        ∏ k, if k ∈ T.set then a k else 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hS : k ∈ S.set <;> by_cases hT : k ∈ T.set <;>
      simp [hS, hT, idem]
  · change (∏ l, if l ∈ ({k} : Finset (Fin 3)) then a l else 1) = a k
    simp
  · refine MonoidHom.ext fun S => ?_
    change g S = ∏ k, if k ∈ S.set then a k else 1
    conv_lhs => rw [subsets_letters S]
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, hg]
    split_ifs <;> simp

/-- In the subsets one only sees whether a letter occurs. -/
theorem subsets_same (e e' : Fin 3 → ℕ) :
    ∏ k, single k ^ e k = ∏ k, single k ^ e' k ↔ ∀ k, e k = 0 ↔ e' k = 0 := by
  have power : ∀ (k : Fin 3) (m : ℕ), single k ^ m = if m = 0 then 1 else single k := by
    intro k m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, ih]
      have : single k * single k = single k := free_subsets.law _
      split_ifs <;> simp_all
  have key : ∀ p q : Fin 3 → Bool,
      (∏ k, if p k = true then 1 else single k) = (∏ k, if q k = true then 1 else single k) ↔
        ∀ k, p k = true ↔ q k = true := by decide
  simp only [power]
  simpa using key (fun k => decide (e k = 0)) fun k => decide (e' k = 0)

/-- The triples of remainders modulo `n`. -/
abbrev Triples (n : ℕ) : Type := Fin 3 → Multiplicative (ZMod n)

/-- The triple with `1` in the place `k` and `0` in the others. -/
def unit (n : ℕ) (k : Fin 3) : Triples n := Pi.mulSingle k (.ofAdd 1)

/-- With exponents `e` one gets the triple of the remainders of `e`. -/
theorem triples_value (n : ℕ) (e : Fin 3 → ℕ) :
    ∏ k, unit n k ^ e k = fun k => .ofAdd (e k : ZMod n) := by
  rw [← Finset.univ_prod_mulSingle fun k => Multiplicative.ofAdd (e k : ZMod n)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [unit, ← Pi.mulSingle_pow, ← ofAdd_nsmul, nsmul_one]

theorem triples_letters (n : ℕ) [NeZero n] (z : Triples n) :
    z = ∏ k, unit n k ^ (z k).toAdd.val := by
  rw [triples_value]
  funext k
  rw [ZMod.natCast_zmod_val]
  rfl

theorem triples_same (n : ℕ) (e e' : Fin 3 → ℕ) :
    ∏ k, unit n k ^ e k = ∏ k, unit n k ^ e' k ↔ ∀ k, e k % n = e' k % n := by
  rw [triples_value, triples_value, funext_iff]
  refine forall_congr' fun k => ?_
  rw [Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_natCast_iff]
  rfl

/-- The triples of remainders modulo `n` are free for the law `xⁿ = 1`. -/
theorem free_triples (n : ℕ) [NeZero n] :
    FreeWith (fun M _ => ∀ x : M, x ^ n = 1) (Triples n) (unit n) := by
  refine ⟨fun x => funext fun k => ?_, fun M _ law a => ?_⟩
  · change Multiplicative.ofAdd (n • (x k).toAdd) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  · refine ⟨⟨⟨fun z => ∏ k, a k ^ (z k).toAdd.val, by simp⟩, fun z z' => ?_⟩, fun k => ?_,
      fun g hg => ?_⟩
    · change ∏ k, a k ^ ((z k).toAdd + (z' k).toAdd).val =
        (∏ k, a k ^ (z k).toAdd.val) * ∏ k, a k ^ (z' k).toAdd.val
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (law _)]
    · change ∏ l, a l ^ (unit n k l).toAdd.val = a k
      rw [Finset.prod_eq_single k]
      · rw [unit, Pi.mulSingle_eq_same, toAdd_ofAdd, ZMod.val_one_eq_one_mod,
          ← pow_eq_pow_mod _ (law _), pow_one]
      · intro l _ hl
        rw [unit, Pi.mulSingle_eq_of_ne hl, toAdd_one, ZMod.val_zero, pow_zero]
      · simp
    · refine MonoidHom.ext fun z => ?_
      change g z = ∏ k, a k ^ (z k).toAdd.val
      conv_lhs => rw [triples_letters n z]
      simp only [map_prod, map_pow, hg]

/-- Drill `dev.alg.laws.free-unique.nothing-equal-without-reason/three-letters-and-a-law`. For each of
the three laws there is a free algebra on three letters, and every such algebra has 8, 8 and 27
elements. Each of its elements is given by the numbers of times `e 0, e 1, e 2` that the letters
occur, and two such expressions are equal exactly if the same letters occur, or if the numbers agree
modulo 2, or modulo 3. The subsets with the union and the triples of remainders are free ones. -/
theorem three_letters_and_a_law :
    (FreeWith (fun M _ => ∀ x : M, x * x = x) Subsets single ∧
      ∀ (F : Type) [CommMonoid F] (i : Fin 3 → F), FreeWith (fun M _ => ∀ x : M, x * x = x) F i →
        Nat.card F = 8 ∧ (∀ z : F, ∃ e : Fin 3 → ℕ, z = ∏ k, i k ^ e k) ∧
        ∀ e e' : Fin 3 → ℕ, ∏ k, i k ^ e k = ∏ k, i k ^ e' k ↔ ∀ k, e k = 0 ↔ e' k = 0) ∧
    (FreeWith (fun M _ => ∀ x : M, x * x = 1) (Triples 2) (unit 2) ∧
      ∀ (F : Type) [CommMonoid F] (i : Fin 3 → F), FreeWith (fun M _ => ∀ x : M, x * x = 1) F i →
        Nat.card F = 8 ∧ (∀ z : F, ∃ e : Fin 3 → ℕ, z = ∏ k, i k ^ e k) ∧
        ∀ e e' : Fin 3 → ℕ, ∏ k, i k ^ e k = ∏ k, i k ^ e' k ↔ ∀ k, e k % 2 = e' k % 2) ∧
    (FreeWith (fun M _ => ∀ x : M, x * x * x = 1) (Triples 3) (unit 3) ∧
      ∀ (F : Type) [CommMonoid F] (i : Fin 3 → F),
        FreeWith (fun M _ => ∀ x : M, x * x * x = 1) F i →
        Nat.card F = 27 ∧ (∀ z : F, ∃ e : Fin 3 → ℕ, z = ∏ k, i k ^ e k) ∧
        ∀ e e' : Fin 3 → ℕ, ∏ k, i k ^ e k = ∏ k, i k ^ e' k ↔ ∀ k, e k % 3 = e' k % 3) := by
  have h2 : FreeWith (fun M _ => ∀ x : M, x * x = 1) (Triples 2) (unit 2) := by
    simpa only [pow_two] using free_triples 2
  have h3 : FreeWith (fun M _ => ∀ x : M, x * x * x = 1) (Triples 3) (unit 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using free_triples 3
  have card : ∀ n : ℕ, Nat.card (Triples n) = n ^ 3 := fun n => by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]
    exact congrArg (· ^ 3) (Nat.card_zmod n)
  have card8 : Nat.card Subsets = 8 := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨⟨free_subsets, free_subsets.transfer card8 (fun z => ⟨_, subsets_letters z⟩) subsets_same⟩,
    ⟨h2, h2.transfer (card 2) (fun z => ⟨_, triples_letters 2 z⟩) (triples_same 2)⟩,
    ⟨h3, h3.transfer (card 3) (fun z => ⟨_, triples_letters 3 z⟩) (triples_same 3)⟩⟩

end threeLetters

/-! ### Put in the generators -/

/-- Drill `dev.alg.laws.free-unique.nothing-equal-without-reason/true-in-all-commutative-monoids`.
Options 0, 2 and 4 hold in every commutative monoid, options 1 and 3 do not. -/
theorem true_in_all_commutative_monoids :
    ((∀ (M : Type u) [CommMonoid M] (x y z : M), (x * y) * (z * x) = x * (y * (x * z))) ∧
      (¬ ∀ (M : Type) [CommMonoid M] (x y : M), (x * y) * y = x * (x * y)) ∧
      (∀ (M : Type u) [CommMonoid M] (x y : M), (x * y) * (x * y) = (x * x) * (y * y)) ∧
      (¬ ∀ (M : Type) [CommMonoid M] (x y z : M), (x * y) * (y * z) = x * (y * z)) ∧
      ∀ (M : Type u) [CommMonoid M] (x y z : M), x * (y * z) = z * (x * y)) ∧
    -- an equation between products of letters holds in all commutative monoids exactly if each
    -- letter occurs equally often on both sides
    (∀ v w : List (Fin 3), (∀ (M : Type) [CommMonoid M] (a : Fin 3 → M),
      (v.map a).prod = (w.map a).prod) ↔ ∀ k, v.count k = w.count k) ∧
    -- the sides of the second are `x y²` and `x² y`, those of the fourth `x y² z` and `x y z`
    (∀ (M : Type u) [CommMonoid M] (x y z : M), (x * y) * y = x * y ^ 2 ∧
      x * (x * y) = x ^ 2 * y ∧ (x * y) * (y * z) = x * y ^ 2 * z ∧ x * (y * z) = x * y * z) ∧
    -- the addition of whole numbers with `x = 1`, `y = 2`, `z = 0` makes the sides different
    ((1 + 2) + 2 ≠ (1 : ℤ) + (1 + 2) ∧ (1 + 2) + (2 + 0) ≠ (1 : ℤ) + (2 + 0)) := by
  have h1 : (1 + 2) + 2 ≠ (1 : ℤ) + (1 + 2) := by decide
  have h3 : (1 + 2) + (2 + 0) ≠ (1 : ℤ) + (2 + 0) := by decide
  refine ⟨⟨fun M _ x y z => ?_, fun h => ?_, fun M _ x y => mul_mul_mul_comm x y x y, fun h => ?_,
    fun M _ x y z => ?_⟩, fun v w => ?_, fun M _ x y z => ⟨?_, ?_, ?_, ?_⟩, h1, h3⟩
  · rw [mul_assoc, mul_comm z x]
  · exact h1 (Multiplicative.ofAdd.injective (h (Multiplicative ℤ) (.ofAdd 1) (.ofAdd 2)))
  · exact h3 (Multiplicative.ofAdd.injective
      (h (Multiplicative ℤ) (.ofAdd 1) (.ofAdd 2) (.ofAdd 0)))
  · rw [← mul_assoc, mul_comm]
  · rw [← perm_iff_commMonoids, List.perm_iff_count]
  · rw [pow_two, mul_assoc]
  · rw [pow_two, mul_assoc]
  · simp only [pow_two, mul_assoc]
  · rw [mul_assoc]

/-- Drill `dev.alg.laws.free-unique.nothing-equal-without-reason/the-same-generator-twice`. An equation
with two letters is a pair of words in the letters `x = 0` and `y = 1`. -/
theorem the_same_generator_twice :
    -- the answer is no: equality for `x = y = 1` in the numbers `0, 1, 2, …` is not enough
    (¬ ∀ v w : List (Fin 2),
      (v.map fun _ => Multiplicative.ofAdd (1 : ℕ)).prod =
        (w.map fun _ => Multiplicative.ofAdd (1 : ℕ)).prod →
      ∀ (M : Type) [CommMonoid M] (a : Fin 2 → M), (v.map a).prod = (w.map a).prod) ∧
    -- the example `x + x + y = x + y + y`
    ((1 + 1 + 1 : ℕ) = 3 ∧ (1 + 1 + 0 : ℕ) = 2 ∧ (1 + 0 + 0 : ℕ) = 1 ∧
      ¬ ∀ x y : ℕ, x + x + y = x + y + y) ∧
    -- the numbers are generated by `1`, and free on it
    (AddSubmonoid.closure {(1 : ℕ)} = ⊤ ∧
      ∀ (M : Type u) [CommMonoid M] (a : M), ∃! f : Multiplicative ℕ →* M, f (.ofAdd 1) = a) ∧
    -- the pairs of numbers are free on `(1, 0)` and `(0, 1)`
    (∀ (M : Type u) [CommMonoid M] (a b : M),
      ∃! f : Multiplicative (ℕ × ℕ) →* M, f (.ofAdd (1, 0)) = a ∧ f (.ofAdd (0, 1)) = b) ∧
    -- and there one test, with a different generator for each letter, is enough
    ∀ v w : List (Fin 2),
      (v.map ![Multiplicative.ofAdd ((1, 0) : ℕ × ℕ), .ofAdd (0, 1)]).prod =
        (w.map ![Multiplicative.ofAdd ((1, 0) : ℕ × ℕ), .ofAdd (0, 1)]).prod ↔
      ∀ (M : Type u) [CommMonoid M] (a : Fin 2 → M), (v.map a).prod = (w.map a).prod := by
  have ex : ¬ ∀ x y : ℕ, x + x + y = x + y + y := fun h => absurd (h 1 0) (by decide)
  refine ⟨fun h => ex fun x y => ?_, ⟨rfl, rfl, rfl, ex⟩,
    ⟨Nat.addSubmonoidClosure_one, fun M _ => monoid_one⟩, fun M _ => commMonoid_two,
    fun v w => ⟨fun h M _ a => ?_, fun h => ?_⟩⟩
  · have := h [0, 0, 1] [0, 1, 1] rfl (Multiplicative ℕ) ![.ofAdd x, .ofAdd y]
    have := congrArg Multiplicative.toAdd this
    simp at this
    omega
  · obtain ⟨f, ⟨h0, h1⟩, -⟩ := commMonoid_two (a 0) (a 1)
    have e : a = f ∘ ![Multiplicative.ofAdd ((1, 0) : ℕ × ℕ), .ofAdd (0, 1)] := by
      funext k; fin_cases k
      · exact h0.symm
      · exact h1.symm
    rw [e, ← List.map_map, ← List.map_map, ← map_list_prod, h, map_list_prod]
  · let up : Multiplicative (ℕ × ℕ) ≃* ULift.{u} (Multiplicative (ℕ × ℕ)) := MulEquiv.ulift.symm
    have := h (ULift.{u} (Multiplicative (ℕ × ℕ)))
      (up ∘ ![Multiplicative.ofAdd ((1, 0) : ℕ × ℕ), .ofAdd (0, 1)])
    rw [← List.map_map, ← List.map_map, ← map_list_prod, ← map_list_prod] at this
    exact up.injective this

end Arche.Drills.Items.NothingEqual
