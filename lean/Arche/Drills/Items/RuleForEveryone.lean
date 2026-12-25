import Arche.Developments.RuleForEveryone.Claim1
import Arche.Drills.Items.ThroughAndBack
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.cat.natural.power-maps.a-rule-for-everyone`. The operation of a
group is written as multiplication and the neutral element as `1`. So `Multiplicative ℤ` and
`Multiplicative (ZMod n)` are the integers and the remainders modulo `n` with addition, and `ULift` only
puts a group or a set into the universe in which the rule lives. -/

set_option autoImplicit false

namespace Arche.Drills.Items.RuleForEveryone

open Equiv
open Arche.Developments.RuleForEveryone.Claim1 (Rule AgreesWith Commutative rotations symmetries)

universe u

/-! ### Does it agree with all homomorphisms? -/

/-- The rule agrees with all homomorphisms between all groups. -/
def AgreesWithAll (r : Rule.{u}) : Prop :=
  ∀ (G H : Type u) [Group G] [Group H] (f : G →* H), AgreesWith r f

/-- The integers with addition. -/
abbrev Integers : Type u := ULift.{u} (Multiplicative ℤ)

/-- The remainders modulo `n` with addition. -/
abbrev Remainders (n : ℕ) : Type u := ULift.{u} (Multiplicative (ZMod n))

/-- The integer `k`. -/
def int (k : ℤ) : Integers.{u} := ⟨Multiplicative.ofAdd k⟩

/-- The remainder `k` modulo `n`. -/
def rem {n : ℕ} (k : ZMod n) : Remainders.{u} n := ⟨Multiplicative.ofAdd k⟩

/-- A homomorphism, moved to the universe `u`. -/
def lift {G H : Type} [Group G] [Group H] (f : G →* H) : ULift.{u} G →* ULift.{u} H :=
  (MulEquiv.ulift.symm.toMonoidHom.comp f).comp MulEquiv.ulift.toMonoidHom

/-- The projection of the integers onto the remainders modulo `2`. -/
def toTwo : Integers.{u} →* Remainders.{u} 2 := lift (Int.castAddHom (ZMod 2)).toMultiplicative

/-- The projection of the remainders modulo `4` onto those modulo `2`. -/
def fourToTwo : Remainders.{u} 4 →* Remainders.{u} 2 :=
  lift (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- The inclusion of the rotations of a triangle in the group of its six symmetries. -/
def inclusion : ULift.{u} (alternatingGroup (Fin 3)) →* ULift.{u} (Perm (Fin 3)) :=
  lift (alternatingGroup (Fin 3)).subtype

open Classical in
/-- Answer with `x` if some power `x ^ k` with `k ≥ 1` is neutral, and with the neutral element otherwise. -/
noncomputable def ifSomePower : Rule.{u} := fun _ _ x => if ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1 then x else 1

open Classical in
/-- Answer with `x ^ 2` if `G` is commutative, and with the neutral element otherwise. -/
noncomputable def squareIfCommutative : Rule.{u} := fun G _ x => if Commutative G then x ^ 2 else 1

open Classical in
/-- Answer with `x` if `x ^ 2` is neutral, and with the neutral element otherwise. -/
noncomputable def ifSquare : Rule.{u} := fun _ _ x => if x ^ 2 = 1 then x else 1

/-- `rules-that-agree`: the first and the fourth rule agree with all homomorphisms, the others do not. The
last three parts are the examples of the explanation, with the answers that the rules give there. For the third
rule every rotation that moves something is an example. -/
theorem rules_that_agree :
    (AgreesWithAll.{u} (fun _ _ x => x⁻¹) ∧ ¬ AgreesWithAll.{u} ifSomePower ∧
      ¬ AgreesWithAll.{u} squareIfCommutative ∧ AgreesWithAll.{u} (fun _ _ x => x ^ 3) ∧
      ¬ AgreesWithAll.{u} ifSquare) ∧
    (ifSomePower _ (int.{u} 1) = int 0 ∧ toTwo.{u} (int 1) = rem 1 ∧
      ifSomePower _ (rem.{u} (1 : ZMod 2)) = rem 1 ∧ ¬ AgreesWith ifSomePower toTwo.{u}) ∧
    ((∀ x : ULift.{u} (alternatingGroup (Fin 3)), x ≠ 1 → squareIfCommutative _ x = x ^ 2 ∧
        squareIfCommutative _ (inclusion x) = 1 ∧ inclusion (squareIfCommutative _ x) ≠ 1) ∧
      ¬ AgreesWith squareIfCommutative inclusion.{u}) ∧
    ((1 : ZMod 4) + 1 ≠ 0 ∧ ifSquare _ (rem.{u} (1 : ZMod 4)) = rem 0 ∧
      fourToTwo.{u} (rem 1) = rem 1 ∧ ifSquare _ (rem.{u} (1 : ZMod 2)) = rem 1 ∧
      ¬ AgreesWith ifSquare fourToTwo.{u}) := by
  have ne : rem.{u} (1 : ZMod 2) ≠ rem 0 := fun h =>
    absurd (congrArg (fun z : Remainders.{u} 2 => z.down.toAdd) h) (by decide)
  -- the second rule
  have p1 : ifSomePower _ (int.{u} 1) = int 0 := ite_eq_right (by
    rintro ⟨k, hk, h⟩
    have h : k • (1 : ℤ) = 0 := congrArg (fun z : Integers.{u} => z.down.toAdd) h
    rw [nsmul_one] at h
    omega)
  have p2 : ifSomePower _ (rem.{u} (1 : ZMod 2)) = rem 1 :=
    ite_eq_left ⟨2, by decide, ULift.ext (by decide)⟩
  have p3 : toTwo.{u} (int 1) = rem 1 :=
    ULift.ext (congrArg Multiplicative.ofAdd (Int.cast_one (R := ZMod 2)))
  have p : ¬ AgreesWith ifSomePower toTwo.{u} := fun h => by
    have e := h (int 1)
    rw [p3, p2, p1] at e
    exact ne (e.trans (map_one toTwo))
  -- the third rule
  have cA : Commutative (ULift.{u} (alternatingGroup (Fin 3))) := fun a b =>
    ULift.ext (rotations a.down b.down)
  have cS : ¬ Commutative (ULift.{u} (Perm (Fin 3))) := fun h =>
    symmetries fun a b => congrArg ULift.down (h ⟨a⟩ ⟨b⟩)
  have q (x : ULift.{u} (alternatingGroup (Fin 3))) (hx : x ≠ 1) : squareIfCommutative _ x = x ^ 2 ∧
      squareIfCommutative _ (inclusion x) = 1 ∧ inclusion (squareIfCommutative _ x) ≠ 1 := by
    have e : squareIfCommutative _ x = x ^ 2 := ite_eq_left cA
    refine ⟨e, ite_eq_right cS, ?_⟩
    rw [e]
    intro h
    have all : ∀ y : alternatingGroup (Fin 3), ((y ^ 2 : alternatingGroup (Fin 3)) : Perm (Fin 3)) = 1 → y = 1 := by
      decide
    exact hx (ULift.ext (all x.down (congrArg ULift.down h)))
  have q' : ¬ AgreesWith squareIfCommutative inclusion.{u} := fun h => by
    obtain ⟨x, hx⟩ : ∃ x : alternatingGroup (Fin 3), x ≠ 1 := by decide
    obtain ⟨-, a, b⟩ := q ⟨x⟩ fun e => hx (congrArg ULift.down e)
    exact b ((h ⟨x⟩).symm.trans a)
  -- the last rule
  have r1 : ifSquare _ (rem.{u} (1 : ZMod 4)) = rem 0 := ite_eq_right fun h =>
    absurd (congrArg (fun z : Remainders.{u} 4 => z.down) h) (by decide)
  have r2 : ifSquare _ (rem.{u} (1 : ZMod 2)) = rem 1 := ite_eq_left (ULift.ext (by decide))
  have r3 : fourToTwo.{u} (rem 1) = rem 1 := ULift.ext (by decide)
  have r : ¬ AgreesWith ifSquare fourToTwo.{u} := fun h => by
    have e := h (rem 1)
    rw [r3, r2, r1] at e
    exact ne (e.trans (map_one fourToTwo))
  exact ⟨⟨fun _ _ _ _ f x => (map_inv f x).symm, fun h => p (h _ _ _), fun h => q' (h _ _ _),
    fun _ _ _ _ f x => (map_pow f x 3).symm, fun h => r (h _ _ _)⟩, ⟨p1, p3, p2, p⟩, ⟨q, q'⟩,
    by decide, r1, r3, r2, r⟩

/-! ### Rules for the solutions of an equation -/

/-- A rule that gets a group `G` and an element `x` of `G` with `x ^ n = 1`, answers with an element of `G`
that satisfies the condition `Q`, and agrees with all homomorphisms: if `x` has the answer `y`, then `f(x)`
has the answer `f(y)`. -/
@[ext] structure RuleOn (n : ℕ) (Q : ∀ (G : Type u) [Group G], G → Prop) where
  /-- The answer for `x`. -/
  answer : ∀ (G : Type u) [Group G], {x : G // x ^ n = 1} → G
  allowed : ∀ (G : Type u) [Group G] (x : {x : G // x ^ n = 1}), Q G (answer G x)
  agrees : ∀ (G H : Type u) [Group G] [Group H] (f : G →* H) (x : G) (hx : x ^ n = 1)
    (hfx : f x ^ n = 1), answer H ⟨f x, hfx⟩ = f (answer G ⟨x, hx⟩)

/-- The homomorphism from the remainders modulo `n` that sends `1` to `x`. It sends `a` to `x ^ a`. -/
def from1 {n : ℕ} [NeZero n] {G : Type u} [Group G] (x : {x : G // x ^ n = 1}) : Remainders.{u} n →* G :=
  ((ThroughAndBack.fromCyclic n G).symm x).comp MulEquiv.ulift.toMonoidHom

theorem from1_rem {n : ℕ} [NeZero n] {G : Type u} [Group G] (x : {x : G // x ^ n = 1}) (a : ZMod n) :
    from1 x (rem a) = x.1 ^ a.val := rfl

theorem from1_one {n : ℕ} [NeZero n] {G : Type u} [Group G] (x : {x : G // x ^ n = 1}) :
    from1 x (rem 1) = x.1 :=
  congrArg Subtype.val ((ThroughAndBack.fromCyclic n G).apply_symm_apply x)

/-- It is the only one that sends `1` to `x`. -/
theorem from1_unique {n : ℕ} [NeZero n] {G : Type u} [Group G] (x : {x : G // x ^ n = 1})
    (h : Remainders.{u} n →* G) (hx : h (rem 1) = x.1) : h = from1 x := by
  have e : h.comp MulEquiv.ulift.symm.toMonoidHom = (ThroughAndBack.fromCyclic n G).symm x := by
    apply (ThroughAndBack.fromCyclic n G).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hx
  exact MonoidHom.ext fun z => DFunLike.congr_fun e z.down

/-- The remainder `1` satisfies the first condition. -/
theorem one_solves (n : ℕ) : rem.{u} (1 : ZMod n) ^ n = 1 :=
  ULift.ext (congrArg Multiplicative.ofAdd (show n • (1 : ZMod n) = 0 by simp))

/-- In the remainders modulo `n` the element `a` is the power `1 ^ a`, written with addition `a · 1`. -/
theorem rem_pow {n : ℕ} [NeZero n] (a : ZMod n) : rem.{u} (1 : ZMod n) ^ a.val = rem a :=
  ULift.ext (congrArg Multiplicative.ofAdd (show a.val • (1 : ZMod n) = a by simp))

/-- The answer for the one element `1` decides: if it is `a`, then `x` has the answer `x ^ a`. -/
theorem decided {n : ℕ} [NeZero n] {Q : ∀ (G : Type u) [Group G], G → Prop} (r : RuleOn n Q)
    (G : Type u) [Group G] (x : {x : G // x ^ n = 1}) :
    r.answer G x = x.1 ^ (r.answer (Remainders.{u} n) ⟨rem 1, one_solves n⟩).down.toAdd.val := by
  have h := r.agrees _ G (from1 x) (rem 1) (one_solves n) (by rw [from1_one]; exact x.2)
  have e : (⟨from1 x (rem 1), by rw [from1_one]; exact x.2⟩ : {x : G // x ^ n = 1}) = x :=
    Subtype.ext (from1_one x)
  rw [e] at h
  exact h

/-- The rules correspond to the remainders `a` that satisfy the second condition, if homomorphisms keep
this condition. -/
def rules (n : ℕ) [NeZero n] (Q : ∀ (G : Type u) [Group G], G → Prop)
    (keep : ∀ (G H : Type u) [Group G] [Group H] (f : G →* H) (y : G), Q G y → Q H (f y)) :
    RuleOn n Q ≃ {a : ZMod n // Q (Remainders.{u} n) (rem a)} where
  toFun r := ⟨(r.answer (Remainders.{u} n) ⟨rem 1, one_solves n⟩).down.toAdd, r.allowed _ _⟩
  invFun a :=
    { answer := fun G _ x => x.1 ^ a.1.val
      allowed := fun G _ x => keep _ G (from1 x) (rem a.1) a.2
      agrees := fun _ _ _ _ f x _ _ => (map_pow f x _).symm }
  left_inv r := by
    ext G _ x
    exact (decided r G x).symm
  right_inv a := Subtype.ext (congrArg (fun z : Remainders.{u} n => z.down.toAdd) (rem_pow a.1))

/-- The second condition `y ^ m = 1` says for a remainder `a` that `m · a = 0`. -/
theorem condition (n m : ℕ) (a : ZMod n) : rem.{u} a ^ m = 1 ↔ m • a = 0 :=
  ⟨fun h => congrArg (fun z : Remainders.{u} n => z.down.toAdd) h,
    fun h => ULift.ext (congrArg Multiplicative.ofAdd h)⟩

/-- The number of rules with the second condition `y ^ m = 1`. -/
theorem count (n m : ℕ) [NeZero n] :
    Nat.card (RuleOn.{u} n fun _ _ y => y ^ m = 1) = Nat.card {a : ZMod n // m • a = 0} :=
  Nat.card_congr ((rules n _ fun _ _ _ _ f y h => by rw [← map_pow, h, map_one]).trans
    (Equiv.subtypeEquivRight (condition n m)))

/-- The number of rules for `x ^ n = 1` without a second condition. -/
theorem count_any (n : ℕ) [NeZero n] : Nat.card (RuleOn.{u} n fun _ _ _ => True) = n :=
  (Nat.card_congr ((rules n _ fun _ _ _ _ _ _ _ => trivial).trans
    (Equiv.subtypeUnivEquiv fun _ => trivial))).trans (Nat.card_zmod n)

/-- `rules-on-solutions`: the numbers are `2`, `6`, `1` and `2`. The other parts are what the explanation
says, for every `n ≥ 1`: an `x` with `x ^ n = 1` is the image of `1` under exactly one homomorphism from the
remainders modulo `n`; every rule is `x ↦ x ^ a` for exactly one remainder `a`, its answer for `1`; with the
second condition `y ^ m = 1` exactly the `a` with `m · a = 0` occur; and which these are in the last two
rows. -/
theorem rules_on_solutions :
    (Nat.card (RuleOn.{u} 2 fun _ _ _ => True) = 2 ∧
      Nat.card (RuleOn.{u} 6 fun _ _ _ => True) = 6 ∧
      Nat.card (RuleOn.{u} 2 fun _ _ y => y ^ 3 = 1) = 1 ∧
      Nat.card (RuleOn.{u} 4 fun _ _ y => y ^ 2 = 1) = 2) ∧
    (∀ (n : ℕ) [NeZero n] (G : Type u) [Group G] (x : G), x ^ n = 1 →
      ∃! h : Remainders.{u} n →* G, h (rem 1) = x) ∧
    (∀ (n : ℕ) [NeZero n] (Q : ∀ (G : Type u) [Group G], G → Prop) (r : RuleOn n Q),
      ∃! a : ZMod n, ∀ (G : Type u) [Group G] (x : {x : G // x ^ n = 1}), r.answer G x = x.1 ^ a.val) ∧
    (∀ (n m : ℕ) [NeZero n] (a : ZMod n), (∃ r : RuleOn.{u} n fun _ _ y => y ^ m = 1,
      ∀ (G : Type u) [Group G] (x : {x : G // x ^ n = 1}), r.answer G x = x.1 ^ a.val) ↔ m • a = 0) ∧
    (∀ a : ZMod 2, 3 • a = 0 ↔ a = 0) ∧ ∀ a : ZMod 4, 2 • a = 0 ↔ a = 0 ∨ a = 2 := by
  refine ⟨⟨count_any 2, count_any 6, ?_, ?_⟩, fun n _ G _ x hx => ⟨from1 ⟨x, hx⟩, from1_one _,
    fun h hh => from1_unique ⟨x, hx⟩ h hh⟩, fun n _ Q r => ⟨_, decided r, fun a ha => ?_⟩,
    fun n m _ a => ⟨?_, fun h => ?_⟩, by decide, by decide⟩
  · rw [count, Nat.card_eq_fintype_card]
    decide
  · rw [count, Nat.card_eq_fintype_card]
    decide
  · have h := ha _ ⟨rem 1, one_solves n⟩
    rw [rem_pow] at h
    exact (congrArg (fun z : Remainders.{u} n => z.down.toAdd) h).symm
  · rintro ⟨r, hr⟩
    have h := r.allowed _ ⟨rem 1, one_solves n⟩
    rw [hr, rem_pow] at h
    exact (condition n m a).mp h
  · exact ⟨(rules n (fun _ _ y => y ^ m = 1) fun _ _ _ _ f y h => by rw [← map_pow, h, map_one]).symm
      ⟨a, (condition n m a).mpr h⟩, fun _ _ _ => rfl⟩

/-! ### Do both ways agree? -/

/-- It makes no difference whether one first applies the rule and then `f`, or first `f` and then the rule.
`S` and `T` say what is built from the set, and `onS`, `onT` how `f` works on it. -/
def BothWays (S T : Type u → Type u) (onS : ∀ {X Y : Type u}, (X → Y) → S X → S Y)
    (onT : ∀ {X Y : Type u}, (X → Y) → T X → T Y) (rule : ∀ X : Type u, S X → T X) : Prop :=
  ∀ (X Y : Type u) (f : X → Y) (s : S X), onT f (rule X s) = rule Y (onS f s)

/-- How `f` works on elements. -/
def onElements {X Y : Type u} (f : X → Y) (x : X) : Y := f x
/-- How `f` works on pairs. -/
def onPairs {X Y : Type u} (f : X → Y) (p : X × X) : Y × Y := (f p.1, f p.2)
/-- How `f` works on subsets. -/
def onSubsets {X Y : Type u} (f : X → Y) (A : Set X) : Set Y := f '' A

/-- A set with two elements. -/
abbrev Two : Type u := ULift.{u} Bool
/-- A set with one element. -/
abbrev One : Type u := PUnit.{u + 1}
/-- The map from two elements to one. -/
def together : Two.{u} → One.{u} := fun _ => PUnit.unit
/-- A map from one element into two. -/
def into : One.{u} → Two.{u} := fun _ => ⟨true⟩

/-- `both-ways-round`: the first, the second and the fourth rule make no difference, for sets of any size.
The third and the last do. The other parts are the examples of the explanation: with two elements `x ≠ y`, the
complement `{y}` of `{x}` goes to the whole set with one element, but the image of `{x}` has the empty set as
complement; and the whole of a set with one element does not go to the whole of a set with two. -/
theorem both_ways_round :
    (BothWays.{u} (fun X => X) Set onElements onSubsets (fun _ x => {x}) ∧
      BothWays.{u} (fun X => X) (fun X => X × X) onElements onPairs (fun _ x => (x, x)) ∧
      ¬ BothWays.{u} Set Set onSubsets onSubsets (fun _ A => {x | x ∉ A}) ∧
      BothWays.{u} (fun X => X × X) Set onPairs onSubsets (fun _ p => {p.1, p.2}) ∧
      ¬ BothWays.{u} (fun X => X) Set onElements onSubsets (fun _ _ => Set.univ)) ∧
    ({x | x ∉ ({⟨true⟩} : Set Two.{u})} = {⟨false⟩} ∧
      onSubsets together.{u} {⟨false⟩} = Set.univ ∧ {x | x ∉ onSubsets together.{u} {⟨true⟩}} = ∅) ∧
    onSubsets into.{u} Set.univ ≠ Set.univ := by
  have c1 : {x | x ∉ ({⟨true⟩} : Set Two.{u})} = {⟨false⟩} := by
    ext ⟨x⟩
    cases x <;> simp
  have c2 : onSubsets together.{u} {⟨false⟩} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨⟨false⟩, rfl, rfl⟩
  have c3 : {x | x ∉ onSubsets together.{u} {⟨true⟩}} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => h ⟨⟨true⟩, rfl, rfl⟩
  have c4 : onSubsets into.{u} Set.univ ≠ Set.univ := fun h => by
    obtain ⟨_, -, e⟩ : (⟨false⟩ : Two.{u}) ∈ onSubsets into.{u} Set.univ := h ▸ Set.mem_univ _
    exact Bool.noConfusion (congrArg ULift.down e)
  refine ⟨⟨fun _ _ _ _ => Set.image_singleton, fun _ _ _ _ => rfl, fun h => ?_,
    fun _ _ f p => Set.image_pair f p.1 p.2, fun h => c4 (h _ _ into PUnit.unit)⟩, ⟨c1, c2, c3⟩, c4⟩
  have e := h _ _ together.{u} {⟨true⟩}
  beta_reduce at e
  rw [c1, c2, c3] at e
  exact Set.empty_ne_univ e.symm

/-! ### How many maps respect the exchange? -/

/-- On `X = {1, 2}`, written `{0, 1}`, `s` exchanges the two elements. -/
def sX : Perm (Fin 2) := swap 0 1
/-- On `Y = {1, 2, 3}`, written `{0, 1, 2}`, `s` exchanges the first two and leaves the third. -/
def sY : Perm (Fin 3) := swap 0 1

/-- `maps-that-respect`: the numbers are `3`, `0`, `2` and `3`. The other parts are the choices of the
explanation: from `X` one may choose the image of the first element freely, and the image of the second follows;
in `X` nothing stays where it is, but the image of the third element would have to; and from `Y` to `Y`
the image of the first element is free, and the third goes to itself. -/
theorem maps_that_respect :
    (Nat.card {φ : Fin 2 → Fin 3 // ∀ x, φ (sX x) = sY (φ x)} = 3 ∧
      Nat.card {φ : Fin 3 → Fin 2 // ∀ x, φ (sY x) = sX (φ x)} = 0 ∧
      Nat.card {φ : Fin 2 → Fin 2 // ∀ x, φ (sX x) = sX (φ x)} = 2 ∧
      Nat.card {φ : Fin 3 → Fin 3 // ∀ x, φ (sY x) = sY (φ x)} = 3) ∧
    (sY 2 = 2 ∧ (∀ x, sX x ≠ x) ∧ ∀ y, sY y = y ↔ y = 2) ∧
    (∀ y : Fin 3, ∃! φ : Fin 2 → Fin 3, (∀ x, φ (sX x) = sY (φ x)) ∧ φ 0 = y) ∧
    (∀ φ : Fin 2 → Fin 3, (∀ x, φ (sX x) = sY (φ x)) → φ 1 = sY (φ 0)) ∧
    (∀ y : Fin 2, ∃! φ : Fin 2 → Fin 2, (∀ x, φ (sX x) = sX (φ x)) ∧ φ 0 = y) ∧
    (∀ y : Fin 3, ∃! φ : Fin 3 → Fin 3, (∀ x, φ (sY x) = sY (φ x)) ∧ φ 0 = y) ∧
    ∀ φ : Fin 3 → Fin 3, (∀ x, φ (sY x) = sY (φ x)) → φ 2 = 2 := by
  simp only [Nat.card_eq_fintype_card, ExistsUnique]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### What stays in its place? -/

/-- `what-stays`, with `X = {1, 2, 3}` written `{0, 1, 2}`. A bijection `f` carries a subset `A` to `f(A)`, a
map `h` from `X` to `X` to `f ∘ h ∘ f⁻¹`, and a row `q`, where `q i` is the element in place `i`, to `f ∘ q`.
The five parts are the options in their order: an element that every `f` carries to itself exists among the
subsets, the bijections and the maps, but not in `X` and not among the rows. The last parts are the
explanation: the empty subset, the whole set and the identity stay, every element of `X` is moved by some
bijection, and a row is moved by every bijection but the identity. -/
theorem what_stays :
    ((¬ ∃ x : Fin 3, ∀ f : Perm (Fin 3), f x = x) ∧
      (∃ A : Set (Fin 3), ∀ f : Perm (Fin 3), f '' A = A) ∧
      (∃ h : Perm (Fin 3), ∀ f : Perm (Fin 3), (f.symm.trans h).trans f = h) ∧
      (¬ ∃ q : Fin 3 ≃ Fin 3, ∀ f : Perm (Fin 3), q.trans f = q) ∧
      ∃ h : Fin 3 → Fin 3, ∀ f : Perm (Fin 3), f ∘ h ∘ f.symm = h) ∧
    (∀ f : Perm (Fin 3), f '' ∅ = ∅ ∧ f '' Set.univ = Set.univ) ∧
    (∀ f : Perm (Fin 3), (f.symm.trans (Equiv.refl _)).trans f = Equiv.refl _ ∧ f ∘ id ∘ f.symm = id) ∧
    (∀ x : Fin 3, ∃ f : Perm (Fin 3), f x ≠ x) ∧
    ∀ (q : Fin 3 ≃ Fin 3) (f : Perm (Fin 3)), q.trans f = q ↔ f = Equiv.refl _ := by
  have same (f : Perm (Fin 3)) : (f.symm.trans (Equiv.refl _)).trans f = Equiv.refl _ :=
    Equiv.ext f.apply_symm_apply
  have same' (f : Perm (Fin 3)) : f ∘ id ∘ f.symm = id := funext f.apply_symm_apply
  have rows (q : Fin 3 ≃ Fin 3) (f : Perm (Fin 3)) : q.trans f = q ↔ f = Equiv.refl _ := by
    refine ⟨fun h => Equiv.ext fun x => ?_, fun h => by rw [h]; rfl⟩
    have e := DFunLike.congr_fun h (q.symm x)
    rwa [Equiv.trans_apply, q.apply_symm_apply] at e
  refine ⟨⟨by decide, ⟨∅, fun f => Set.image_empty f⟩, ⟨_, same⟩, ?_, ⟨id, same'⟩⟩,
    fun f => ⟨Set.image_empty f, Set.image_univ_of_surjective f.surjective⟩,
    fun f => ⟨same f, same' f⟩, by decide, rows⟩
  rintro ⟨q, h⟩
  exact absurd ((rows q (swap 0 1)).mp (h _)) (by decide)

end Arche.Drills.Items.RuleForEveryone
