import Arche.Drills.Items.WholeEuros
import Arche.Lessons.First.W3Universal.BestQuotients
import Mathlib.RingTheory.Localization.Away.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.NoBestClock

/-!
Certificates for the drills of `library/drills/dev.cat.universal.best-quotient.no-best-clock.yaml`.

As in the file `WholeEuros`, from which `Best`, `Z`, `int`, `Zmod` and `cls` come: `Best P u` says that
`u : G → Q` leads to a group with the condition `P`, and that every homomorphism from `G` to a group with
the condition is `u`, followed by exactly one homomorphism from `Q`. The groups `ℤ` and `ℤ/n` have an
addition, which Lean writes here as a product.
-/

open Arche.Drills.Items.WholeEuros
open Arche.Lessons.First.W3Universal.BestQuotients
  (Invariant HasSubgroups HasProducts TorsionFree best_quotient exponent_closed)

universe u v w

/-! ### Conditions on groups -/

/-- The number of elements is a power of `2`. (`Nat.card` of an infinite group is `0`, which is no power
of `2`.) -/
def TwoPower : Condition.{w} := fun G _ => ∃ k : ℕ, Nat.card G = 2 ^ k

/-- Only `x = e` satisfies `x ^ n = e`. -/
def OnlyOne (n : ℕ) : Condition.{w} := fun G _ => ∀ x : G, x ^ n = 1 → x = 1

/-- There are at most three elements. -/
def AtMostThree : Condition.{w} := fun G _ => Finite G ∧ Nat.card G ≤ 3

/-- Each element has some finite order. -/
def FiniteOrders : Condition.{w} := fun G _ => ∀ x : G, ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1

/-- Every group has a best quotient for the condition `P`. -/
def EveryGroupHasBest (P : Condition.{w}) : Prop :=
  ∀ (G : Type w) [Group G], ∃ (Q : Type w) (_ : Group Q) (q : G →* Q), Best P q

/-- The projection `ℤ → ℤ/n`. -/
def proj (n : ℕ) : Z →* Zmod n := (Int.castAddHom (ZMod n)).toMultiplicative

theorem proj_surjective (n : ℕ) : Function.Surjective (proj n) := ZMod.intCast_surjective

theorem onlyOne_closed (n : ℕ) :
    Invariant (OnlyOne.{w} n) ∧ HasSubgroups (OnlyOne.{w} n) ∧ HasProducts (OnlyOne.{w} n) :=
  ⟨fun _ _ _ _ e h x hx => e.symm.injective (by
      rw [map_one]; exact h _ (by rw [← map_pow, hx, map_one])),
    fun _ _ h _ x hx => Subtype.ext (h x (congrArg Subtype.val hx)),
    fun _ _ _ h x hx => funext fun j => h j (x j) (congrFun hx j)⟩

/-- If `u(1) ^ n = e` and `m` does not divide `n`, then `ℤ → ℤ/m` does not come from `u`. -/
theorem not_served {X : Type u} [Group X] (q : Z →* X) {n m : ℕ} (hq : q (int 1) ^ n = 1)
    (hm : ¬ m ∣ n) : ¬ ∃ h : X →* Zmod m, proj m = h.comp q := by
  rintro ⟨h, hh⟩
  apply hm
  have e : proj m (int 1) ^ n = 1 := by rw [hh, MonoidHom.comp_apply, ← map_pow, hq, map_one]
  have e' : n • (((1 : ℤ)) : ZMod m) = 0 := congrArg Multiplicative.toAdd e
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using e'

/-- A best homomorphism from `ℤ` serves each `ℤ/m` that satisfies the condition. The group is copied
into the universe `w`. -/
theorem serves {P : Condition.{w}} {X : Type w} [Group X] {q : Z →* X} (hq : Best P q) {m : ℕ}
    (hm : P (ULift.{w} (Zmod m))) : ∃ h : X →* Zmod m, proj m = h.comp q := by
  obtain ⟨h, hh, -⟩ := hq.2 _ hm
    ((MulEquiv.ulift : ULift.{w} (Zmod m) ≃* Zmod m).symm.toMonoidHom.comp (proj m))
  exact ⟨(MulEquiv.ulift : ULift.{w} (Zmod m) ≃* Zmod m).toMonoidHom.comp h,
    MonoidHom.ext fun x => congrArg ULift.down (DFunLike.congr_fun hh x)⟩

/-- If `ℤ` has no best quotient, then not every group has one. -/
theorem not_every {P : Condition.{w}}
    (no : ¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best P q) : ¬ EveryGroupHasBest P := by
  intro all
  obtain ⟨Q, _, q, hQ, best⟩ := all (ULift.{w} Z)
  let e : ULift.{w} Z ≃* Z := MulEquiv.ulift
  refine no ⟨Q, _, q.comp e.symm.toMonoidHom, hQ, fun B _ hB f => ?_⟩
  obtain ⟨h, hh, only⟩ := best B hB (f.comp e.toMonoidHom)
  exact ⟨h, MonoidHom.ext fun x => DFunLike.congr_fun hh (e.symm x), fun k hk =>
    only k (MonoidHom.ext fun x => DFunLike.congr_fun hk (e x))⟩

theorem card_copy (n : ℕ) : Nat.card (ULift.{w} (Zmod n)) = n :=
  (Nat.card_ulift _).trans (Nat.card_zmod n)

theorem copy_twoPower (k : ℕ) : TwoPower (ULift.{w} (Zmod (2 ^ k))) := ⟨k, card_copy _⟩

theorem copy_atMostThree (n : ℕ) [NeZero n] (h : n ≤ 3) : AtMostThree (ULift.{w} (Zmod n)) :=
  ⟨inferInstanceAs (Finite (ULift.{w} (ZMod n))), (card_copy n).trans_le h⟩

theorem twoPower_finiteOrders (G : Type w) [Group G] (h : TwoPower G) : FiniteOrders G := by
  obtain ⟨k, hk⟩ := h
  exact fun x => ⟨2 ^ k, Nat.one_le_two_pow, hk ▸ pow_card_eq_one'⟩

/-- In a group with at most three elements each element has the order `1`, `2` or `3`. -/
theorem small_order {G : Type w} [Group G] (h : AtMostThree G) (x : G) :
    orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by
  obtain ⟨_, h⟩ := h
  have a := orderOf_pos x
  have b : orderOf x ≤ Nat.card G := orderOf_le_card
  omega

theorem small_no_two {X : Type w} [Group X] (hX : AtMostThree X) (q : Z →* X) :
    ¬ ((∃ h : X →* Zmod 2, proj 2 = h.comp q) ∧ ∃ h : X →* Zmod 3, proj 3 = h.comp q) := by
  rintro ⟨h2, h3⟩
  have hq := pow_orderOf_eq_one (q (int 1))
  rcases small_order hX (q (int 1)) with e | e | e <;> rw [e] at hq
  · exact not_served q hq (by decide) h2
  · exact not_served q hq (by decide) h3
  · exact not_served q hq (by decide) h2

/-- Drill `dev.cat.universal.best-quotient.no-best-clock/which-conditions`. For the first and the third
condition every group has a best quotient. For the other three it is false, and `ℤ` has none. -/
theorem which_conditions :
    -- the answers
    (EveryGroupHasBest (Power.{w} 6) ∧ ¬ EveryGroupHasBest TwoPower.{w} ∧
      EveryGroupHasBest (OnlyOne.{w} 2) ∧ ¬ EveryGroupHasBest AtMostThree.{w} ∧
      ¬ EveryGroupHasBest FiniteOrders.{w}) ∧
    -- the first and the third hold in all subgroups and all products of groups in which they hold
    ((HasSubgroups (Power.{w} 6) ∧ HasProducts (Power.{w} 6)) ∧
      HasSubgroups (OnlyOne.{w} 2) ∧ HasProducts (OnlyOne.{w} 2)) ∧
    -- and this is enough, for each condition that does not distinguish isomorphic groups
    (∀ P : Condition.{w}, Invariant P → HasSubgroups P → HasProducts P → EveryGroupHasBest P) ∧
    -- for the other three `ℤ` has no best quotient
    ((¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best TwoPower q) ∧
      (¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best AtMostThree q) ∧
      ¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best FiniteOrders q) ∧
    -- in the second and the fifth case `u(1)` has finite order
    (∀ (Q : Type w) [Group Q], TwoPower Q ∨ FiniteOrders Q → ∀ q : Z →* Q, IsOfFinOrder (q (int 1))) ∧
    -- if this order is less than `2 ^ k`, then `ℤ → ℤ/2ᵏ` does not come from `u`
    (∀ (Q : Type w) [Group Q] (q : Z →* Q) (k : ℕ), IsOfFinOrder (q (int 1)) →
      orderOf (q (int 1)) < 2 ^ k → ¬ ∃ h : Q →* Zmod (2 ^ k), proj (2 ^ k) = h.comp q) ∧
    -- these groups satisfy both conditions
    (∀ k : ℕ, TwoPower (Zmod (2 ^ k)) ∧ FiniteOrders (Zmod (2 ^ k))) ∧
    -- in the fourth case `u(1)` has the order `1`, `2` or `3`, and `u` does not serve both
    -- `ℤ → ℤ/2` and `ℤ → ℤ/3`, which satisfy the condition
    (∀ (Q : Type w) [Group Q], AtMostThree Q → ∀ q : Z →* Q,
      (orderOf (q (int 1)) = 1 ∨ orderOf (q (int 1)) = 2 ∨ orderOf (q (int 1)) = 3) ∧
      ¬ ((∃ h : Q →* Zmod 2, proj 2 = h.comp q) ∧ ∃ h : Q →* Zmod 3, proj 3 = h.comp q)) ∧
    AtMostThree (Zmod 2) ∧ AtMostThree (Zmod 3) := by
  have enough : ∀ P : Condition.{w}, Invariant P → HasSubgroups P → HasProducts P →
      EveryGroupHasBest P := fun P iso subgroups products G _ =>
    ⟨_, _, _, ((best_quotient P iso).1 subgroups products G).2.2⟩
  have order : ∀ (Q : Type w) [Group Q], TwoPower Q ∨ FiniteOrders Q → ∀ q : Z →* Q,
      IsOfFinOrder (q (int 1)) := fun Q _ hQ q =>
    isOfFinOrder_iff_pow_eq_one.2 (hQ.elim (twoPower_finiteOrders Q) id (q (int 1)))
  have miss : ∀ (Q : Type w) [Group Q] (q : Z →* Q) (k : ℕ), IsOfFinOrder (q (int 1)) →
      orderOf (q (int 1)) < 2 ^ k → ¬ ∃ h : Q →* Zmod (2 ^ k), proj (2 ^ k) = h.comp q :=
    fun Q _ q k fin lt => not_served q (pow_orderOf_eq_one _)
      (Nat.not_dvd_of_pos_of_lt fin.orderOf_pos lt)
  have second : ¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best TwoPower q := by
    rintro ⟨Q, _, q, hq⟩
    exact miss Q q _ (order Q (Or.inl hq.1) q) Nat.lt_two_pow_self (serves hq (copy_twoPower _))
  have fourth : ¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best AtMostThree q := by
    rintro ⟨Q, _, q, hq⟩
    exact small_no_two hq.1 q ⟨serves hq (copy_atMostThree 2 (by decide)),
      serves hq (copy_atMostThree 3 le_rfl)⟩
  have fifth : ¬ ∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best FiniteOrders q := by
    rintro ⟨Q, _, q, hq⟩
    exact miss Q q _ (order Q (Or.inr hq.1) q) Nat.lt_two_pow_self
      (serves hq (twoPower_finiteOrders _ (copy_twoPower _)))
  have six := exponent_closed.{w} 6
  have two := onlyOne_closed.{w} 2
  have cyclic : ∀ k : ℕ, TwoPower (Zmod (2 ^ k)) := fun k => ⟨k, Nat.card_zmod _⟩
  exact ⟨⟨enough _ six.1 six.2.1 six.2.2, not_every second, enough _ two.1 two.2.1 two.2.2,
      not_every fourth, not_every fifth⟩, ⟨six.2, two.2⟩, enough, ⟨second, fourth, fifth⟩, order, miss,
    fun k => ⟨cyclic k, twoPower_finiteOrders _ (cyclic k)⟩,
    fun Q _ hQ q => ⟨small_order hQ _, small_no_two hQ q⟩,
    ⟨inferInstanceAs (Finite (ZMod 2)), (Nat.card_zmod 2).trans_le (by decide)⟩,
    ⟨inferInstanceAs (Finite (ZMod 3)), (Nat.card_zmod 3).le⟩⟩

/-! ### The number of elements -/

/-- Drill `dev.cat.universal.best-quotient.no-best-clock/size-of-best-quotient`. In the four cases there
is a best homomorphism, and every group `Q` with a best homomorphism has `6`, `3`, `1` and `8` elements. -/
theorem size_of_best_quotient :
    -- the numbers
    ((∃ (Q : Type w) (_ : Group Q) (q : Z →* Q), Best (Power 6) q) ∧
      ∀ (Q : Type w) [Group Q] (q : Z →* Q), Best (Power 6) q → Nat.card Q = 6) ∧
    ((∃ (Q : Type w) (_ : Group Q) (q : Zmod 12 →* Q), Best (OnlyOne 2) q) ∧
      ∀ (Q : Type w) [Group Q] (q : Zmod 12 →* Q), Best (OnlyOne 2) q → Nat.card Q = 3) ∧
    ((∃ (Q : Type w) (_ : Group Q) (q : Zmod 12 →* Q), Best TorsionFree q) ∧
      ∀ (Q : Type w) [Group Q] (q : Zmod 12 →* Q), Best TorsionFree q → Nat.card Q = 1) ∧
    ((∃ (Q : Type w) (_ : Group Q) (q : Zmod 8 × Zmod 9 →* Q), Best (OnlyOne 3) q) ∧
      ∀ (Q : Type w) [Group Q] (q : Zmod 8 × Zmod 9 →* Q), Best (OnlyOne 3) q → Nat.card Q = 8) ∧
    -- in `ℤ` the elements that become neutral are the multiples of `6`
    (∀ (Q : Type w) [Group Q] (q : Z →* Q), Best (Power 6) q → ∀ n : ℤ, q (int n) = 1 ↔ 6 ∣ n) ∧
    -- in `ℤ/12` one has `6 + 6 = 0`, in `ℤ/6` one has `3 + 3 = 0`, and in `ℤ/3` the condition holds
    ((6 : ZMod 12) + 6 = 0 ∧ (3 : ZMod 6) + 3 = 0 ∧ ∀ x : ZMod 3, x + x = 0 → x = 0) ∧
    -- every element of `ℤ/12` has finite order
    (∀ x : ZMod 12, 12 • x = 0) ∧
    -- the elements `x` of `ℤ/9` with `x + x + x = 0` are the multiples of `3`, in `ℤ/3` all elements
    -- are of this kind, and in `ℤ/8` only `0` is
    ((∀ x : ZMod 9, x + x + x = 0 ↔ ∃ y, x = 3 * y) ∧ (∀ x : ZMod 3, x + x + x = 0) ∧
      ∀ x : ZMod 8, x + x + x = 0 → x = 0) := by
  have kernel : ∀ x : Z, proj 6 x = 1 → ∃ y, x = y ^ 6 := by
    intro x hx
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.toAdd 6).1 hx
    exact ⟨int m, Multiplicative.toAdd.injective (by simpa using hm)⟩
  have power : ∀ x : Zmod 6, x ^ 6 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, fun Q _ q hq n => ⟨fun h => ?_, ?_⟩, by decide, by decide, by decide⟩
  · have h := number.{0, w} (P := Power 6) (proj 6) (fun x => congrArg ULift.up (power x.down))
      (proj_surjective 6) fun B _ hB f x hx => by
        obtain ⟨y, rfl⟩ := kernel x hx
        rw [map_pow, hB]
    simpa using h
  · let q : Zmod 12 →* Zmod 3 :=
      (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)).toAddMonoidHom.toMultiplicative
    have only : ∀ x : Zmod 3, x ^ 2 = 1 → x = 1 := by decide
    have onto : Function.Surjective q := by decide
    have all : ∀ x : Zmod 12, q x = 1 → (x ^ 2) ^ 2 = 1 := by decide
    have h := number.{0, w} (P := OnlyOne 2) q
      (fun x hx => ULift.ext (only x.down (congrArg ULift.down hx))) onto fun B _ hB f x hx =>
        hB _ (hB _ (by rw [← map_pow, ← map_pow, all x hx, map_one]))
    simpa using h
  · have all : ∀ x : Zmod 12, x ^ 12 = 1 := by decide
    have h := number.{0, w} (P := TorsionFree) (1 : Zmod 12 →* Unit) (fun _ _ _ _ => rfl)
      (fun _ => ⟨1, rfl⟩) fun B _ hB f x _ =>
        hB _ 12 (by decide) (by rw [← map_pow, all, map_one])
    simpa using h
  · have only : ∀ x : Zmod 8, x ^ 3 = 1 → x = 1 := by decide
    have all : ∀ y : Zmod 9, (y ^ 3) ^ 3 = 1 := by decide
    have h := number.{0, w} (P := OnlyOne 3) (MonoidHom.fst (Zmod 8) (Zmod 9))
      (fun x hx => ULift.ext (only x.down (congrArg ULift.down hx))) (fun x => ⟨(x, 1), rfl⟩)
      fun B _ hB f x hx => by
        obtain ⟨a, y⟩ := x
        obtain rfl : a = 1 := hx
        refine hB _ (hB _ ?_)
        rw [← map_pow, ← map_pow, Prod.pow_mk, Prod.pow_mk, all, one_pow, one_pow]
        exact map_one f
    simpa using h
  · obtain ⟨k, hk, -⟩ := hq.2 (ULift.{w} (Zmod 6)) (fun x => congrArg ULift.up (power x.down))
      ((MulEquiv.ulift : ULift.{w} (Zmod 6) ≃* Zmod 6).symm.toMonoidHom.comp (proj 6))
    have e : proj 6 (int n) = 1 := by
      have := congrArg ULift.down (DFunLike.congr_fun hk (int n))
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, map_one] at this
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 6).1 e
  · rintro ⟨m, rfl⟩
    have e : int (6 * m) = int m ^ 6 := Multiplicative.toAdd.injective (by simp)
    rw [e, map_pow, hq.1]

/-! ### Rings with a wish -/

/-- `R` is the best ring with the property `W`: it has the property, and exactly one homomorphism leads
to each commutative ring of the universe `v` that has it. The homomorphisms send `1` to `1`. -/
def BestRing (W : ∀ (R : Type v) [CommRing R], Prop) (R : Type v) [CommRing R] : Prop :=
  W R ∧ ∀ (S : Type v) [CommRing S], W S → ∃ h : R →+* S, ∀ k : R →+* S, k = h

/-- `R` with the marked element `t` is the best one with the property `W`: it has the property, and to
each commutative ring `S` of the universe `v` with a marked element `s` that has it leads exactly one
homomorphism that sends `t` to `s`. -/
def BestMarked (W : ∀ (R : Type v) [CommRing R], R → Prop) (R : Type v) [CommRing R] (t : R) : Prop :=
  W R t ∧ ∀ (S : Type v) [CommRing S] (s : S), W S s → ∃! h : R →+* S, h t = s

/-- The fractions whose denominator is a power of `2`. -/
abbrev Halves : Type := Localization.Away (2 : ℤ)

/-- They lead to each ring in which `2` has an inverse, by exactly one homomorphism. -/
theorem halves_best (S : Type v) [CommRing S] (hS : IsUnit (2 : S)) :
    ∃ h : Halves →+* S, ∀ k : Halves →+* S, k = h := by
  have unit : IsUnit (Int.castRingHom S 2) := by simpa using hS
  exact ⟨IsLocalization.Away.lift (2 : ℤ) unit, fun k =>
    IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) (RingHom.ext_int _ _)⟩

/-- `(m, n) ↦ m t + n (1 - t)` for an element with `t ^ 2 = t`. -/
def split {S : Type v} [CommRing S] (t : S) (ht : t ^ 2 = t) : ℤ × ℤ →+* S where
  toFun x := x.1 * t + x.2 * (1 - t)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by push_cast [Prod.fst_add, Prod.snd_add]; ring
  map_mul' x y := by
    push_cast [Prod.fst_mul, Prod.snd_mul]
    linear_combination (-(x.1 * y.1 + x.2 * y.2 - x.1 * y.2 - x.2 * y.1) : S) * ht

/-- It is the only homomorphism from `ℤ × ℤ` that sends `(1, 0)` to `t`. -/
theorem split_only {S : Type v} [CommRing S] (t : S) (ht : t ^ 2 = t) (k : ℤ × ℤ →+* S)
    (hk : k (1, 0) = t) : k = split t ht := by
  refine RingHom.ext fun x => ?_
  have e : x = (x.1 : ℤ × ℤ) * (1, 0) + (x.2 : ℤ × ℤ) * (1 - (1, 0)) := by
    ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_mul, map_mul, map_sub, map_one, map_intCast, map_intCast, hk]
  rfl

theorem two_three {R : Type u} [CommRing R] (hR : (2 : R) = 0 ∨ (3 : R) = 0) :
    ¬ (Nonempty (R →+* ZMod 2) ∧ Nonempty (R →+* ZMod 3)) := by
  rintro ⟨⟨f⟩, ⟨g⟩⟩
  rcases hR with h | h
  · have := congrArg g h
    rw [map_ofNat, map_zero] at this
    exact absurd this (by decide)
  · have := congrArg f h
    rw [map_ofNat, map_zero] at this
    exact absurd this (by decide)

theorem two_rat {R : Type u} [CommRing R] (hR : IsField R) :
    ¬ (Nonempty (R →+* ZMod 2) ∧ Nonempty (R →+* ℚ)) := by
  rintro ⟨⟨f⟩, ⟨g⟩⟩
  by_cases h : (2 : R) = 0
  · have := congrArg g h
    rw [map_ofNat, map_zero] at this
    exact absurd this (by norm_num)
  · obtain ⟨s, hs⟩ := hR.mul_inv_cancel h
    have := congrArg f hs
    rw [map_mul, map_ofNat, map_one, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, zero_mul] at this
    exact absurd this (by decide)

theorem zero_one {R : Type u} [CommRing R] {t : R} (ht : t = 0 ∨ t = 1) :
    ¬ ((∃ f : R →+* ℤ, f t = 0) ∧ ∃ g : R →+* ℤ, g t = 1) := by
  rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  rcases ht with rfl | rfl
  · rw [map_zero] at hg
    exact absurd hg (by decide)
  · rw [map_one] at hf
    exact absurd hf (by decide)

/-- Drill `dev.cat.universal.best-quotient.no-best-clock/rings-with-a-wish`. There is a best ring in the
first and in the third line, and none in the other three. -/
theorem rings_with_a_wish :
    -- the answers
    ((∃ (R : Type v) (_ : CommRing R), BestRing (fun S _ => IsUnit (2 : S)) R) ∧
      (¬ ∃ (R : Type v) (_ : CommRing R), BestRing (fun S _ => (2 : S) = 0 ∨ (3 : S) = 0) R) ∧
      (∃ (R : Type v) (_ : CommRing R) (t : R), BestMarked (fun _ _ s => s ^ 2 = s) R t) ∧
      (¬ ∃ (R : Type v) (_ : CommRing R), BestRing (fun S _ => IsField S) R) ∧
      ¬ ∃ (R : Type v) (_ : CommRing R) (t : R), BestMarked (fun _ _ s => s = 0 ∨ s = 1) R t) ∧
    -- the first line: the fractions whose denominator is a power of `2`
    (IsUnit (2 : Halves) ∧ ∀ (S : Type v) [CommRing S], IsUnit (2 : S) →
      ∃ h : Halves →+* S, ∀ k : Halves →+* S, k = h) ∧
    -- the third line: `ℤ × ℤ` with `(1, 0)`, and the homomorphism `(m, n) ↦ m t + n (1 - t)`
    (((1, 0) : ℤ × ℤ) ^ 2 = (1, 0) ∧ ∀ (S : Type v) [CommRing S] (t : S), t ^ 2 = t →
      ∃ h : ℤ × ℤ →+* S, (h (1, 0) = t ∧ ∀ k : ℤ × ℤ →+* S, k (1, 0) = t → k = h) ∧
        ∀ m n : ℤ, h (m, n) = m * t + n * (1 - t)) ∧
    -- the second line: no ring of this kind leads both to `ℤ/2` and to `ℤ/3`, which are of this kind
    ((∀ (R : Type v) [CommRing R], (2 : R) = 0 ∨ (3 : R) = 0 →
      ¬ (Nonempty (R →+* ZMod 2) ∧ Nonempty (R →+* ZMod 3))) ∧
      (2 : ZMod 2) = 0 ∧ (3 : ZMod 3) = 0) ∧
    -- the fourth line: no field leads both to `ℤ/2` and to `ℚ`, which are fields
    ((∀ (R : Type v) [CommRing R], IsField R → ¬ (Nonempty (R →+* ZMod 2) ∧ Nonempty (R →+* ℚ))) ∧
      IsField (ZMod 2) ∧ IsField ℚ) ∧
    -- the last line: an element `0` or `1` is not sent both to `0` and to `1` in `ℤ`
    ∀ (R : Type v) [CommRing R] (t : R), t = 0 ∨ t = 1 →
      ¬ ((∃ f : R →+* ℤ, f t = 0) ∧ ∃ g : R →+* ℤ, g t = 1) := by
  have halves : IsUnit (2 : Halves) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Halves) (2 : ℤ)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have field2 : IsField (ZMod 2) := Field.toIsField _
  have fieldQ : IsField ℚ := Field.toIsField _
  refine ⟨⟨⟨ULift.{v} Halves, inferInstance, ?_, fun S _ hS => ?_⟩, ?_,
    ⟨ULift.{v} (ℤ × ℤ), inferInstance, ⟨(1, 0)⟩, ?_, fun S _ s hs => ?_⟩, ?_, ?_⟩,
    ⟨halves, fun S _ => halves_best S⟩, ⟨rfl, fun S _ t ht => ⟨split t ht, ⟨?_, split_only t ht⟩,
      fun _ _ => rfl⟩⟩, ⟨fun R _ => two_three, rfl, rfl⟩, ⟨fun R _ => two_rat, field2, fieldQ⟩,
    fun R _ t => zero_one⟩
  · have := halves.map (ULift.ringEquiv.symm.toRingHom : Halves →+* ULift.{v} Halves)
    rwa [map_ofNat] at this
  · obtain ⟨h, only⟩ := halves_best S hS
    refine ⟨h.comp ULift.ringEquiv.toRingHom, fun k => RingHom.ext fun x => ?_⟩
    exact DFunLike.congr_fun (only (k.comp ULift.ringEquiv.symm.toRingHom)) x.down
  · rintro ⟨R, _, hR, best⟩
    obtain ⟨f, -⟩ := best (ULift.{v} (ZMod 2)) (Or.inl rfl)
    obtain ⟨g, -⟩ := best (ULift.{v} (ZMod 3)) (Or.inr rfl)
    exact two_three hR ⟨⟨ULift.ringEquiv.toRingHom.comp f⟩, ⟨ULift.ringEquiv.toRingHom.comp g⟩⟩
  · rfl
  · refine ⟨(split s hs).comp ULift.ringEquiv.toRingHom, ?_, fun k hk => RingHom.ext fun x => ?_⟩
    · change ((1 : ℤ) : S) * s + ((0 : ℤ) : S) * (1 - s) = s
      simp
    · let up : ℤ × ℤ →+* ULift.{v} (ℤ × ℤ) := ULift.ringEquiv.symm.toRingHom
      exact DFunLike.congr_fun (split_only s hs (k.comp up) hk) x.down
  · rintro ⟨R, _, hR, best⟩
    obtain ⟨f, -⟩ := best (ULift.{v} (ZMod 2)) (ULift.ringEquiv.toMulEquiv.isField field2)
    obtain ⟨g, -⟩ := best (ULift.{v} ℚ) (ULift.ringEquiv.toMulEquiv.isField fieldQ)
    exact two_rat hR ⟨⟨ULift.ringEquiv.toRingHom.comp f⟩, ⟨ULift.ringEquiv.toRingHom.comp g⟩⟩
  · rintro ⟨R, _, t, ht, best⟩
    obtain ⟨f, hf, -⟩ := best (ULift.{v} ℤ) 0 (Or.inl rfl)
    obtain ⟨g, hg, -⟩ := best (ULift.{v} ℤ) 1 (Or.inr rfl)
    let down : ULift.{v} ℤ →+* ℤ := ULift.ringEquiv.toRingHom
    exact zero_one ht ⟨⟨down.comp f, congrArg ULift.down hf⟩, ⟨down.comp g, congrArg ULift.down hg⟩⟩
  · change ((1 : ℤ) : S) * t + ((0 : ℤ) : S) * (1 - t) = t
    simp

end Arche.Drills.Items.NoBestClock
