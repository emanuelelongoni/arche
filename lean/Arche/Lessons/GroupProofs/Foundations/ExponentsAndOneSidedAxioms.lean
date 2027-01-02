import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Neutral elements, one-sided axioms, the laws of exponents and the one-step subgroup test

Certificates for five proofs from the first consequences of the group axioms. The powers of the
laws of exponents are defined here from the product, by the recursion of the text, so that no law
of exponents of Mathlib enters the argument.
-/

namespace Arche.Lessons.GroupProofs.Foundations.ExponentsAndOneSidedAxioms

/-! ### A left and a right neutral element are equal -/

/-- `l` is left neutral for the operation `op`. -/
def LeftNeutral {A : Type*} (op : A → A → A) (l : A) : Prop := ∀ a, op l a = a

/-- `r` is right neutral for the operation `op`. -/
def RightNeutral {A : Type*} (op : A → A → A) (r : A) : Prop := ∀ a, op a r = a

/-- Atom `grp.foundations.neutral-element-unique.proof-evaluate-the-product-of-the-two`.
The product `op l r` is read twice, and the two consequences are drawn from `l = r`. -/
theorem neutralElementUnique {A : Type*} (op : A → A → A) :
    (∀ l r, LeftNeutral op l → RightNeutral op r → l = r) ∧
    (∀ e e', LeftNeutral op e ∧ RightNeutral op e → LeftNeutral op e' ∧ RightNeutral op e' →
      e = e') ∧
    (∀ l r, LeftNeutral op l → RightNeutral op r →
      l = r ∧ (LeftNeutral op l ∧ RightNeutral op l) ∧
      (∀ l', LeftNeutral op l' → l' = l) ∧ (∀ r', RightNeutral op r' → r' = l) ∧
      ∀ e, LeftNeutral op e ∧ RightNeutral op e → e = l) := by
  have key : ∀ l r, LeftNeutral op l → RightNeutral op r → l = r := by
    intro l r hl hr
    have h1 : op l r = r := hl r
    have h2 : op l r = l := hr l
    exact h2.symm.trans h1
  refine ⟨key, fun e e' he he' => key e e' he.1 he'.2, fun l r hl hr => ?_⟩
  have hlr := key l r hl hr
  refine ⟨hlr, ⟨hl, hlr ▸ hr⟩, fun l' hl' => (key l' r hl' hr).trans hlr.symm,
    fun r' hr' => (key l r' hl hr').symm, fun e he => (key e r he.1 hr).trans hlr.symm⟩

/-! ### One-sided axioms -/

/-- `e` is a left identity and every element has a left inverse with respect to `e`. -/
def LeftAxioms (S : Type*) [Semigroup S] (e : S) : Prop :=
  (∀ x : S, e * x = x) ∧ ∀ a : S, ∃ b, b * a = e

/-- `e` is a right identity and every element has a right inverse with respect to `e`. -/
def RightAxioms (S : Type*) [Semigroup S] (e : S) : Prop :=
  (∀ x : S, x * e = x) ∧ ∀ a : S, ∃ b, a * b = e

/-- The semigroup `S` is a group with identity `e`: some group structure on `S` has the product of
`S` and the identity `e`. -/
def IsGroupWith (S : Type*) [I : Semigroup S] (e : S) : Prop :=
  ∃ G : Group S, (∀ a b : S, G.mul a b = I.mul a b) ∧ G.one = e

/-- The whole statement of the theorem on one-sided axioms. -/
def OneSidedAxiomsClaim.{u} : Prop :=
  (∀ (S : Type u) [Semigroup S] (e : S), LeftAxioms S e →
    IsGroupWith S e ∧ (∀ x : S, e * x = x ∧ x * e = x) ∧ ∀ a b : S, b * a = e → a * b = e) ∧
  (∀ (S : Type u) [Semigroup S] (e : S), RightAxioms S e →
    IsGroupWith S e ∧ (∀ x : S, e * x = x ∧ x * e = x) ∧ ∀ a b : S, a * b = e → b * a = e) ∧
  (∀ (G : Type u) [Group G], LeftAxioms G 1 ∧ ∀ a : G, a⁻¹ * a = 1) ∧
  (∀ (S : Type u) [Semigroup S], (∃ e, IsGroupWith S e) ↔ ∃ e, LeftAxioms S e) ∧
  ∃ (T : Type) (_ : Semigroup T) (e : T),
    (∀ x : T, e * x = x) ∧ (∀ a : T, ∃ b, a * b = e) ∧ ¬ ∃ e', IsGroupWith T e'

/-- Two-sided identity and inverses in a semigroup are the axioms of a group. -/
theorem isGroupWith_of_twoSided {S : Type*} [Semigroup S] {e : S} (hl : ∀ x : S, e * x = x)
    (hr : ∀ x : S, x * e = x) (hi : ∀ a : S, ∃ b, b * a = e) : IsGroupWith S e := by
  choose i hi using hi
  let G : Group S :=
    { (inferInstance : Semigroup S) with
      one := e
      one_mul := hl
      mul_one := hr
      inv := i
      inv_mul_cancel := hi }
  exact ⟨G, fun _ _ => rfl, rfl⟩

/-- A group satisfies the left-hand axioms, for the product it was built on. -/
theorem leftAxioms_of_isGroupWith {S : Type*} [I : Semigroup S] {e : S} (h : IsGroupWith S e) :
    LeftAxioms S e := by
  obtain ⟨G, hm, he⟩ := h
  subst he
  exact ⟨fun x => (hm G.one x).symm.trans (G.one_mul x),
    fun a => ⟨G.inv a, (hm (G.inv a) a).symm.trans (G.inv_mul_cancel a)⟩⟩

/-- The operation `a ∘ b = b` on two elements: a left identity and right inverses, but no group. -/
theorem leftIdentityRightInverses :
    ∃ (T : Type) (_ : Semigroup T) (e : T),
      (∀ x : T, e * x = x) ∧ (∀ a : T, ∃ b, a * b = e) ∧ ¬ ∃ e', IsGroupWith T e' := by
  let I : Semigroup Bool := { mul := fun _ b => b, mul_assoc := fun _ _ _ => rfl }
  refine ⟨Bool, I, true, fun _ => rfl, fun _ => ⟨true, rfl⟩, ?_⟩
  rintro ⟨e', h⟩
  obtain ⟨b, hb⟩ := (leftAxioms_of_isGroupWith h).2 (!e')
  have hb' : (!e') = e' := hb
  cases e' <;> simp at hb'

/-- The reversed operation `a ∘ b = b * a`. -/
@[reducible] def reversed (S : Type*) [Semigroup S] : Semigroup S where
  mul a b := b * a
  mul_assoc a b c := (mul_assoc c b a).symm

/-- From the left-hand case for every semigroup, the whole theorem: the right-hand case is the
left-hand case for the reversed operation. -/
theorem claim_of_left.{u}
    (left : ∀ (S : Type u) [Semigroup S] (e : S), LeftAxioms S e →
      (∀ a b : S, b * a = e → a * b = e) ∧ ∀ x : S, x * e = x) : OneSidedAxiomsClaim.{u} := by
  refine ⟨fun S _ e h => ?_, fun S _ e h => ?_, fun G _ => ⟨⟨one_mul, fun a => ⟨a⁻¹, ?_⟩⟩, ?_⟩,
    fun S _ => ⟨fun ⟨e, h⟩ => ⟨e, leftAxioms_of_isGroupWith h⟩, fun ⟨e, h⟩ => ⟨e, ?_⟩⟩,
    leftIdentityRightInverses⟩
  · obtain ⟨hinv, hid⟩ := left S e h
    exact ⟨isGroupWith_of_twoSided h.1 hid h.2, fun x => ⟨h.1 x, hid x⟩, hinv⟩
  · have hR : @LeftAxioms S (reversed S) e := ⟨h.1, h.2⟩
    obtain ⟨hinv, hid⟩ := @left S (reversed S) e hR
    have hid' : ∀ x : S, e * x = x := hid
    have hinv' : ∀ a b : S, a * b = e → b * a = e := hinv
    refine ⟨isGroupWith_of_twoSided hid' h.1 fun a => ?_, fun x => ⟨hid' x, h.1 x⟩, hinv'⟩
    obtain ⟨b, hb⟩ := h.2 a
    exact ⟨b, hinv' a b hb⟩
  · exact inv_mul_cancel a
  · exact inv_mul_cancel
  · exact isGroupWith_of_twoSided h.1 (left S e h).2 h.2

/-- Atom `grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse`.
With `b * a = e` and `c * b = e`, the product `(c * b) * (a * b)` is evaluated in two ways. -/
theorem oneSidedAxioms_leftInverseOfLeftInverse.{u} : OneSidedAxiomsClaim.{u} := by
  refine claim_of_left fun S _ e h => ?_
  obtain ⟨he, hi⟩ := h
  have hinv : ∀ a b : S, b * a = e → a * b = e := by
    intro a b hba
    obtain ⟨c, hcb⟩ := hi b
    calc a * b = e * (a * b) := (he _).symm
      _ = (c * b) * (a * b) := by rw [hcb]
      _ = c * ((b * a) * b) := by simp only [mul_assoc]
      _ = c * (e * b) := by rw [hba]
      _ = c * b := by rw [he]
      _ = e := hcb
  refine ⟨hinv, fun a => ?_⟩
  obtain ⟨b, hba⟩ := hi a
  calc a * e = a * (b * a) := by rw [hba]
    _ = (a * b) * a := (mul_assoc _ _ _).symm
    _ = e * a := by rw [hinv a b hba]
    _ = a := he a

/-- Atom `grp.foundations.one-sided-axioms.proof-only-idempotent-is-the-identity`.
The only `x` with `x * x = x` is `e`, and `a * b` is equal to its own square if `b * a = e`. -/
theorem oneSidedAxioms_onlyIdempotent.{u} : OneSidedAxiomsClaim.{u} := by
  refine claim_of_left fun S _ e h => ?_
  obtain ⟨he, hi⟩ := h
  have idem : ∀ x : S, x * x = x → x = e := by
    intro x hx
    obtain ⟨y, hy⟩ := hi x
    calc x = e * x := (he x).symm
      _ = (y * x) * x := by rw [hy]
      _ = y * (x * x) := mul_assoc _ _ _
      _ = y * x := by rw [hx]
      _ = e := hy
  have hinv : ∀ a b : S, b * a = e → a * b = e := by
    intro a b hba
    apply idem
    calc (a * b) * (a * b) = a * ((b * a) * b) := by simp only [mul_assoc]
      _ = a * (e * b) := by rw [hba]
      _ = a * b := by rw [he]
  refine ⟨hinv, fun a => ?_⟩
  obtain ⟨b, hba⟩ := hi a
  calc a * e = a * (b * a) := by rw [hba]
    _ = (a * b) * a := (mul_assoc _ _ _).symm
    _ = e * a := by rw [hinv a b hba]
    _ = a := he a

/-! ### The laws of exponents -/

section Exponents

variable {G : Type*} [Group G]

/-- `a ^ n` for `n ≥ 0`: `a ^ 0 = 1` and `a ^ (n + 1) = a ^ n * a`. -/
def natPower (a : G) : ℕ → G
  | 0 => 1
  | n + 1 => natPower a n * a

/-- `a ^ n` for an integer `n`; for `n = -k` with `k ≥ 1` it is the `k`-th power of `a⁻¹`. -/
def intPower (a : G) : ℤ → G
  | Int.ofNat n => natPower a n
  | Int.negSucc k => natPower a⁻¹ (k + 1)

/-- The definition for non-positive exponents: `a ^ (-k)` is the `k`-th power of `a⁻¹`. -/
theorem intPower_neg_natCast (a : G) (k : ℕ) : intPower a (-(k : ℤ)) = natPower a⁻¹ k := by
  cases k with
  | zero => rfl
  | succ k => rfl

/-- Step 1, first identity: multiplying by `a` moves the exponent up by one. -/
theorem intPower_mul_self (a : G) (n : ℤ) : intPower a n * a = intPower a (n + 1) := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ : (∃ k : ℕ, n = k) ∨ ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := by
    rcases n with k | k
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  · rfl
  · have h : (-((k + 1 : ℕ) : ℤ) + 1) = -(k : ℤ) := by push_cast; ring
    rw [h, intPower_neg_natCast, intPower_neg_natCast]
    change natPower a⁻¹ k * a⁻¹ * a = _
    rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Step 1, second identity: multiplying by `a⁻¹` moves the exponent down by one. -/
theorem intPower_mul_inv (a : G) (n : ℤ) : intPower a n * a⁻¹ = intPower a (n - 1) := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ : (∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ)) ∨ ∃ k : ℕ, n = -(k : ℤ) := by
    rcases n with (_ | k) | k
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k + 1, rfl⟩
  · have h : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
    rw [h]
    change natPower a k * a * a⁻¹ = natPower a k
    rw [mul_assoc, mul_inv_cancel, mul_one]
  · have h : (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h, intPower_neg_natCast, intPower_neg_natCast]
    rfl

/-- Step 2: induction on `n`, upwards and downwards from `0`. -/
theorem intPower_add (a : G) (m n : ℤ) : intPower a m * intPower a n = intPower a (m + n) := by
  induction n using Int.induction_on with
  | zero => rw [add_zero]; exact mul_one _
  | succ n ih => rw [← intPower_mul_self, ← mul_assoc, ih, intPower_mul_self, add_assoc]
  | pred n ih => rw [← intPower_mul_inv, ← mul_assoc, ih, intPower_mul_inv, add_sub_assoc]

/-- Step 3: `a ^ (-n)` is a left inverse of `a ^ n`. -/
theorem intPower_neg (a : G) (n : ℤ) : (intPower a n)⁻¹ = intPower a (-n) := by
  have h : intPower a (-n) * intPower a n = 1 := by
    rw [intPower_add, neg_add_cancel]; rfl
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- Step 4 for non-negative exponents. -/
theorem intPower_mul_natCast (a : G) (m : ℤ) (n : ℕ) :
    intPower (intPower a m) n = intPower a (m * n) := by
  induction n with
  | zero => rw [Nat.cast_zero, mul_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, ← intPower_mul_self, ih, intPower_add, mul_add, mul_one]

/-- Step 4: the negative exponents follow by Step 3, used twice. -/
theorem intPower_mul (a : G) (m n : ℤ) : intPower (intPower a m) n = intPower a (m * n) := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact intPower_mul_natCast a m k
  · rw [← intPower_neg, intPower_mul_natCast, intPower_neg, mul_neg]

/-- Step 5 for non-negative exponents. -/
theorem natPower_mul_of_comm {a b : G} (h : a * b = b * a) (n : ℕ) :
    natPower (a * b) n = natPower a n * natPower b n := by
  have comm : ∀ k, a * natPower b k = natPower b k * a := by
    intro k
    induction k with
    | zero => exact (mul_one a).trans (one_mul a).symm
    | succ k ih =>
      change a * (natPower b k * b) = natPower b k * b * a
      rw [← mul_assoc, ih, mul_assoc, h, mul_assoc]
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih =>
    change natPower (a * b) n * (a * b) = natPower a n * a * (natPower b n * b)
    calc natPower (a * b) n * (a * b) = natPower a n * (natPower b n * a) * b := by
          rw [ih]; simp only [mul_assoc]
      _ = natPower a n * a * (natPower b n * b) := by rw [← comm]; simp only [mul_assoc]

/-- Step 5: the negative exponents follow from the commuting pair `a⁻¹`, `b⁻¹`. -/
theorem intPower_mul_of_comm {a b : G} (h : a * b = b * a) (n : ℤ) :
    intPower (a * b) n = intPower a n * intPower b n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact natPower_mul_of_comm h k
  · have h' : a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := by rw [← mul_inv_rev, ← h, mul_inv_rev]
    simp only [intPower_neg_natCast]
    rw [← natPower_mul_of_comm h' k, ← mul_inv_rev, h]

/-- The powers defined here are the integer powers of Mathlib. -/
theorem intPower_eq_zpow (a : G) (n : ℤ) : intPower a n = a ^ n := by
  induction n using Int.induction_on with
  | zero => exact (zpow_zero a).symm
  | succ n ih => rw [← intPower_mul_self, ih, zpow_add_one]
  | pred n ih => rw [← intPower_mul_inv, ih, zpow_sub_one]

end Exponents

/-- Atom `grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one`.
Step 1 shifts the exponent by one, and the laws follow by the inductions of Steps 2 to 5. -/
theorem lawsOfExponents :
    (∀ (G : Type*) [Group G] (a b : G) (m n : ℤ),
      intPower a m * intPower a n = intPower a (m + n) ∧
      (intPower a n)⁻¹ = intPower a (-n) ∧
      intPower (intPower a m) n = intPower a (m * n) ∧
      (a * b = b * a → intPower (a * b) n = intPower a n * intPower b n) ∧
      intPower a m * intPower a n = intPower a n * intPower a m ∧
      intPower a n = a ^ n) ∧
    ∃ a b : Equiv.Perm (Fin 3), intPower (a * b) 2 ≠ intPower a 2 * intPower b 2 := by
  refine ⟨fun G _ a b m n => ⟨intPower_add a m n, intPower_neg a n, intPower_mul a m n,
    fun h => intPower_mul_of_comm h n, ?_, intPower_eq_zpow a n⟩,
    Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  · rw [intPower_add, add_comm, intPower_add]
  · simp only [intPower_eq_zpow]
    decide

/-! ### The one-step subgroup test -/

/-- `H` is closed under the product of `G` and is a group under the restricted product. -/
def IsSubgroupSet {G : Type*} [Group G] (H : Set G) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) ∧
    ∃ S : Group H, ∀ x y : H, ((S.mul x y : H) : G) = (x : G) * (y : G)

/-- Atom `grp.foundations.one-step-subgroup-test.proof`.
The test gives first `1`, then inverses, then products; the last clause identifies the subsets
in question with the subgroups of Mathlib. -/
theorem oneStepSubgroupTest {G : Type*} [Group G] (H : Set G) :
    (IsSubgroupSet H ↔ H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a * b⁻¹ ∈ H) ∧
    (IsSubgroupSet H ↔ ∃ K : Subgroup G, (K : Set G) = H) := by
  have toTest : IsSubgroupSet H → H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a * b⁻¹ ∈ H := by
    rintro ⟨hmul, S, hS⟩
    have h1 : ((S.one : H) : G) = 1 := by
      have h := hS S.one S.one
      rw [show S.mul S.one S.one = S.one from S.one_mul S.one] at h
      exact mul_eq_left.mp h.symm
    refine ⟨⟨_, S.one.2⟩, fun a ha b hb => hmul a ha _ ?_⟩
    have h := hS (S.inv ⟨b, hb⟩) ⟨b, hb⟩
    rw [show S.mul (S.inv ⟨b, hb⟩) ⟨b, hb⟩ = S.one from S.inv_mul_cancel ⟨b, hb⟩, h1] at h
    rw [← eq_inv_of_mul_eq_one_left h.symm]
    exact (S.inv ⟨b, hb⟩).2
  have toSubgroup : (H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a * b⁻¹ ∈ H) →
      ∃ K : Subgroup G, (K : Set G) = H := by
    rintro ⟨⟨h, hh⟩, test⟩
    have one : (1 : G) ∈ H := by simpa using test h hh h hh
    have inv : ∀ b ∈ H, b⁻¹ ∈ H := fun b hb => by simpa using test 1 one b hb
    have mul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := fun a ha b hb => by
      simpa using test a ha b⁻¹ (inv b hb)
    exact ⟨{ carrier := H, one_mem' := one, mul_mem' := fun {a b} ha hb => mul a ha b hb,
             inv_mem' := fun {b} hb => inv b hb }, rfl⟩
  have ofSubgroup : (∃ K : Subgroup G, (K : Set G) = H) → IsSubgroupSet H := by
    rintro ⟨K, rfl⟩
    exact ⟨fun a ha b hb => K.mul_mem ha hb, (inferInstance : Group K), fun _ _ => rfl⟩
  exact ⟨⟨toTest, fun h => ofSubgroup (toSubgroup h)⟩,
    ⟨fun h => toSubgroup (toTest h), ofSubgroup⟩⟩

end Arche.Lessons.GroupProofs.Foundations.ExponentsAndOneSidedAxioms
