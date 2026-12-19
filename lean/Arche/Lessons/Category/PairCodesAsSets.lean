import Arche.Lessons.Category.PairingSchemes
import Arche.Lessons.Category.SizeOfCategories

/-!
What is inside the sets that code pairs, and how a pairing scheme turns two arguments into one
(issue 527). The theorem on Kuratowski's codes needs little of set theory, so `World` lists what is used:
sets with the same members are equal, there is an empty set, and any two sets form an unordered pair.
The assumption that no set is a member of itself is a hypothesis of the two parts that need it.
Mathlib's `ZFSet` is one such world, and the assumption holds there. `ZFSet.pair_inj` is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PairCodesAsSets

universe u v w t

/-- A type of sets with a relation "is a member of", as far as it is used here. -/
structure World (V : Type u) where
  mem : V → V → Prop
  ext : ∀ {a b : V}, (∀ x, mem x a ↔ mem x b) → a = b
  none : V
  mem_none : ∀ x, ¬ mem x none
  two : V → V → V
  mem_two : ∀ {a b x}, mem x (two a b) ↔ x = a ∨ x = b

namespace World

variable {V : Type u} (W : World V)

/-- The set `{a}`. -/
def one (a : V) : V := W.two a a

/-- `k(m, n) = {{m}, {m, n}}`. -/
def k (m n : V) : V := W.two (W.one m) (W.two m n)

/-- `w(m, n) = {{{m}, ∅}, {{n}}}`. -/
def w (m n : V) : V := W.two (W.two (W.one m) W.none) (W.one (W.one n))

/-- The set has exactly one member. -/
def HasOne (s : V) : Prop := ∃ a, ∀ x, W.mem x s ↔ x = a

/-- The set has exactly two members. -/
def HasTwo (s : V) : Prop := ∃ a b, a ≠ b ∧ ∀ x, W.mem x s ↔ x = a ∨ x = b

variable {W}

theorem mem_one {a x : V} : W.mem x (W.one a) ↔ x = a := W.mem_two.trans or_self_iff

theorem one_inj {a b : V} (h : W.one a = W.one b) : a = b :=
  mem_one.mp (h ▸ mem_one.mpr rfl : W.mem a (W.one b))

theorem one_ne_none (a : V) : W.one a ≠ W.none :=
  fun h => W.mem_none a (h ▸ mem_one.mpr rfl)

/-- A set with one member is not a set with two members. -/
theorem counts {a b c : V} (different : b ≠ c) : W.one a ≠ W.two b c := by
  intro h
  have hb : b = a := mem_one.mp (h ▸ W.mem_two.mpr (Or.inl rfl))
  have hc : c = a := mem_one.mp (h ▸ W.mem_two.mpr (Or.inr rfl))
  exact different (hb.trans hc.symm)

/-- cat.pairing.kuratowski.proof, step 1 (count), equal entries. -/
theorem count_equal (m : V) : W.k m m = W.one (W.one m) := rfl

/-- cat.pairing.kuratowski.proof, step 1 (count), different entries. -/
theorem count_different {m n : V} (h : m ≠ n) : W.one m ≠ W.two m n := counts h

/-- cat.pairing.kuratowski.proof, step 2 (first). -/
theorem first (found : ∀ x, ¬ W.mem x x) (m n : V) : ¬ W.mem m (W.k m n) := by
  intro h
  rcases W.mem_two.mp h with e | e
  · have inside : W.mem m (W.one m) := mem_one.mpr rfl
    rw [← e] at inside
    exact found m inside
  · have inside : W.mem m (W.two m n) := W.mem_two.mpr (Or.inl rfl)
    rw [← e] at inside
    exact found m inside

/-- cat.pairing.kuratowski.proof, step 3 (second). -/
theorem second (found : ∀ x, ¬ W.mem x x) (m n : V) : W.mem n (W.k m n) ↔ n = W.one m := by
  constructor
  · intro h
    rcases W.mem_two.mp h with e | e
    · exact e
    · have inside : W.mem n (W.two m n) := W.mem_two.mpr (Or.inr rfl)
      rw [← e] at inside
      exact (found n inside).elim
  · exact fun e => W.mem_two.mpr (Or.inl e)

/-- cat.pairing.kuratowski.proof, step 4 (other). The two members of `w(m, n)` are told apart by counting. -/
theorem other {m n m' n' : V} (h : W.w m n = W.w m' n') : m = m' ∧ n = n' := by
  constructor
  · have inside : W.mem (W.two (W.one m) W.none) (W.w m' n') := h ▸ W.mem_two.mpr (Or.inl rfl)
    rcases W.mem_two.mp inside with e | e
    · have member : W.mem (W.one m) (W.two (W.one m') W.none) := e ▸ W.mem_two.mpr (Or.inl rfl)
      exact one_inj ((W.mem_two.mp member).resolve_right (one_ne_none m))
    · exact (counts (one_ne_none m) e.symm).elim
  · have inside : W.mem (W.one (W.one n)) (W.w m' n') := h ▸ W.mem_two.mpr (Or.inr rfl)
    rcases W.mem_two.mp inside with e | e
    · exact (counts (one_ne_none m') e).elim
    · exact one_inj (one_inj e)

/-- The set `w(m, n)` always has two members. -/
theorem twoMembers (m n : V) : W.two (W.one m) W.none ≠ W.one (W.one n) :=
  fun h => counts (one_ne_none m) h.symm

/-- cat.pairing.kuratowski.proof, step 5 (differ). -/
theorem differ (m n : V) : W.k m n ≠ W.w m n := by
  intro h
  have different : m ≠ n := by
    rintro rfl
    exact counts (twoMembers m m) h
  -- The members with one member.
  have small : W.one m = W.one (W.one n) := by
    have inside : W.mem (W.one m) (W.w m n) := h ▸ W.mem_two.mpr (Or.inl rfl)
    exact (W.mem_two.mp inside).resolve_left (counts (one_ne_none m))
  -- The members with two members.
  have large : W.two m n = W.two (W.one m) W.none := by
    have inside : W.mem (W.two m n) (W.w m n) := h ▸ W.mem_two.mpr (Or.inr rfl)
    exact (W.mem_two.mp inside).resolve_right fun e => counts different e.symm
  have value : m = W.one n := one_inj small
  have member : W.mem m (W.two (W.one m) W.none) := large ▸ W.mem_two.mpr (Or.inl rfl)
  have self : m = W.one m :=
    (W.mem_two.mp member).resolve_right fun e => one_ne_none n (value.symm.trans e)
  exact different (one_inj (self.symm.trans value))

end World

open World

/-- The sets of Mathlib's model of set theory. -/
noncomputable def zf : World ZFSet.{u} where
  mem := (· ∈ ·)
  ext h := ZFSet.ext h
  none := ∅
  mem_none := ZFSet.notMem_empty
  two a b := {a, b}
  mem_two := ZFSet.mem_pair

/-- In `ZFSet` no set is a member of itself, and `k` is the code of cat.size.graph-codes. -/
theorem inZF : (∀ x : ZFSet.{u}, ¬ zf.mem x x) ∧
    (∀ m n : ZFSet.{u}, zf.k m n = SizeOfCategories.kpair m n) ∧
    SizeOfCategories.IsPairing (zf.{u}).k ∧ SizeOfCategories.IsPairing (zf.{u}).w := by
  have same (m n : ZFSet.{u}) : zf.k m n = SizeOfCategories.kpair m n := by
    have single : zf.one m = {m} :=
      ZFSet.ext fun x => (mem_one (W := zf)).trans ZFSet.mem_singleton.symm
    exact congrArg (fun s : ZFSet.{u} => ({s, {m, n}} : ZFSet.{u})) single
  refine ⟨ZFSet.mem_irrefl, same, fun m n m' n' h => ?_, fun m n m' n' h => other h⟩
  exact SizeOfCategories.kuratowski m n m' n' ((same m n).symm.trans (h.trans (same m' n')))

/-- cat.pairing.kuratowski, parts 1 to 4, the example, the remark that the two rules can agree for
different pairs, the remark on the assumption, and the model. -/
theorem kuratowski :
    (∀ {V : Type u} (W : World V) (m n : V),
      ((m ≠ n → W.HasTwo (W.k m n)) ∧ (m = n → W.HasOne (W.k m n))) ∧
      ((∀ x, ¬ W.mem x x) → ¬ W.mem m (W.k m n)) ∧
      ((∀ x, ¬ W.mem x x) → (W.mem n (W.k m n) ↔ n = W.one m)) ∧
      ((∀ m' n', W.w m n = W.w m' n' → m = m' ∧ n = n') ∧ W.k m n ≠ W.w m n)) ∧
    -- The example with 0, 1 and 2.
    (∀ {V : Type u} (W : World V), let zero := W.none; let one := W.one zero; let two := W.two zero one
      W.k zero one = W.two one two ∧ W.mem one (W.k zero one) ∧ ¬ W.mem zero (W.k zero one) ∧
      W.mem two (W.k zero one) ∧ two ≠ zero ∧ two ≠ one) ∧
    (∀ {V : Type u} (W : World V) (m : V), W.k (W.one m) W.none = W.w m m) ∧
    (∀ {V : Type u} (W : World V) (m : V), m = W.one m → W.k m m = m ∧ W.mem m (W.k m m)) ∧
    ((∀ x : ZFSet.{u}, ¬ zf.mem x x) ∧ (∀ m n : ZFSet.{u}, zf.k m n = SizeOfCategories.kpair m n) ∧
      SizeOfCategories.IsPairing (zf.{u}).k ∧ SizeOfCategories.IsPairing (zf.{u}).w) := by
  refine ⟨fun W m n => ⟨⟨fun h => ⟨_, _, count_different h, fun x => W.mem_two⟩, ?_⟩,
      fun found => first found m n, fun found => second found m n, fun m' n' => other, differ m n⟩,
    fun W => ?_, fun W m => ?_, fun W m h => ?_, inZF⟩
  · rintro rfl
    exact ⟨_, fun x => mem_one⟩
  · have positive : W.one W.none ≠ W.none := one_ne_none _
    have large (a) : W.two W.none a ≠ W.none :=
      fun h => W.mem_none W.none ((congrArg (W.mem W.none) h).mp (W.mem_two.mpr (Or.inl rfl)))
    refine ⟨rfl, W.mem_two.mpr (Or.inl rfl), fun h => ?_, W.mem_two.mpr (Or.inr rfl), large _,
      fun h => counts positive.symm h.symm⟩
    exact (W.mem_two.mp h).elim (fun e => positive e.symm) fun e => large _ e.symm
  · refine W.ext fun x => W.mem_two.trans (or_comm.trans W.mem_two.symm)
  · have loop : W.k m m = m := by
      calc
        W.k m m = W.one (W.one m) := rfl
        _ = W.one m := congrArg W.one h.symm
        _ = m := h.symm
    exact ⟨loop, W.mem_two.mpr (Or.inl h)⟩

/-! ### Two arguments in one -/

open PairingSchemes

variable {X : Type u} {Y : Type v} {O : Type w} {Z : Type t} {pr : X → Y → O} {π₁ : O → X} {π₂ : O → Y}

/-- cat.pairing.two-arguments.proof, step 1 (exists). -/
theorem exists_one (h : IsScheme pr π₁ π₂) (c : X → Y → Z) (x : X) (y : Y) :
    c (π₁ (pr x y)) (π₂ (pr x y)) = c x y := by rw [h.left, h.right]

/-- cat.pairing.two-arguments.proof, step 2 (unique). -/
theorem only_one (h : IsScheme pr π₁ π₂) (c : X → Y → Z) (d : O → Z) (hd : ∀ x y, d (pr x y) = c x y) :
    d = fun o => c (π₁ o) (π₂ o) := by
  funext o
  calc
    d o = d (pr (π₁ o) (π₂ o)) := by rw [h.code]
    _ = c (π₁ o) (π₂ o) := hd _ _

/-- cat.pairing.two-arguments: the theorem, the example, and the remark on rule (II). -/
theorem twoArguments :
    (∀ {X : Type u} {Y : Type v} {O : Type w} {Z : Type t} {pr : X → Y → O} {π₁ : O → X} {π₂ : O → Y},
      IsScheme pr π₁ π₂ → ∀ c : X → Y → Z,
        (∀ x y, c (π₁ (pr x y)) (π₂ (pr x y)) = c x y) ∧
        ∀ d : O → Z, (∀ x y, d (pr x y) = c x y) → d = fun o => c (π₁ o) (π₂ o)) ∧
    (∃ d : Values powers → ℕ, (∀ m n, d (encode powers m n) = m + n) ∧
      powers 3 2 = 72 ∧ d (encode powers 3 2) = 5) ∧
    ∀ {X : Type u} {Y : Type v} {O : Type w} {Z : Type t} (pr : X → Y → O) (o : O), (∀ x y, pr x y ≠ o) →
      ∀ z z' : Z, z ≠ z' → ∀ d : O → Z, ∃ d' : O → Z, d' ≠ d ∧ ∀ x y, d' (pr x y) = d (pr x y) := by
  classical
  refine ⟨fun h c => ⟨exists_one h c, only_one h c⟩, ?_, fun pr o ho z z' different d => ?_⟩
  · obtain ⟨π₁, π₂, scheme, _⟩ := numberCodes.{0}.1
    exact ⟨fun o => π₁ o + π₂ o, exists_one scheme (· + ·), numberCodes.{0}.2.1,
      exists_one scheme (· + ·) 3 2⟩
  · obtain ⟨z₀, hz⟩ : ∃ z₀, z₀ ≠ d o := by
      by_cases h : z = d o
      · exact ⟨z', fun e => different (h.trans e.symm)⟩
      · exact ⟨z, h⟩
    refine ⟨Function.update d o z₀, fun same => hz ?_, fun x y => Function.update_of_ne (ho x y) _ _⟩
    rw [← same, Function.update_self]

end Arche.Lessons.Category.PairCodesAsSets
