import Arche.Lessons.Next.N8Compact.InfinitelyMany
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# What the new numbers look like

Certificate for `logic.compact.blocks.proof`.
-/

namespace Arche.Lessons.Next.N8Compact.Blocks

open FirstOrder FirstOrder.Language InfinitelyMany

universe u

attribute [local instance low] zeroOf oneOf addOf mulOf ltOf

variable {M : Type u} [arith.Structure M]

/-! ### What can be said by sentences -/

section Laws

variable (h : M ≅[arith] ℕ)
include h

theorem add_comm' (x y : M) : x + y = y + x := by
  simpa [Formula.Realize] using carry h (k := 2)
    (Term.bdEqual (tAdd (fv 0) (fv 1)) (tAdd (fv 1) (fv 0)))
    (by simp [Formula.Realize, Nat.add_comm]) ![x, y]

theorem add_assoc' (x y z : M) : x + y + z = x + (y + z) := by
  simpa [Formula.Realize] using carry h (k := 3)
    (Term.bdEqual (tAdd (tAdd (fv 0) (fv 1)) (fv 2)) (tAdd (fv 0) (tAdd (fv 1) (fv 2))))
    (by simp [Formula.Realize, Nat.add_assoc]) ![x, y, z]

theorem add_zero' (x : M) : x + 0 = x := by
  simpa [Formula.Realize] using carry h (k := 1)
    (Term.bdEqual (tAdd (fv 0) tZero) (fv 0)) (by simp [Formula.Realize]) ![x]

theorem add_lt' (x y z : M) : x < y → x + z < y + z := by
  simpa [Formula.Realize] using carry h (k := 3)
    ((fLt (fv 0) (fv 1)).imp (fLt (tAdd (fv 0) (fv 2)) (tAdd (fv 1) (fv 2))))
    (by simp [Formula.Realize]) ![x, y, z]

/-- If `x + z = y + z`, then `x = y`. -/
theorem cancel' (x y z : M) : x + z = y + z → x = y := by
  simpa [Formula.Realize] using carry h (k := 3)
    ((Term.bdEqual (tAdd (fv 0) (fv 2)) (tAdd (fv 1) (fv 2))).imp (Term.bdEqual (fv 0) (fv 1)))
    (by simp [Formula.Realize]) ![x, y, z]

/-- If `x < y`, then `y = x + z` for some `z ≠ 0`. -/
theorem diff' (x y : M) : x < y → ∃ z, z ≠ 0 ∧ y = x + z := by
  simpa [Formula.Realize, Fin.snoc] using carry h (k := 2)
    ((fLt (fv 0) (fv 1)).imp (BoundedFormula.ex ((Term.bdEqual (Term.var (Sum.inr 0)) tZero).not ⊓
      Term.bdEqual (fv 1) (tAdd (fv 0) (Term.var (Sum.inr 0))))))
    (fun x => by
      have : x 0 < x 1 → ∃ z, z ≠ 0 ∧ x 1 = x 0 + z := fun k => ⟨x 1 - x 0, by omega, by omega⟩
      simpa [Formula.Realize, Fin.snoc] using this) ![x, y]

/-- Every `x ≠ 0` is `y + 1` for some `y`. -/
theorem pred' (x : M) : x ≠ 0 → ∃ y, x = y + 1 := by
  simpa [Formula.Realize, Fin.snoc] using carry h (k := 1)
    ((Term.bdEqual (fv 0) tZero).not.imp
      (BoundedFormula.ex (Term.bdEqual (fv 0) (tAdd (Term.var (Sum.inr 0)) tOne))))
    (fun x => by
      have : x 0 ≠ 0 → ∃ y, x 0 = y + 1 := fun k => ⟨x 0 - 1, by omega⟩
      simpa [Formula.Realize, Fin.snoc] using this) ![x]

/-- Nothing lies between `y` and `y + 1`. -/
theorem gap' (x y : M) : ¬ (y < x ∧ x < y + 1) := by
  simpa [Formula.Realize] using carry h (k := 2)
    (fLt (fv 1) (fv 0) ⊓ fLt (fv 0) (tAdd (fv 1) tOne)).not
    (fun x => by simp [Formula.Realize]) ![x, y]

/-- Every `x` is `y + y` or `y + y + 1` for some `y`. -/
theorem half' (x : M) : ∃ y, x = y + y ∨ x = y + y + 1 := by
  simpa [Formula.Realize, Fin.snoc] using carry h (k := 1)
    (BoundedFormula.ex
      (Term.bdEqual (fv 0) (tAdd (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) ⊔
        Term.bdEqual (fv 0) (tAdd (tAdd (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) tOne)))
    (fun x => by
      have : ∃ y, x 0 = y + y ∨ x 0 = y + y + 1 := ⟨x 0 / 2, by omega⟩
      simpa [Formula.Realize, Fin.snoc] using this) ![x]

end Laws

/-- The rules for sums in `M`. -/
abbrev sums (h : M ≅[arith] ℕ) : AddCommMonoid M where
  add := (· + ·)
  zero := 0
  add_assoc := add_assoc' h
  zero_add x := (add_comm' h 0 x).trans (add_zero' h x)
  add_zero := add_zero' h
  add_comm := add_comm' h
  nsmul := nsmulRec

open scoped Classical in
/-- The order of `M`. -/
noncomputable abbrev order (h : M ≅[arith] ℕ) : LinearOrder M where
  le x y := x < y ∨ x = y
  lt := (· < ·)
  le_refl _ := .inr rfl
  le_trans x y z := by
    rintro (k | rfl) (l | rfl)
    exacts [.inl (lt_trans' h k l), .inl k, .inl l, .inr rfl]
  lt_iff_le_not_ge x y := by
    constructor
    · refine fun k => ⟨.inl k, ?_⟩
      rintro (l | rfl)
      exacts [lt_irrefl' h _ (lt_trans' h k l), lt_irrefl' h _ k]
    · rintro ⟨k | rfl, l⟩
      exacts [k, (l (.inr rfl)).elim]
  le_antisymm x y := by
    rintro (k | rfl) (l | l)
    exacts [(lt_irrefl' h _ (lt_trans' h k l)).elim, l.symm, rfl, rfl]
  le_total x y := by
    rcases lt_total' h x y with k | k | k
    exacts [.inl (.inl k), .inl (.inr k), .inr (.inl k)]
  toDecidableLE := Classical.decRel _

/-! ### Blocks -/

/-- `a` and `b` are near if `b = a + n` or `a = b + n` for some natural number `n`. -/
def Near (a b : M) : Prop := ∃ n : ℕ, b = a + val M n ∨ a = b + val M n

/-- Every element of the block of `a` is below every element of the block of `b`. -/
def Below (a b : M) : Prop := ∀ a' b', Near a a' → Near b b' → a' < b'

section Steps

variable (h : M ≅[arith] ℕ)
include h

/-- The facts on numerals, with the rules of `M` at hand. -/
theorem numerals : (∀ m n, val M (m + n) = val M m + val M n) ∧ val M 0 = 0 ∧
    (∀ m n, val M m < val M n ↔ m < n) :=
  ⟨(part h).2.2.1, rfl, (part h).2.2.2.2.1⟩

/-- Being near is an equivalence relation. -/
theorem near_equivalence : Equivalence (Near (M := M)) := by
  let := sums h
  let := order h
  obtain ⟨ha, h0, hl⟩ := numerals h
  refine ⟨fun a => ⟨0, .inl (add_zero' h a).symm⟩, fun ⟨n, k⟩ => ⟨n, k.symm⟩, ?_⟩
  rintro a b c ⟨m, k⟩ ⟨n, l⟩
  rcases le_total m n with hmn | hmn <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  · rcases k with rfl | rfl <;> rcases l with rfl | l
    · exact ⟨m + (m + d), .inl (by rw [ha m (m + d), add_assoc])⟩
    · refine ⟨d, .inr (cancel' h _ _ (val M m) ?_)⟩
      rw [l, ha, add_assoc, add_comm (val M d)]
    · exact ⟨d, .inl (by rw [ha, add_assoc])⟩
    · exact ⟨m + d + m, .inr (by rw [l, ha (m + d) m, add_assoc])⟩
  · rcases k with rfl | rfl <;> rcases l with rfl | l
    · exact ⟨n + d + n, .inl (by rw [ha (n + d) n, add_assoc])⟩
    · refine ⟨d, .inl (cancel' h _ _ (val M n) ?_)⟩
      rw [← l, ha, add_assoc, add_comm (val M d)]
    · exact ⟨d, .inr (by rw [ha, add_assoc])⟩
    · exact ⟨n + (n + d), .inr (by rw [l, ha n (n + d), add_assoc])⟩

/-- **Step 1**, first claim: the block of `0` is `ℕ`. -/
theorem block_zero (a : M) : Near 0 a ↔ a ∈ Set.range (val M) := by
  let := sums h
  let := order h
  obtain ⟨ha, h0, hl⟩ := numerals h
  constructor
  · rintro ⟨n, k | k⟩
    · exact ⟨n, by rw [k]; exact (zero_add _).symm⟩
    · -- `0 = a + n` is only possible for `a = 0`
      by_contra hn
      have h1 : val M 0 < a := new_large h hn 0
      have h2 : val M 0 + val M n < a + val M n := add_lt' h _ _ _ h1
      rw [← k, ← ha] at h2
      exact absurd ((hl _ 0).1 h2) (by omega)
  · rintro ⟨n, rfl⟩
    exact ⟨n, .inl (zero_add _).symm⟩

theorem new_near {c d : M} (hc : New c) (hd : Near c d) : New d := by
  intro k
  have e := near_equivalence h
  exact hc ((block_zero h c).1 (e.trans ((block_zero h d).2 k) (e.symm hd)))

/-- **Step 1**, second claim: the block of a new `c` is ordered like `ℤ`. It consists of
`…, c - 2, c - 1, c, c + 1, c + 2, …`. -/
theorem block_new {c : M} (hc : New c) :
    ∃ e : ℤ → M, (∀ i j, e i < e j ↔ i < j) ∧ e 0 = c ∧ Set.range e = {x | Near c x} := by
  let := sums h
  let := order h
  obtain ⟨ha, h0, hl⟩ := numerals h
  have h1 : val M 1 = 1 := (part h).2.1
  -- a new element `x` is not `0`, so there is `x - 1`, and it is new too
  have step (x : {x : M // New x}) : ∃ y : {x : M // New x}, x.1 = y.1 + 1 := by
    obtain ⟨y, hy⟩ := pred' h x.1 fun k => x.2 ⟨0, k.symm⟩
    exact ⟨⟨y, new_near h x.2 ⟨1, .inr (by rw [h1]; exact hy)⟩⟩, hy⟩
  choose p hp using step
  -- `d n` is `c - n`
  let d : ℕ → M := fun n => (p^[n] ⟨c, hc⟩).1
  have hd (n : ℕ) : d n = d (n + 1) + 1 := by
    simp only [d, Function.iterate_succ_apply']; exact hp _
  have hdc (n : ℕ) : c = d n + val M n := by
    induction n with
    | zero => exact (add_zero' h c).symm
    | succ n ih => rw [ih, hd n, ha n 1, h1, add_assoc, add_comm 1 (val M n)]
  let e : ℤ → M
    | .ofNat n => c + val M n
    | .negSucc n => d (n + 1)
  have he : ∀ i, e i + 1 = e (i + 1)
    | .ofNat n => (add_assoc c (val M n) 1)
    | .negSucc 0 => ((hd 0).symm.trans (add_zero' h c).symm)
    | .negSucc (n + 1) => (hd (n + 1)).symm
  have lt_succ (x : M) : x < x + 1 := by
    have := add_lt' h (val M 0) (val M 1) x ((hl 0 1).2 one_pos)
    rwa [h1, h0, zero_add, add_comm] at this
  have hmono : StrictMono e := strictMono_int_of_lt_succ fun i => by
    rw [← he i]; exact lt_succ _
  refine ⟨e, fun i j => hmono.lt_iff_lt, add_zero' h c, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨n | n, rfl⟩
    · exact ⟨n, .inl rfl⟩
    · exact ⟨n + 1, .inr (hdc (n + 1))⟩
  · rintro ⟨n, k | k⟩
    · exact ⟨.ofNat n, k.symm⟩
    · -- `x + n = c = d n + n`
      have hx : d n = x := cancel' h _ _ (val M n) ((hdc n).symm.trans k)
      cases n with
      | zero => exact ⟨0, (add_zero' h c).trans hx⟩
      | succ n => exact ⟨.negSucc n, hx⟩

/-- **Step 2.** If `a < b` are not near, then the block of `a` lies entirely below the block of `b`. -/
theorem below_of_lt {a b : M} (hab : a < b) (hn : ¬ Near a b) : Below a b := by
  let := sums h
  let := order h
  have : IsOrderedCancelAddMonoid M := .of_add_lt_add_left fun z x y k => by
    rw [add_comm z, add_comm z]; exact add_lt' h x y z k
  obtain ⟨ha, h0, hl⟩ := numerals h
  obtain ⟨z, -, hz⟩ := diff' h a b hab
  have hznew : New z := by
    rintro ⟨n, rfl⟩
    exact hn ⟨n, .inl hz⟩
  have nonneg (n : ℕ) : 0 ≤ val M n := by
    rw [← h0]
    rcases n.eq_zero_or_pos with rfl | k
    exacts [le_rfl, ((hl 0 n).2 k).le]
  intro a' b' ⟨m, ka⟩ ⟨k, kb⟩
  -- one `n` for both
  let n := m + k
  have h1 : a' ≤ a + val M n := by
    rw [ha m k]
    rcases ka with rfl | rfl
    · exact add_le_add_right (le_add_of_nonneg_right (nonneg k)) a
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (nonneg m)) (add_nonneg (nonneg m) (nonneg k))
  have h2 : b ≤ b' + val M n := by
    rw [ha m k]
    rcases kb with rfl | rfl
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (nonneg k)) (add_nonneg (nonneg m) (nonneg k))
    · exact add_le_add_right (le_add_of_nonneg_left (nonneg m)) b'
  have h3 : a' + val M n < b' + val M n := calc
    a' + val M n ≤ a + val M n + val M n := add_le_add_left h1 _
    _ = a + val M (n + n) := by rw [ha n n, add_assoc]
    _ < a + z := add_lt_add_right (new_large h hznew (n + n)) a
    _ = b := hz.symm
    _ ≤ b' + val M n := h2
  exact lt_of_add_lt_add_right h3

/-- If two blocks are different, then one of them lies entirely below the other. -/
theorem below_or_below {a b : M} (hn : ¬ Near a b) : Below a b ∨ Below b a := by
  have e := near_equivalence h
  rcases lt_total' h a b with k | rfl | k
  · exact .inl (below_of_lt h k hn)
  · exact (hn (e.refl a)).elim
  · exact .inr (below_of_lt h k fun l => hn (e.symm l))

/-- A new `y` added to `x` leads to a larger element that is not near `x`. -/
theorem below_add (x : M) {y : M} (hy : New y) : Below x (x + y) := by
  let := sums h
  have h1 : x < x + y := by
    have := add_lt' h _ _ x (new_large h hy 0)
    rwa [show val M 0 = 0 from rfl, zero_add, add_comm] at this
  refine below_of_lt h h1 ?_
  rintro ⟨n, k | k⟩
  · -- `x + y = x + n`
    exact hy ⟨n, (cancel' h _ _ x (by rw [add_comm y, k, add_comm])).symm⟩
  · -- `x = x + y + n` is larger than `x`
    have h2 : x + y < x + y + val M n ∨ x + y = x + y + val M n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact .inr (add_zero' h _).symm
      · have := add_lt' h _ _ (x + y) (((part h).2.2.2.2.1 0 n).2 hn)
        rw [show val M 0 = 0 from rfl, zero_add, add_comm (val M n)] at this
        exact .inl this
    rw [← k] at h2
    rcases h2 with h2 | h2
    · exact lt_irrefl' h _ (lt_trans' h h1 h2)
    · rw [h2] at h1; exact lt_irrefl' h _ h1

/-- **Step 3.** There is no first and no last block among the new ones. -/
theorem no_first_no_last {c : M} (hc : New c) :
    (∃ d, New d ∧ Below d c) ∧ ∃ d, New d ∧ Below c d := by
  let := sums h
  obtain ⟨ha, h0, hl⟩ := numerals h
  have h1 : val M 1 = 1 := (part h).2.1
  constructor
  · obtain ⟨y, hy⟩ := half' h c
    have hnew : New y := by
      rintro ⟨n, rfl⟩
      rcases hy with hy | hy
      · exact hc ⟨n + n, by rw [ha, hy]⟩
      · exact hc ⟨n + n + 1, by rw [ha, ha, h1, hy]⟩
    refine ⟨y, hnew, ?_⟩
    rcases hy with rfl | rfl
    · exact below_add h y hnew
    · rw [add_assoc]
      exact below_add h y (new_near h hnew ⟨1, .inl (by rw [h1])⟩)
  · have hb := below_add h c hc
    exact ⟨c + c, new_of_lt h hc (hb _ _ ((near_equivalence h).refl _) ((near_equivalence h).refl _)), hb⟩

/-- **Step 4.** Between two blocks there is a third. -/
theorem between {a b : M} (hn : ¬ Near a b) (hab : a < b) :
    ∃ m, Below a m ∧ Below m b := by
  let := sums h
  let := order h
  have : IsOrderedCancelAddMonoid M := .of_add_lt_add_left fun z x y k => by
    rw [add_comm z, add_comm z]; exact add_lt' h x y z k
  obtain ⟨ha, h0, hl⟩ := numerals h
  have h1 : val M 1 = 1 := (part h).2.1
  have pos1 : (0 : M) < 1 := by rw [← h1]; exact (hl 0 1).2 one_pos
  obtain ⟨m, hm⟩ := half' h (a + b)
  -- `a ≤ m ≤ b`
  have ham : a ≤ m := by
    by_contra! k
    have k1 : m + 1 ≤ a := not_lt.1 fun l => gap' h a m ⟨k, l⟩
    have k2 : m + m + 1 < a + b := calc
      m + m + 1 = m + (m + 1) := add_assoc _ _ _
      _ < b + (m + 1) := add_lt_add_left (k.trans hab) _
      _ ≤ b + a := add_le_add_right k1 b
      _ = a + b := add_comm _ _
    rcases hm with hm | hm
    · rw [hm] at k2
      exact absurd (k2.trans (lt_add_of_pos_right _ pos1)) (lt_irrefl _)
    · exact absurd hm k2.ne'
  have hmb : m ≤ b := by
    by_contra! k
    have k2 : a + b < m + m := add_lt_add (hab.trans k) k
    rcases hm with hm | hm
    · exact absurd hm k2.ne
    · rw [hm] at k2
      exact absurd (k2.trans (lt_add_of_pos_right _ pos1)) (lt_irrefl _)
  -- `m` is not `a + n`
  have hma (n : ℕ) : m ≠ a + val M n := by
    rintro rfl
    rcases hm with hm | hm
    · refine hn ⟨n + n, .inl (add_left_cancel (a := a) ?_)⟩
      rw [hm, ha]; abel
    · refine hn ⟨n + n + 1, .inl (add_left_cancel (a := a) ?_)⟩
      rw [hm, ha, ha, h1]; abel
  -- `b` is not `m + n`
  have hbm (n : ℕ) : b ≠ m + val M n := by
    rintro rfl
    rcases hm with hm | hm
    · refine hma n (add_right_cancel (b := m) ?_)
      rw [← hm]; abel
    · -- `a + n = m + 1`, so `m` would be near `a`
      have k : a + val M n = m + 1 := add_right_cancel (b := m) (by
        rw [show m + 1 + m = m + m + 1 by abel, ← hm]; abel)
      cases n with
      | zero =>
        rw [h0, add_zero] at k
        exact absurd ham (not_le.2 (k ▸ lt_add_of_pos_right m pos1))
      | succ n =>
        refine hma n (add_right_cancel (b := (1 : M)) ?_)
        rw [← k, ha, h1, add_assoc]
  -- `m` is near neither of the two
  have e := near_equivalence h
  have large {x y : M} (hxy : x ≤ y) (hne : ∀ n, y ≠ x + val M n) : x < y ∧ ¬ Near x y := by
    have h2 : x ≠ y := fun k => hne 0 (by rw [h0, add_zero, k])
    refine ⟨lt_of_le_of_ne hxy h2, ?_⟩
    rintro ⟨n, k | k⟩
    · exact hne n k
    · have : y ≤ x := by
        rw [k]
        refine le_add_of_nonneg_right ?_
        rw [← h0]
        rcases n.eq_zero_or_pos with rfl | l
        exacts [le_rfl, ((hl 0 n).2 l).le]
      exact h2 (le_antisymm hxy this)
  exact ⟨m, below_of_lt h (large ham hma).1 (large ham hma).2,
    below_of_lt h (large hmb hbm).1 (large hmb hbm).2⟩

end Steps

/-- Certifies `logic.compact.blocks.proof`. `M` is a structure for `+, ·, <, 0, 1` in which the same
sentences are true as in `ℕ`. Being near is an equivalence relation, and the block of `a` is
`{x | Near a x}`. (a) The block of `0` is `ℕ`; the block of every new `c` is ordered like `ℤ`; of two
different blocks one lies entirely below the other. (b) Below and above the block of a new element there
is the block of another new element, and between two different blocks of new elements there is a third. -/
theorem blocks (M : Type u) [arith.Structure M] (h : M ≅[arith] ℕ) :
    Equivalence (Near (M := M)) ∧
    ({x : M | Near 0 x} = Set.range (val M) ∧
      (∀ c : M, New c →
        ∃ e : ℤ → M, (∀ i j, e i < e j ↔ i < j) ∧ Set.range e = {x | Near c x}) ∧
      ∀ a b : M, ¬ Near a b → Below a b ∨ Below b a) ∧
    ((∀ c : M, New c → (∃ d, New d ∧ Below d c) ∧ ∃ d, New d ∧ Below c d) ∧
      ∀ a b : M, New a → New b → ¬ Near a b →
        ∃ m, New m ∧ ((Below a m ∧ Below m b) ∨ (Below b m ∧ Below m a))) := by
  have e := near_equivalence h
  refine ⟨e, ⟨Set.ext (block_zero h), fun c hc => ?_, fun a b => below_or_below h⟩,
    fun c hc => no_first_no_last h hc, fun a b ha hb hn => ?_⟩
  · obtain ⟨f, h1, -, h2⟩ := block_new h hc
    exact ⟨f, h1, h2⟩
  · have key {a b : M} (ha : New a) (hn : ¬ Near a b) (hab : a < b) :
        ∃ m, New m ∧ Below a m ∧ Below m b :=
      let ⟨m, h1, h2⟩ := between h hn hab
      ⟨m, new_of_lt h ha (h1 _ _ (e.refl a) (e.refl m)), h1, h2⟩
    rcases lt_total' h a b with k | rfl | k
    · obtain ⟨m, h1, h2⟩ := key ha hn k
      exact ⟨m, h1, .inl h2⟩
    · exact (hn (e.refl a)).elim
    · obtain ⟨m, h1, h2⟩ := key hb (fun l => hn (e.symm l)) k
      exact ⟨m, h1, .inr h2⟩

end Arche.Lessons.Next.N8Compact.Blocks
