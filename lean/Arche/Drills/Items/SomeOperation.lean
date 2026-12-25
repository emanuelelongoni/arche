import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.SomeOperation

/-!
Certificates for the drills of
`library/drills/dev.grp.order.every-set-a-group.some-operation.yaml`.

A set with an operation is a type `S` with a function `op : S → S → S`, and `op x y` is the product of
`x` and `y`. For sets, `symmDiff A B` is `A △ B`.
-/

/-- Brackets do not matter. -/
def Assoc {S : Type*} (op : S → S → S) : Prop := ∀ x y z, op (op x y) z = op x (op y z)

/-- `e` is an identity on both sides. -/
def IsIdentity {S : Type*} (op : S → S → S) (e : S) : Prop := ∀ x, op e x = x ∧ op x e = x

/-- `S` is a group under `op`: `op` is associative, there is an identity on both sides, and every
element has an inverse on both sides. -/
def IsGroup {S : Type*} (op : S → S → S) : Prop :=
  Assoc op ∧ ∃ e, IsIdentity op e ∧ ∀ a, ∃ b, op a b = e ∧ op b a = e

/-! ### Under other names -/

/-- Drill `names-moved-by-seven`. Let `*` be any operation on the integers with
`(m + 7) * (n + 7) = (m + n) + 7`. Then `7` is an identity and the only one, `3 * 4 = 0`, and `4` is
the inverse of `10` and the only one. In general `x * y = x + y - 7`, and this is a group. The names in
the explanation are right: the numbers `3`, `4`, `0`, `10` have the names `-4`, `-3`, `-7`, `3`. -/
theorem names_moved_by_seven (op : ℤ → ℤ → ℤ) (hop : ∀ m n, op (m + 7) (n + 7) = (m + n) + 7) :
    (∀ e, IsIdentity op e ↔ e = 7) ∧
    op 3 4 = 0 ∧
    (∀ y, (op 10 y = 7 ∧ op y 10 = 7) ↔ y = 4) ∧
    (∀ x y, op x y = x + y - 7) ∧ IsGroup op ∧
    ((3 : ℤ) = -4 + 7 ∧ (4 : ℤ) = -3 + 7 ∧ (-4 : ℤ) + -3 = -7 ∧ (0 : ℤ) = -7 + 7 ∧
      (10 : ℤ) = 3 + 7) := by
  have f : ∀ x y, op x y = x + y - 7 := by
    intro x y
    have h := hop (x - 7) (y - 7)
    rw [sub_add_cancel, sub_add_cancel] at h
    rw [h]; ring
  have id7 : IsIdentity op 7 := fun x => ⟨by rw [f]; ring, by rw [f]; ring⟩
  refine ⟨fun e => ⟨fun h => ?_, ?_⟩, by rw [f]; norm_num, fun y => ?_, f,
    ⟨fun x y z => by simp only [f]; ring, 7, id7,
      fun a => ⟨14 - a, by rw [f]; ring, by rw [f]; ring⟩⟩, by norm_num⟩
  · exact (id7 e).1.symm.trans (h 7).2
  · rintro rfl; exact id7
  · rw [f, f]; omega

/-- The numbering `0, 1, -1, 2, -2, …` of the integers by `0, 1, 2, …`: an odd number `2k - 1` stands
for `k`, and an even number `2k` for `-k`. -/
def number (n : ℕ) : ℤ := if n % 2 = 1 then (n + 1) / 2 else -(n / 2)

/-- The place of an integer in the list `0, 1, -1, 2, -2, …`. -/
def place (k : ℤ) : ℕ := if 0 < k then (2 * k - 1).toNat else (-2 * k).toNat

/-- The operation that `0, 1, 2, …` borrows from the addition of integers. -/
def borrowed (m n : ℕ) : ℕ := place (number m + number n)

theorem place_number (n : ℕ) : place (number n) = n := by
  unfold place number; split_ifs <;> omega

theorem number_place (k : ℤ) : number (place k) = k := by
  unfold place number; split_ifs <;> omega

/-- Drill `a-rule-can-be-written`. For each of the first three sets the operation named in the
explanation is a group, and each is given here by a rule. `0, 1, 2, …` is numbered by the integers as
`0, 1, -1, 2, -2, …`, each integer exactly once, and borrows their addition. The positive real numbers
are a group with multiplication. The sets of real numbers are a group with `A △ B`, which consists of
the numbers that lie in exactly one of `A` and `B`; the empty set is the identity, and each set is its
own inverse. No operation makes the empty set a group. -/
theorem a_rule_can_be_written :
    (IsGroup borrowed ∧ Function.Bijective number ∧
      (∀ m n, number (borrowed m n) = number m + number n) ∧
      (number 0 = 0 ∧ number 1 = 1 ∧ number 2 = -1 ∧ number 3 = 2 ∧ number 4 = -2)) ∧
    IsGroup (fun x y : {r : ℝ // 0 < r} => (⟨x * y, mul_pos x.2 y.2⟩ : {r : ℝ // 0 < r})) ∧
    (IsGroup (fun A B : Set ℝ => symmDiff A B) ∧
      (∀ (A B : Set ℝ) (x : ℝ), x ∈ symmDiff A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)) ∧
      IsIdentity (fun A B : Set ℝ => symmDiff A B) ∅ ∧ ∀ A : Set ℝ, symmDiff A A = ∅) ∧
    (∀ (S : Type*) [IsEmpty S] (op : S → S → S), ¬ IsGroup op) := by
  have nb : ∀ m n, number (borrowed m n) = number m + number n := fun m n => number_place _
  have inj : Function.Injective number := Function.LeftInverse.injective place_number
  have sid : IsIdentity (fun A B : Set ℝ => symmDiff A B) ∅ :=
    fun A => ⟨bot_symmDiff A, symmDiff_bot A⟩
  refine ⟨⟨⟨fun x y z => inj ?_, 0, fun x => ⟨inj ?_, inj ?_⟩,
      fun a => ⟨place (-number a), inj ?_, inj ?_⟩⟩,
      ⟨inj, Function.RightInverse.surjective number_place⟩, nb, by decide⟩,
    ⟨fun x y z => Subtype.ext (mul_assoc _ _ _), ⟨1, one_pos⟩,
      fun x => ⟨Subtype.ext (one_mul _), Subtype.ext (mul_one _)⟩,
      fun a => ⟨⟨(a : ℝ)⁻¹, inv_pos.2 a.2⟩, Subtype.ext (mul_inv_cancel₀ a.2.ne'),
        Subtype.ext (inv_mul_cancel₀ a.2.ne')⟩⟩,
    ⟨⟨fun A B C => symmDiff_assoc A B C, ∅, sid,
      fun A => ⟨A, symmDiff_self A, symmDiff_self A⟩⟩,
      fun A B x => Set.mem_symmDiff, sid, fun A => symmDiff_self A⟩,
    fun S _ op h => ?_⟩
  · simp only [nb]; ring
  · rw [nb, show number 0 = 0 from rfl, zero_add]
  · rw [nb, show number 0 = 0 from rfl, add_zero]
  · rw [nb, number_place, show number 0 = 0 from rfl]; ring
  · rw [nb, number_place, show number 0 = 0 from rfl]; ring
  · obtain ⟨-, e, -⟩ := h
    exact isEmptyElim e

/-! ### The first that counts -/

/-- In a group the equation `a * x = b` has exactly one solution. -/
theorem existsUnique_of_isGroup {S : Type*} {op : S → S → S} (h : IsGroup op) (a b : S) :
    ∃! x, op a x = b := by
  obtain ⟨ha, e, he, hi⟩ := h
  obtain ⟨c, h1, h2⟩ := hi a
  refine ⟨op c b, ?_, fun y hy => ?_⟩
  · change op a (op c b) = b
    rw [← ha, h1, (he b).1]
  · rw [← hy, ← ha, h2, (he y).1]

/-- Drill `digits-and-their-first`. Let `*` be the operation on the digits with `0 * y = y`, and
`x * y = x` if `x ≠ 0`. It is associative. `0 * 3 * 0 * 7 = 3` and `7 * 0 * 3 = 7`, `4 * x = 4` for
every digit `x`, and these are `10` digits. The product of any finite list of digits is the first of
them that is not `0`, and `0` if there is none. In a group the equation `a * x = a` has exactly one
solution, so this is not a group. -/
theorem digits_and_their_first (op : Fin 10 → Fin 10 → Fin 10) (h0 : ∀ y, op 0 y = y)
    (h1 : ∀ x y, x ≠ 0 → op x y = x) :
    Assoc op ∧
    op (op (op 0 3) 0) 7 = 3 ∧
    op (op 7 0) 3 = 7 ∧
    (Finset.univ.filter fun x => op 4 x = 4).card = 10 ∧
    (∀ x, op 4 x = 4) ∧
    (∀ l : List (Fin 10), l.foldr op 0 = (l.find? fun x => x ≠ 0).getD 0) ∧
    (∀ (S : Type*) (o : S → S → S), IsGroup o → ∀ a, ∃! x, o a x = a) ∧
    ¬ IsGroup op := by
  have four : ∀ x, op 4 x = 4 := fun x => h1 4 x (by decide)
  refine ⟨fun x y z => ?_, ?_, ?_, ?_, four, fun l => ?_,
    fun S o h a => existsUnique_of_isGroup h a a, fun h => ?_⟩
  · by_cases hx : x = 0
    · rw [hx, h0, h0]
    · rw [h1 x _ hx, h1 x _ hx, h1 x _ hx]
  · rw [h0, h1 3 _ (by decide), h1 3 _ (by decide)]
  · rw [h1 7 _ (by decide), h1 7 _ (by decide)]
  · rw [Finset.filter_true_of_mem fun x _ => four x]; rfl
  · induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a = 0
      · rw [List.foldr_cons, ha, h0, ih]; simp
      · rw [List.foldr_cons, h1 a _ ha]; simp [ha]
  · exact absurd ((existsUnique_of_isGroup h 4 4).unique (four 0) (four 1)) (by decide)

/-! ### In exactly one of them -/

/-- Drill `sets-as-group-elements`. For `A = {1, 2, 3}`, `B = {3, 4}`, `C = {1, 4, 5}`: `A △ B` is
`{1, 2, 4}` with `3` elements, `(A △ B) △ C` is `{2, 5}` with `2` elements, and among all sets of
numbers `S = A △ C = {2, 3, 4, 5}`, with `4` elements, is the only one with `A △ S = C`. For all sets,
`A △ B` consists of what lies in exactly one of them, `(A △ B) △ C` of what lies in an odd number of the
three, and `A △ A` is empty. -/
theorem sets_as_group_elements :
    (symmDiff ({1, 2, 3} : Finset ℕ) {3, 4} = {1, 2, 4} ∧
      (symmDiff ({1, 2, 3} : Finset ℕ) {3, 4}).card = 3) ∧
    (symmDiff (symmDiff ({1, 2, 3} : Finset ℕ) {3, 4}) {1, 4, 5} = {2, 5} ∧
      (symmDiff (symmDiff ({1, 2, 3} : Finset ℕ) {3, 4}) {1, 4, 5}).card = 2) ∧
    ((∀ S : Set ℕ, symmDiff {1, 2, 3} S = {1, 4, 5} ↔ S = {2, 3, 4, 5}) ∧
      symmDiff ({1, 2, 3} : Finset ℕ) {1, 4, 5} = {2, 3, 4, 5} ∧
      ({2, 3, 4, 5} : Finset ℕ).card = 4) ∧
    (∀ (α : Type*) (A B C : Set α),
      (∀ x, x ∈ symmDiff A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)) ∧
      (∀ x, x ∈ symmDiff (symmDiff A B) C ↔
        (x ∈ A ∧ x ∉ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∉ B ∧ x ∈ C) ∨
          (x ∈ A ∧ x ∈ B ∧ x ∈ C)) ∧
      symmDiff A A = ∅) := by
  have key : symmDiff ({1, 2, 3} : Set ℕ) {1, 4, 5} = {2, 3, 4, 5} := by
    have h : symmDiff ({1, 2, 3} : Finset ℕ) {1, 4, 5} = {2, 3, 4, 5} := by decide
    have := congrArg (fun T : Finset ℕ => (T : Set ℕ)) h
    simpa [Finset.coe_symmDiff] using this
  refine ⟨by decide, by decide, ⟨fun S => ⟨fun h => ?_, ?_⟩, by decide, by decide⟩,
    fun α A B C => ⟨fun x => Set.mem_symmDiff, fun x => ?_, symmDiff_self A⟩⟩
  · rw [← key, ← h, symmDiff_symmDiff_cancel_left]
  · rintro rfl
    rw [← key, symmDiff_symmDiff_cancel_left]
  · simp only [Set.mem_symmDiff]; tauto

/-! ### What was used of the group -/

/-- The relation `r`, read as "comes before", is a well-ordering of the subset `W`: nothing comes
before itself, `r` is transitive on `W`, and every subset of `W` that is not empty has a least
element. -/
def WellOrders {Y : Type*} (W : Set Y) (r : Y → Y → Prop) : Prop :=
  (∀ a ∈ W, ¬ r a a) ∧ (∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, r a b → r b c → r a c) ∧
  ∀ T ⊆ W, T.Nonempty → ∃ m ∈ T, ∀ t ∈ T, t = m ∨ r m t

/-- `w` is `w_x`: the least element of `W` for which `xw` lies in `W`. -/
def IsFirst {Y : Type*} [Group Y] (W : Set Y) (r : Y → Y → Prop) (x w : Y) : Prop :=
  w ∈ W ∧ x * w ∈ W ∧ ∀ w' ∈ W, x * w' ∈ W → w' = w ∨ r w w'

/-- Drill `used-in-the-second-part`. For every group `Y`, every subset `W` with a well-ordering, and
every `x` for which some `xw` with `w` in `W` lies in `W`: there is exactly one `w_x`; from `w ≠ w'`
follows `xw ≠ xw'`; `x = v_x w_x⁻¹`; and an `x'` with the same least element and the same product is
`x`. The third statement can fail: in `S₃` there are such `W` and `x` with `x w_x ≠ w_x x`. The fourth
can fail: in the integers under addition, written here as `Multiplicative ℤ`, let `W` be the positive
integers in their usual order and `x = -1`; then `w_x = 2`, `v_x = 1`, and `x` is not in `W`. -/
theorem used_in_the_second_part :
    (∀ (Y : Type*) [Group Y] (W : Set Y) (r : Y → Y → Prop), WellOrders W r →
      ∀ x : Y, (∃ w ∈ W, x * w ∈ W) →
        (∃! w, IsFirst W r x w) ∧
        (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → x * w ≠ x * w') ∧
        (∀ w, IsFirst W r x w → x = (x * w) * w⁻¹ ∧
          ∀ x', IsFirst W r x' w → x' * w = x * w → x' = x)) ∧
    (∃ (W : Set (Equiv.Perm (Fin 3))) (r : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop)
      (x w : Equiv.Perm (Fin 3)), WellOrders W r ∧ IsFirst W r x w ∧ x * w ≠ w * x) ∧
    (∃ (W : Set (Multiplicative ℤ)) (r : Multiplicative ℤ → Multiplicative ℤ → Prop),
      (∀ n : ℤ, Multiplicative.ofAdd n ∈ W ↔ 1 ≤ n) ∧
      (∀ m n : ℤ, r (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) ↔ m < n) ∧
      WellOrders W r ∧
      IsFirst W r (Multiplicative.ofAdd (-1)) (Multiplicative.ofAdd 2) ∧
      Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 1 ∧
      Multiplicative.ofAdd (-1 : ℤ) ∉ W) := by
  refine ⟨fun Y _ W r hr x hx => ⟨?_, fun w _ w' _ h h' => h (mul_left_cancel h'),
    fun w _ => ⟨(mul_inv_cancel_right x w).symm, fun x' _ h => mul_right_cancel h⟩⟩, ?_, ?_⟩
  · obtain ⟨irr, tr, least⟩ := hr
    obtain ⟨w₀, h1, h2⟩ := hx
    obtain ⟨m, ⟨hm, hm'⟩, hl⟩ := least {w | w ∈ W ∧ x * w ∈ W} (fun _ h => h.1) ⟨w₀, h1, h2⟩
    refine ⟨m, ⟨hm, hm', fun w' h h' => hl w' ⟨h, h'⟩⟩, fun w hw => ?_⟩
    rcases hl w ⟨hw.1, hw.2.1⟩ with h | h
    · exact h
    · rcases hw.2.2 m hm hm' with h' | h'
      · exact h'.symm
      · exact absurd (tr m hm w hw.1 m hm h h') (irr m hm)
  · -- `W = {(1 3), (1 2)(1 3)}` with `(1 3)` first, and `x = (1 2)`.
    let w : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hne : x * w ≠ w := by decide
    refine ⟨{w, x * w}, fun a b => a = w ∧ b = x * w, x, w, ⟨?_, ?_, ?_⟩,
      ⟨Or.inl rfl, Or.inr rfl, ?_⟩, by decide⟩
    · rintro a - ⟨h1, h2⟩
      exact hne (h2.symm.trans h1)
    · rintro a - b - c - ⟨-, h2⟩ ⟨h3, -⟩
      exact absurd (h2.symm.trans h3) hne
    · intro T hT hn
      by_cases h : w ∈ T
      · refine ⟨w, h, fun t ht => ?_⟩
        rcases hT ht with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨rfl, h'⟩
      · obtain ⟨m, hm⟩ := hn
        have only : ∀ t ∈ T, t = x * w := fun t ht =>
          (hT ht).resolve_left fun h' => h (h' ▸ ht)
        exact ⟨m, hm, fun t ht => Or.inl ((only t ht).trans (only m hm).symm)⟩
    · rintro w' (h | h) -
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
  · refine ⟨{n | 1 ≤ n.toAdd}, fun a b => a.toAdd < b.toAdd, fun _ => Iff.rfl,
      fun _ _ => Iff.rfl, ⟨fun a _ => lt_irrefl _, fun a _ b _ c _ => lt_trans, ?_⟩,
      ⟨show (1 : ℤ) ≤ 2 by decide, show (1 : ℤ) ≤ -1 + 2 by decide, ?_⟩, rfl,
      show ¬ (1 : ℤ) ≤ -1 by decide⟩
    · intro T hT hn
      obtain ⟨m, hm, hmin⟩ := WellFounded.has_min
        (measure fun a : Multiplicative ℤ => a.toAdd.toNat).wf T hn
      refine ⟨m, hm, fun t ht => ?_⟩
      have h1 : 1 ≤ t.toAdd := hT ht
      have h2 : 1 ≤ m.toAdd := hT hm
      have h3 : ¬ t.toAdd.toNat < m.toAdd.toNat := hmin t ht
      rcases (show t.toAdd = m.toAdd ∨ m.toAdd < t.toAdd by omega) with h | h
      · exact Or.inl (Multiplicative.toAdd.injective h)
      · exact Or.inr h
    · intro w' _ h
      have h' : (1 : ℤ) ≤ -1 + w'.toAdd := h
      rcases (show w'.toAdd = 2 ∨ 2 < w'.toAdd by omega) with h | h
      · exact Or.inl (Multiplicative.toAdd.injective h)
      · exact Or.inr h

end Arche.Drills.Items.SomeOperation
