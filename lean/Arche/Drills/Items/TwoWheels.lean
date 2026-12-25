import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for the fixed drills of `dev.grp.products.crt.two-wheels`. The residues modulo `n`
under addition are `ZMod n`. Where they stand beside a group written with a product they are
`Multiplicative (ZMod n)`, the same group with the addition written as a product. -/

namespace Arche.Drills.Items.TwoWheels

/-! ### The order of a pair -/

/-- The order of the residue of `a` modulo `n`, for `a` and `n` greater than `0`. -/
theorem order_residue (n a : ℕ) (hn : n ≠ 0) : addOrderOf (a : ZMod n) = n / n.gcd a :=
  ZMod.addOrderOf_coe a hn

/-- Drill `order-of-a-pair`. The orders of the four pairs are `24`, `3`, `4` and `42`. The entries
have the orders `6` and `8`, `3` and `3`, `2` and `4`, `14` and `21`. In all groups the order of a
pair is the least common multiple of the orders of the entries, if these are finite. In `C 9` the
least multiple of `6` that is `0` is the third. -/
theorem order_of_a_pair :
    (addOrderOf ((2, 3) : ZMod 12 × ZMod 8) = 24 ∧
      addOrderOf ((6, 10) : ZMod 9 × ZMod 15) = 3 ∧
      orderOf ((Equiv.swap 0 1, Multiplicative.ofAdd 1) :
        Equiv.Perm (Fin 3) × Multiplicative (ZMod 4)) = 4 ∧
      addOrderOf ((1, 1) : ZMod 14 × ZMod 21) = 42) ∧
    (addOrderOf (2 : ZMod 12) = 6 ∧ addOrderOf (3 : ZMod 8) = 8) ∧
    (addOrderOf (6 : ZMod 9) = 3 ∧ addOrderOf (10 : ZMod 15) = 3) ∧
    (orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4) ∧
    (addOrderOf (1 : ZMod 14) = 14 ∧ addOrderOf (1 : ZMod 21) = 21) ∧
    (∀ (G H : Type*) [Group G] [Group H] (g : G) (h : H), IsOfFinOrder g → IsOfFinOrder h →
      orderOf (g, h) = (orderOf g).lcm (orderOf h)) ∧
    IsLeast {m : ℕ | 0 < m ∧ 6 ∣ m ∧ 9 ∣ m} 18 := by
  have a1 : addOrderOf (2 : ZMod 12) = 6 := order_residue 12 2 (by decide)
  have a2 : addOrderOf (3 : ZMod 8) = 8 := order_residue 8 3 (by decide)
  have b1 : addOrderOf (6 : ZMod 9) = 3 := order_residue 9 6 (by decide)
  have b2 : addOrderOf (10 : ZMod 15) = 3 := order_residue 15 10 (by decide)
  have c1 : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have c2 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 :=
    (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 4)
  have d1 : addOrderOf (1 : ZMod 14) = 14 := ZMod.addOrderOf_one 14
  have d2 : addOrderOf (1 : ZMod 21) = 21 := ZMod.addOrderOf_one 21
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩,
    fun G H _ _ g h _ _ => Prod.orderOf_mk, ⟨by decide, fun m hm => ?_⟩⟩
  · rw [Prod.addOrderOf_mk, a1, a2]; decide
  · rw [Prod.addOrderOf_mk, b1, b2]; decide
  · rw [Prod.orderOf_mk, c1, c2]; decide
  · rw [Prod.addOrderOf_mk, d1, d2]; decide
  · obtain ⟨h0, h6, h9⟩ := hm
    omega

/-! ### From remainders to the number -/

/-- Drill `find-the-number`. `18`, `28` and `34` are the least integers `x ≥ 0` with the remainders
of the three lines. The solutions of each line are the numbers that differ from this one by a multiple
of `35`, `36` or `35`. The lists of the explanation are right: `4, 11, 18` are the first numbers with
the remainder `4` on division by `7`, only `18` among them leaves `3` on division by `5`, and the
first eight multiples of `4` leave the remainders `0, 4, 8, 3, 7, 2, 6, 1` on division by `9`. In the
last line the condition says that `x + 1` is a multiple of `5` and of `7`. -/
theorem find_the_number :
    IsLeast {x : ℤ | 0 ≤ x ∧ x % 5 = 3 ∧ x % 7 = 4} 18 ∧
    IsLeast {x : ℤ | 0 ≤ x ∧ x % 4 = 0 ∧ x % 9 = 1} 28 ∧
    IsLeast {x : ℤ | 0 ≤ x ∧ x % 5 = 4 ∧ x % 7 = 6} 34 ∧
    (∀ x : ℤ, x % 5 = 3 ∧ x % 7 = 4 ↔ 35 ∣ x - 18) ∧
    (∀ x : ℤ, x % 4 = 0 ∧ x % 9 = 1 ↔ 36 ∣ x - 28) ∧
    (∀ x : ℤ, x % 5 = 4 ∧ x % 7 = 6 ↔ 35 ∣ x - 34) ∧
    (List.range 19).filter (fun x => x % 7 = 4) = [4, 11, 18] ∧
    [4, 11, 18].map (· % 5) = [4, 1, 3] ∧
    (List.range 8).map (fun k => 4 * k % 9) = [0, 4, 8, 3, 7, 2, 6, 1] ∧ 4 * 7 = 28 ∧
    ∀ x : ℤ, x % 5 = 4 ∧ x % 7 = 6 ↔ 5 ∣ x + 1 ∧ 7 ∣ x + 1 := by
  refine ⟨⟨by simp, fun x hx => ?_⟩, ⟨by simp, fun x hx => ?_⟩, ⟨by simp, fun x hx => ?_⟩,
    fun x => ?_, fun x => ?_, fun x => ?_, by decide, by decide, by decide, by decide, fun x => ?_⟩
  iterate 3
    · obtain ⟨h0, h1, h2⟩ := hx
      omega
  all_goals omega

/-! ### More than two factors -/

/-- A product of finitely many finite groups is cyclic exactly when each of them is cyclic and no two
of their orders have a common divisor except `1`. -/
theorem pi_cyclic {r : ℕ} (G : Fin r → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)] :
    IsCyclic (∀ i, G i) ↔
      (∀ i, IsCyclic (G i)) ∧ ∀ i j, i ≠ j → (Nat.card (G i)).Coprime (Nat.card (G j)) := by
  induction r with
  | zero => exact ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ => inferInstance⟩
  | succ r ih =>
    let e : (∀ i, G i) ≃* G 0 × ∀ i : Fin r, G i.succ :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => Fin.cons_self_tail f
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    rw [e.isCyclic, Group.isCyclic_prod_iff, ih, Nat.card_pi, Nat.coprime_prod_right_iff]
    constructor
    · rintro ⟨h0, ⟨h1, h2⟩, h3⟩
      refine ⟨Fin.cases h0 h1, fun i j => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (h rfl).elim
      · exact fun _ => h3 j (Finset.mem_univ j)
      · exact fun _ => (h3 i (Finset.mem_univ i)).symm
      · exact fun h => h2 i j fun e => h (congrArg _ e)
    · rintro ⟨h1, h2⟩
      exact ⟨h1 0, ⟨fun i => h1 i.succ, fun i j h => h2 _ _ fun e => h (Fin.succ_injective r e)⟩,
        fun i _ => h2 _ _ (Fin.succ_ne_zero i).symm⟩

/-- Drill `which-products-are-cyclic`. The groups of the first, the third and the fifth line are
cyclic, those of the second and the fourth are not. In general a product of finitely many finite
cyclic groups is cyclic exactly when no two of the orders have a common divisor except `1`. `2` and
`4` have the common divisor `2`, `9` and `15` the common divisor `3`. In the second and the fourth line
no number except `1` divides all three orders. -/
theorem which_products_are_cyclic :
    IsAddCyclic (ZMod 4 × ZMod 9 × ZMod 25) ∧
    ¬ IsAddCyclic (ZMod 2 × ZMod 3 × ZMod 4) ∧
    IsAddCyclic (ZMod 6 × ZMod 35) ∧
    ¬ IsAddCyclic (ZMod 8 × ZMod 9 × ZMod 15) ∧
    IsAddCyclic (ZMod 1 × ZMod 12) ∧
    (∀ (r : ℕ) (G : Fin r → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, IsCyclic (G i)],
      IsCyclic (∀ i, G i) ↔ ∀ i j, i ≠ j → (Nat.card (G i)).Coprime (Nat.card (G j))) ∧
    (Nat.gcd 2 4 = 2 ∧ Nat.gcd 9 15 = 3 ∧ Nat.gcd 1 12 = 1) ∧
    Nat.gcd 2 (Nat.gcd 3 4) = 1 ∧ Nat.gcd 8 (Nat.gcd 9 15) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r G _ _ hc => ?_, by decide, by decide, by decide⟩
  iterate 5
    · simp only [AddGroup.isAddCyclic_prod_iff, Nat.card_prod, Nat.card_zmod, ZMod.instIsAddCyclic,
        true_and]
      decide
  · rw [pi_cyclic]
    exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-! ### One part for each prime -/

/-- Drill `split-an-element`. Let `a` have order `60` in any group. For exponents from `0` to `59`,
`a = a ^ i * a ^ j * a ^ k` with factors of the orders `4`, `3` and `5` holds exactly for `i = 45`,
`j = 40`, `k = 36`. So there is exactly one such triple of powers of `a`. If `a ^ k` has order `4`,
`3` or `5`, then `k` is a multiple of `15`, `20` or `12`. The three exponents add up to `121`. The
exponents `15`, `20` and `12` themselves give the right orders but not the product `a`. -/
theorem split_an_element (G : Type*) [Group G] (a : G) (ha : orderOf a = 60) :
    (∀ i < 60, ∀ j < 60, ∀ k < 60,
      (orderOf (a ^ i) = 4 ∧ orderOf (a ^ j) = 3 ∧ orderOf (a ^ k) = 5 ∧ a = a ^ i * a ^ j * a ^ k ↔
        i = 45 ∧ j = 40 ∧ k = 36)) ∧
    (∃! t : G × G × G, (t.1 ∈ Subgroup.zpowers a ∧ t.2.1 ∈ Subgroup.zpowers a ∧
        t.2.2 ∈ Subgroup.zpowers a) ∧
      (orderOf t.1 = 4 ∧ orderOf t.2.1 = 3 ∧ orderOf t.2.2 = 5) ∧ a = t.1 * t.2.1 * t.2.2) ∧
    (∀ k : ℕ, (orderOf (a ^ k) = 4 → 15 ∣ k) ∧ (orderOf (a ^ k) = 3 → 20 ∣ k) ∧
      (orderOf (a ^ k) = 5 → 12 ∣ k)) ∧
    (45 + 40 + 36 = 121 ∧ 121 = 2 * 60 + 1) ∧
    (45 % 4 = 1 ∧ 20 ∣ 40 ∧ 40 % 3 = 1 ∧ 12 ∣ 36 ∧ 36 % 5 = 1) ∧
    (orderOf (a ^ 15) = 4 ∧ orderOf (a ^ 20) = 3 ∧ orderOf (a ^ 12) = 5 ∧
      a ≠ a ^ 15 * a ^ 20 * a ^ 12) := by
  have fin : IsOfFinOrder a := orderOf_pos_iff.1 (by rw [ha]; decide)
  have ord : ∀ k, orderOf (a ^ k) = 60 / Nat.gcd 60 k := fun k => by rw [fin.orderOf_pow, ha]
  have mult : ∀ k m d : ℕ, m * d = 60 → orderOf (a ^ k) = d → m ∣ k := fun k m d hm h => by
    have h1 : a ^ (k * d) = 1 := by rw [pow_mul, ← h, pow_orderOf_eq_one]
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [ha, ← hm] at h2
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (by rintro rfl; omega)) h2
  have sum : ∀ i j k : ℕ, a = a ^ i * a ^ j * a ^ k ↔ (i + j + k) % 60 = 1 := fun i j k => by
    rw [← pow_add, ← pow_add]
    conv_lhs => lhs; rw [← pow_one a]
    rw [pow_eq_pow_iff_modEq, ha]
    exact eq_comm
  have key : ∀ i < 60, ∀ j < 60, ∀ k < 60,
      (orderOf (a ^ i) = 4 ∧ orderOf (a ^ j) = 3 ∧ orderOf (a ^ k) = 5 ∧ a = a ^ i * a ^ j * a ^ k ↔
        i = 45 ∧ j = 40 ∧ k = 36) := by
    intro i hi j hj k hk
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h1 := mult i 15 4 rfl h1
      have h2 := mult j 20 3 rfl h2
      have h3 := mult k 12 5 rfl h3
      rw [sum] at h4
      omega
    · rintro ⟨rfl, rfl, rfl⟩
      rw [ord, ord, ord, sum]
      decide
  refine ⟨key, ⟨(a ^ 45, a ^ 40, a ^ 36), ?_, ?_⟩, fun k => ⟨mult k 15 4 rfl, mult k 20 3 rfl,
    mult k 12 5 rfl⟩, by decide, by decide, ?_⟩
  · have := (key 45 (by decide) 40 (by decide) 36 (by decide)).2 ⟨rfl, rfl, rfl⟩
    have mem : ∀ k : ℕ, a ^ k ∈ Subgroup.zpowers a := fun k => ⟨k, zpow_natCast a k⟩
    exact ⟨⟨mem _, mem _, mem _⟩, ⟨this.1, this.2.1, this.2.2.1⟩, this.2.2.2⟩
  · rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz⟩, ⟨h1, h2, h3⟩, h4⟩
    have small : ∀ x ∈ Subgroup.zpowers a, ∃ k < 60, a ^ k = x := fun x hx => by
      obtain ⟨k, hk⟩ := (fin.mem_powers_iff_mem_zpowers).2 hx
      exact ⟨k % 60, Nat.mod_lt _ (by decide), by rw [← ha, pow_mod_orderOf]; exact hk⟩
    obtain ⟨i, hi, rfl⟩ := small x hx
    obtain ⟨j, hj, rfl⟩ := small y hy
    obtain ⟨k, hk, rfl⟩ := small z hz
    obtain ⟨rfl, rfl, rfl⟩ := (key i hi j hj k hk).1 ⟨h1, h2, h3, h4⟩
    rfl
  · rw [ord, ord, ord, ne_eq, sum]
    decide

/-! ### Wheels with a common divisor -/

/-- Drill `remainders-that-fit`. For `0 ≤ a < 12` and `0 ≤ b < 18` there is an integer that leaves the
remainder `a` on division by `12` and `b` on division by `18` exactly when `a` and `b` leave the same
remainder on division by `6`, the greatest common divisor. So there is one in the first, the third and
the fourth line, for instance `29`, `12` and `19`, and none in the second and the fifth. In these two
lines `a` and `b` already differ on division by `3`. -/
theorem remainders_that_fit :
    (∃ x : ℤ, x % 12 = 5 ∧ x % 18 = 11) ∧
    (¬ ∃ x : ℤ, x % 12 = 1 ∧ x % 18 = 9) ∧
    (∃ x : ℤ, x % 12 = 0 ∧ x % 18 = 12) ∧
    (∃ x : ℤ, x % 12 = 7 ∧ x % 18 = 1) ∧
    (¬ ∃ x : ℤ, x % 12 = 2 ∧ x % 18 = 10) ∧
    (∀ a b : ℤ, 0 ≤ a → a < 12 → 0 ≤ b → b < 18 →
      ((∃ x : ℤ, x % 12 = a ∧ x % 18 = b) ↔ a % 6 = b % 6)) ∧
    Nat.gcd 12 18 = 6 ∧
    ((29 % 12 = 5 ∧ 29 % 18 = 11) ∧ (12 % 12 = 0 ∧ 12 % 18 = 12) ∧ (19 % 12 = 7 ∧ 19 % 18 = 1)) ∧
    (1 % 6 = 1 ∧ 9 % 6 = 3 ∧ 2 % 6 = 2 ∧ 10 % 6 = 4) ∧ 1 % 3 ≠ 9 % 3 ∧ 2 % 3 ≠ 10 % 3 := by
  refine ⟨⟨29, by decide⟩, ?_, ⟨12, by decide⟩, ⟨19, by decide⟩, ?_, fun a b _ _ _ _ => ⟨?_, ?_⟩,
    by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨x, h1, h2⟩; omega
  · rintro ⟨x, h1, h2⟩; omega
  · rintro ⟨x, h1, h2⟩; omega
  · exact fun h => ⟨3 * a - 2 * b, by omega, by omega⟩

/-- The residues modulo `m n` are the pairs of residues, if `m` and `n` are coprime. -/
def split (m n : ℕ) (h : m.Coprime n) : ZMod (m * n) ≃+ ZMod m × ZMod n :=
  (ZMod.chineseRemainder h).toAddEquiv

/-- If `n` divides `m`, then `m` times any residue modulo `n` is `0`. -/
theorem multiple_zero (n m : ℕ) (h : n ∣ m) (x : ZMod n) : m • x = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m n).2 h, zero_mul]

/-- Drill `regroup-the-primes`. `C 10 × C 12` is isomorphic to `C 2 × C 60`, `C 4 × C 30` and
`C 6 × C 20`, and each of these to `C 2 × C 5 × C 4 × C 3`. It is not isomorphic to `C 120` or to
`C 2 × C 2 × C 30`: `C 120` has an element of order `120`, while in `C 10 × C 12` all orders divide
`60`, and `60` is one of them. In `C 2 × C 2 × C 30` all orders divide `30`, so none is `4`, while
`C 10 × C 12` has an element of order `4`. -/
theorem regroup_the_primes :
    Nonempty (ZMod 2 × ZMod 60 ≃+ ZMod 10 × ZMod 12) ∧
    Nonempty (ZMod 4 × ZMod 30 ≃+ ZMod 10 × ZMod 12) ∧
    IsEmpty (ZMod 120 ≃+ ZMod 10 × ZMod 12) ∧
    Nonempty (ZMod 6 × ZMod 20 ≃+ ZMod 10 × ZMod 12) ∧
    IsEmpty (ZMod 2 × ZMod 2 × ZMod 30 ≃+ ZMod 10 × ZMod 12) ∧
    (Nonempty (ZMod 10 × ZMod 12 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3) ∧
      Nonempty (ZMod 2 × ZMod 60 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3) ∧
      Nonempty (ZMod 4 × ZMod 30 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3) ∧
      Nonempty (ZMod 6 × ZMod 20 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3)) ∧
    addOrderOf (1 : ZMod 120) = 120 ∧
    (∀ x : ZMod 10 × ZMod 12, addOrderOf x ∣ 60) ∧
    addOrderOf ((1, 1) : ZMod 10 × ZMod 12) = 60 ∧
    (∀ x : ZMod 2 × ZMod 2 × ZMod 30, addOrderOf x ∣ 30 ∧ addOrderOf x ≠ 4) ∧
    addOrderOf ((0, 3) : ZMod 10 × ZMod 12) = 4 := by
  -- `C 60` is `C 5 × C 4 × C 3`.
  let e60 : ZMod 60 ≃+ ZMod 5 × ZMod 4 × ZMod 3 :=
    (split 5 12 (by decide)).trans ((AddEquiv.refl _).prodCongr (split 4 3 (by decide)))
  let e0 : ZMod 10 × ZMod 12 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3 :=
    ((split 2 5 (by decide)).prodCongr (split 4 3 (by decide))).trans AddEquiv.prodAssoc
  let e1 : ZMod 2 × ZMod 60 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3 :=
    (AddEquiv.refl _).prodCongr e60
  -- `C 30` is `C 2 × C 5 × C 3`, and the factor `C 4` moves to the third place.
  let m2 : ZMod 4 × ZMod 2 × ZMod 5 × ZMod 3 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3 :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
      invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e2 : ZMod 4 × ZMod 30 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3 :=
    ((AddEquiv.refl _).prodCongr ((split 2 15 (by decide)).trans
      ((AddEquiv.refl _).prodCongr (split 5 3 (by decide))))).trans m2
  -- `C 6` is `C 2 × C 3` and `C 20` is `C 5 × C 4`.
  let m3 : (ZMod 2 × ZMod 3) × ZMod 5 × ZMod 4 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3 :=
    { toFun := fun p => (p.1.1, p.2.1, p.2.2, p.1.2)
      invFun := fun q => ((q.1, q.2.2.2), q.2.1, q.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e3 : ZMod 6 × ZMod 20 ≃+ ZMod 2 × ZMod 5 × ZMod 4 × ZMod 3 :=
    ((split 2 3 (by decide)).prodCongr (split 5 4 (by decide))).trans m3
  have all60 : ∀ x : ZMod 10 × ZMod 12, addOrderOf x ∣ 60 := fun x =>
    addOrderOf_dvd_of_nsmul_eq_zero
      (Prod.ext (multiple_zero 10 60 (by decide) _) (multiple_zero 12 60 (by decide) _))
  have all30 : ∀ x : ZMod 2 × ZMod 2 × ZMod 30, addOrderOf x ∣ 30 := fun x =>
    addOrderOf_dvd_of_nsmul_eq_zero (Prod.ext (multiple_zero 2 30 (by decide) _)
      (Prod.ext (multiple_zero 2 30 (by decide) _) (multiple_zero 30 30 (by decide) _)))
  have not4 : ∀ x : ZMod 2 × ZMod 2 × ZMod 30, addOrderOf x ≠ 4 := fun x h => by
    have := all30 x
    rw [h] at this
    revert this; decide
  have o120 : addOrderOf (1 : ZMod 120) = 120 := ZMod.addOrderOf_one 120
  have o4 : addOrderOf ((0, 3) : ZMod 10 × ZMod 12) = 4 := by
    rw [Prod.addOrderOf_mk, addOrderOf_zero,
      show addOrderOf (3 : ZMod 12) = 4 from order_residue 12 3 (by decide)]
    decide
  refine ⟨⟨e1.trans e0.symm⟩, ⟨e2.trans e0.symm⟩, ⟨fun e => ?_⟩, ⟨e3.trans e0.symm⟩, ⟨fun e => ?_⟩,
    ⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩, o120, all60, ?_, fun x => ⟨all30 x, not4 x⟩, o4⟩
  · have h := all60 (e 1)
    rw [AddEquiv.addOrderOf_eq, o120] at h
    revert h; decide
  · refine not4 (e.symm (0, 3)) ?_
    rw [AddEquiv.addOrderOf_eq, o4]
  · rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, ZMod.addOrderOf_one]
    decide

end Arche.Drills.Items.TwoWheels
