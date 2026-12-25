import Arche.Drills.Items.SameTwist
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Certificates for the fixed drills of `dev.grp.products.semidirect-centre.centre-and-classes`.

The group `C_n ⋊_t C_m` of the drills is `C n ⋊[φ] C m` for an action `φ` with `ActsBy t φ`, as in the
certificates of `dev.grp.products.semidirect.same-twist`; `pair φ x j` is the pair `(x, j)`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.CentreAndClasses

open Multiplicative ConjugationTwist SameTwist

/-- For abelian factors `(n, h)` commutes with everything if and only if `h` acts trivially and `n`
is left alone by every element of `H`. -/
theorem central_iff {N H : Type*} [CommGroup N] [CommGroup H] (φ : H →* MulAut N) (g : N ⋊[φ] H) :
    (∀ a, g * a = a * g) ↔ φ g.right = 1 ∧ ∀ k, φ k g.left = g.left := by
  constructor
  · intro hg
    refine ⟨MulEquiv.ext fun x => ?_, fun k => ?_⟩
    · have := congrArg SemidirectProduct.left (hg (SemidirectProduct.inl x))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at this
      rw [mul_comm x] at this
      exact mul_left_cancel this
    · have := congrArg SemidirectProduct.left (hg (SemidirectProduct.inr k))
      simpa using this.symm
  · rintro ⟨h1, h2⟩ a
    exact SemidirectProduct.ext (by simp [h1, h2, mul_comm]) (by simp [mul_comm])

/-- In `C_n ⋊_t C_m` the pair `(x, j)` commutes with everything if and only if `t x = x` and
`t ^ j = 1`. -/
theorem pair_central_iff {n m : ℕ} {t : ZMod n} {φ : Act n m} (h : ActsBy t φ) (x : ZMod n)
    (j : ℕ) : (∀ a, pair φ x j * a = a * pair φ x j) ↔ t * x = x ∧ t ^ j = 1 := by
  rw [central_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h x).symm.trans (h2 (ofAdd 1)), ?_⟩
    have := act_pow h j 1
    rw [mul_one] at this
    exact this.symm.trans (DFunLike.congr_fun h1 (ofAdd 1))
  · rintro ⟨h1, h2⟩
    refine ⟨MulEquiv.ext fun y => (act_pow h j y.toAdd).trans (by rw [h2, one_mul]; rfl),
      fun k => ?_⟩
    obtain ⟨i, hi⟩ := ZMod.intCast_surjective k.toAdd
    have hk : k = (ofAdd (1 : ZMod m)) ^ i := by rw [← ofAdd_zsmul, zsmul_one, hi]; rfl
    have hs : φ (ofAdd 1) ∈ MulAction.stabilizer (MulAut (C n)) (ofAdd x) :=
      (h x).trans (congrArg ofAdd h1)
    rw [hk, map_zpow]
    exact Subgroup.zpow_mem _ hs i

/-- The elements of a group that commute with all its elements. -/
def central (G : Type*) [Group G] : Set G := {g | ∀ a, g * a = a * g}

/-- The number of elements that commute with everything, as a finite count. -/
theorem ncard_central {n m : ℕ} [NeZero n] [NeZero m] {t : ZMod n} {φ : Act n m}
    (h : ActsBy t φ) : (central (C n ⋊[φ] C m)).ncard =
      (Finset.univ.filter fun p : ZMod n × ZMod m => t * p.1 = p.1 ∧ t ^ p.2.val = 1).card := by
  have : central (C n ⋊[φ] C m) = (fun p : ZMod n × ZMod m => pair φ p.1 p.2) ''
      (Finset.univ.filter fun p : ZMod n × ZMod m => t * p.1 = p.1 ∧ t ^ p.2.val = 1) := by
    ext g
    obtain ⟨x, j, rfl⟩ := exists_pair φ g
    have e := pair_central_iff h x j.val
    rw [ZMod.natCast_zmod_val] at e
    rw [central, Set.mem_ofPred_eq, e]
    constructor
    · exact fun hx => ⟨(x, j), by simpa using hx, rfl⟩
    · rintro ⟨⟨y, k⟩, hy, hp⟩
      obtain ⟨rfl, rfl⟩ := (pair_inj φ).1 hp
      simpa using hy
  rw [this, Set.ncard_image_of_injective _ fun p q hpq => Prod.ext ((pair_inj φ).1 hpq).1
    ((pair_inj φ).1 hpq).2, Set.ncard_coe_finset]

/-- `size-of-the-centre`: `4`, `3` and `6` elements commute with everything. In general `(x, j)` does
if and only if `t x = x` and `t ^ j = 1`; the solutions are the ones named, and the groups exist. -/
theorem size_of_the_centre :
    ((∀ φ : Act 8 2, ActsBy 5 φ → (central (C 8 ⋊[φ] C 2)).ncard = 4) ∧
      (∀ φ : Act 7 6, ActsBy 6 φ → (central (C 7 ⋊[φ] C 6)).ncard = 3) ∧
      (∀ φ : Act 15 4, ActsBy 4 φ → (central (C 15 ⋊[φ] C 4)).ncard = 6)) ∧
    (∀ (n m : ℕ) (t : ZMod n) (φ : Act n m), ActsBy t φ → ∀ (x : ZMod n) (j : ℕ),
      pair φ x j ∈ central (C n ⋊[φ] C m) ↔ t * x = x ∧ t ^ j = 1) ∧
    ((∀ x : ZMod 8, 5 * x = x ↔ x ∈ ({0, 2, 4, 6} : Finset (ZMod 8))) ∧
      (∀ x : ZMod 7, 6 * x = x ↔ x = 0) ∧
      (∀ x : ZMod 15, 4 * x = x ↔ x ∈ ({0, 5, 10} : Finset (ZMod 15))) ∧
      (∀ j < 2, (5 : ZMod 8) ^ j = 1 ↔ j = 0) ∧
      (∀ j < 6, (6 : ZMod 7) ^ j = 1 ↔ j ∈ ({0, 2, 4} : Finset ℕ)) ∧
      (∀ j < 4, (4 : ZMod 15) ^ j = 1 ↔ j ∈ ({0, 2} : Finset ℕ))) ∧
    ((∃ φ : Act 8 2, ActsBy 5 φ) ∧ (∃ φ : Act 7 6, ActsBy 6 φ) ∧ ∃ φ : Act 15 4, ActsBy 4 φ) :=
  ⟨⟨fun _ h => (ncard_central h).trans (by decide), fun _ h => (ncard_central h).trans (by decide),
      fun _ h => (ncard_central h).trans (by decide)⟩,
    fun _ _ _ _ h x j => pair_central_iff h x j, by decide,
    (exists_actsBy_iff (by norm_num) _).2 (by decide),
    (exists_actsBy_iff (by norm_num) _).2 (by decide),
    (exists_actsBy_iff (by norm_num) _).2 (by decide)⟩

/-- `what-is-central`: for abelian `N` and `H`, finite or not, and an action that is not trivial, the
group is not abelian; if `(n, h)` commutes with everything, so does `(e, h)`; and it never happens
that every `(n, e)` commutes with everything. That only `(e, e)` does is false for the integers modulo
`8` and multiplication by `5`: there `(2, 0)` commutes with everything. -/
theorem what_is_central :
    (∀ (N H : Type*) [CommGroup N] [CommGroup H] (φ : H →* MulAut N), φ ≠ 1 →
      (¬ ∀ a b : N ⋊[φ] H, a * b = b * a) ∧
      (∀ n h, (⟨n, h⟩ : N ⋊[φ] H) ∈ central (N ⋊[φ] H) →
        φ h = 1 ∧ (⟨1, h⟩ : N ⋊[φ] H) ∈ central (N ⋊[φ] H)) ∧
      ¬ ∀ n, (⟨n, 1⟩ : N ⋊[φ] H) ∈ central (N ⋊[φ] H)) ∧
    (¬ ∀ (N H : Type) [CommGroup N] [CommGroup H] (φ : H →* MulAut N), φ ≠ 1 →
      ∀ g ∈ central (N ⋊[φ] H), g = 1) ∧
    (∃ φ : Act 8 2, ActsBy 5 φ) ∧
    (∀ φ : Act 8 2, ActsBy 5 φ → φ ≠ 1 ∧ pair φ 2 0 ∈ central (C 8 ⋊[φ] C 2) ∧
      pair φ 2 0 ≠ 1) := by
  have ex : ∀ φ : Act 8 2, ActsBy 5 φ → φ ≠ 1 ∧ pair φ 2 0 ∈ central (C 8 ⋊[φ] C 2) ∧
      pair φ 2 0 ≠ 1 := fun φ h => by
    refine ⟨?_, ?_, fun h1 => absurd ((pair_inj φ (y := 0) (k := 0)).1 h1).1 (by decide)⟩
    · rintro rfl
      exact absurd (ofAdd.injective (h 1)) (by decide : ¬ (1 : ZMod 8) = 5 * 1)
    · have := (pair_central_iff h 2 0).2 (by decide)
      rwa [Nat.cast_zero] at this
  have hex : ∃ φ : Act 8 2, ActsBy 5 φ := (exists_actsBy_iff (by norm_num) _).2 (by decide)
  refine ⟨fun N H _ _ φ hφ => ?_, fun h => ?_, hex, ex⟩
  · have h3 : ¬ ∀ n, (⟨n, 1⟩ : N ⋊[φ] H) ∈ central (N ⋊[φ] H) := fun h => hφ <|
      MonoidHom.ext fun k => MulEquiv.ext fun n => ((central_iff φ _).1 (h n)).2 k
    refine ⟨fun h => h3 fun n a => h _ a, fun n h hc => ?_, h3⟩
    have := ((central_iff φ _).1 hc).1
    exact ⟨this, (central_iff φ _).2 ⟨this, fun k => map_one _⟩⟩
  · obtain ⟨φ, hφ⟩ := hex
    obtain ⟨h1, h2, h3⟩ := ex φ hφ
    exact h3 (h _ _ φ h1 _ h2)

/-- The powers of `(x, 1)`: the first entries add up `x, t x, t ^ 2 x, …`. -/
theorem pair_pow {n m : ℕ} {t : ZMod n} {φ : Act n m} (h : ActsBy t φ) (x : ZMod n) (k : ℕ) :
    pair φ x 1 ^ k = pair φ ((∑ i ∈ Finset.range k, t ^ i) * x) k := by
  induction k with
  | zero => rw [pow_zero, Finset.range_zero, Finset.sum_empty, zero_mul, Nat.cast_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ih, pair_mul h, Finset.sum_range_succ, add_mul, Nat.cast_succ]

/-- The order of `(1, 1)` as the first `k ≥ 1` at which both entries vanish. -/
theorem orderOf_pair {n m : ℕ} {t : ZMod n} {φ : Act n m} (h : ActsBy t φ) {d : ℕ} (hd : 0 < d)
    (h0 : (∑ i ∈ Finset.range d, t ^ i) = 0 ∧ (d : ZMod m) = 0)
    (h1 : ∀ k < d, 0 < k → ¬ ((∑ i ∈ Finset.range k, t ^ i) = 0 ∧ (k : ZMod m) = 0)) :
    orderOf (pair φ 1 1) = d := by
  have e : ∀ k : ℕ, pair φ 1 1 ^ k = 1 ↔ (∑ i ∈ Finset.range k, t ^ i) = 0 ∧ (k : ZMod m) = 0 :=
    fun k => by
      rw [pair_pow h, mul_one]
      exact pair_inj φ (y := 0) (k := 0)
  rw [orderOf_eq_iff hd]
  exact ⟨(e d).2 h0, fun k hk hk0 => fun hc => h1 k hk hk0 ((e k).1 hc)⟩

/-- `order-of-one-one`: the orders are `4`, `4`, `8`, `21`. The `k`-th power of `(1, 1)` is
`(1 + t + … + t ^ (k - 1), k)`; the powers named in the explanation are right, with the orders of
their first entries; and the groups exist. -/
theorem order_of_one_one :
    ((∀ φ : Act 5 4, ActsBy 4 φ → orderOf (pair φ 1 1) = 4) ∧
      (∀ φ : Act 8 2, ActsBy 3 φ → orderOf (pair φ 1 1) = 4) ∧
      (∀ φ : Act 8 2, ActsBy 5 φ → orderOf (pair φ 1 1) = 8) ∧
      (∀ φ : Act 7 3, ActsBy 1 φ → orderOf (pair φ 1 1) = 21)) ∧
    (∀ (n m : ℕ) (t : ZMod n) (φ : Act n m), ActsBy t φ → ∀ k : ℕ,
      pair φ 1 1 ^ k = pair φ (∑ i ∈ Finset.range k, t ^ i) k) ∧
    ((∀ φ : Act 5 4, ActsBy 4 φ → pair φ 1 1 ^ 4 = pair φ 0 0) ∧
      (∀ φ : Act 8 2, ActsBy 3 φ → pair φ 1 1 ^ 2 = pair φ 4 0) ∧
      (∀ φ : Act 8 2, ActsBy 5 φ → pair φ 1 1 ^ 2 = pair φ 6 0) ∧
      (∀ φ : Act 7 3, ActsBy 1 φ → φ = 1 ∧ pair φ 1 1 ^ 3 = pair φ 3 0) ∧
      addOrderOf (4 : ZMod 8) = 2 ∧ addOrderOf (6 : ZMod 8) = 4 ∧ addOrderOf (3 : ZMod 7) = 7) ∧
    ((∃ φ : Act 5 4, ActsBy 4 φ) ∧ (∃ φ : Act 8 2, ActsBy 3 φ) ∧ (∃ φ : Act 8 2, ActsBy 5 φ) ∧
      ∃ φ : Act 7 3, ActsBy 1 φ) := by
  have p : ∀ (n m : ℕ) (t : ZMod n) (φ : Act n m), ActsBy t φ → ∀ k : ℕ,
      pair φ 1 1 ^ k = pair φ (∑ i ∈ Finset.range k, t ^ i) k := fun n m t φ h k => by
    rw [pair_pow h, mul_one]
  refine ⟨⟨fun φ h => orderOf_pair h (by norm_num) (by decide) (by decide),
    fun φ h => orderOf_pair h (by norm_num) (by decide) (by decide),
    fun φ h => orderOf_pair h (by norm_num) (by decide) (by decide),
    fun φ h => orderOf_pair h (by norm_num) (by decide) (by decide)⟩, p,
    ⟨fun φ h => ?_, fun φ h => ?_, fun φ h => ?_, fun φ h => ⟨?_, ?_⟩, ?_, ?_, ?_⟩,
    (exists_actsBy_iff (by norm_num) _).2 (by decide),
    (exists_actsBy_iff (by norm_num) _).2 (by decide),
    (exists_actsBy_iff (by norm_num) _).2 (by decide),
    (exists_actsBy_iff (by norm_num) _).2 (by decide)⟩
  · rw [p _ _ _ φ h, pair_inj]; decide
  · rw [p _ _ _ φ h, pair_inj]; decide
  · rw [p _ _ _ φ h, pair_inj]; decide
  · exact ((how_many_multipliers.1 7 3 1 (by norm_num)).2.1 φ 1 h fun x => by simp)
  · rw [p _ _ _ φ h, pair_inj]; decide
  · exact (addOrderOf_eq_iff (by norm_num)).2 (by decide)
  · exact (addOrderOf_eq_iff (by norm_num)).2 (by decide)
  · exact (addOrderOf_eq_iff (by norm_num)).2 (by decide)

/-- In `S₃` an element has order two if and only if it is `a ≠ e` with `a ^ 2 = e`. -/
theorem orderOf_two (a : Equiv.Perm (Fin 3)) : orderOf a = 2 ↔ a ^ 2 = 1 ∧ a ≠ 1 :=
  orderOf_eq_prime_iff

/-- Two reflections `a ≠ b` in `S₃`, and an element `u ≠ e` of a group with two elements that acts as
conjugation by `b`: the pair `(a, u)` has order `6`. -/
theorem reflections : ∀ a b : Equiv.Perm (Fin 3), orderOf a = 2 → orderOf b = 2 → a ≠ b →
      (∃ (φ : Subgroup.zpowers b →* MulAut (Equiv.Perm (Fin 3))) (u : Subgroup.zpowers b),
        Nat.card (Subgroup.zpowers b) = 2 ∧ u ≠ 1 ∧ φ u = MulAut.conj b) ∧
      ∀ (H : Type*) [Group H] (φ : H →* MulAut (Equiv.Perm (Fin 3))) (u : H), Nat.card H = 2 →
        u ≠ 1 → φ u = MulAut.conj b →
        (⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) ^ 2 = ⟨a * (b * a * b), 1⟩ ∧
        orderOf (a * (b * a * b)) = 3 ∧ orderOf u = 2 ∧
        orderOf (⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) = 6 := by
  intro a b ha hb hab
  refine ⟨⟨MulAut.conj.comp (Subgroup.zpowers b).subtype, ⟨b, Subgroup.mem_zpowers b⟩,
    by rw [Nat.card_zpowers, hb], fun h => ((orderOf_two b).1 hb).2 (congrArg Subtype.val h), rfl⟩, ?_⟩
  intro H _ φ u hH hu hφ
  have u2 : u ^ 2 = 1 := by rw [← hH, pow_card_eq_one']
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact ((orderOf_two b).1 hb).1)
  have sq : (⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) ^ 2 = ⟨a * (b * a * b), 1⟩ := by
    rw [pow_two]
    refine SemidirectProduct.ext ?_ ((pow_two u).symm.trans u2)
    change a * φ u a = _
    rw [hφ, MulAut.conj_apply, bi]
  have key : (a * (b * a * b)) ^ 3 = 1 ∧ a * (b * a * b) ≠ 1 := by
    set_option maxRecDepth 4000 in
    have : ∀ a : Equiv.Perm (Fin 3), a ^ 2 = 1 → a ≠ 1 → ∀ b : Equiv.Perm (Fin 3), b ^ 2 = 1 →
        b ≠ 1 → a ≠ b → (a * (b * a * b)) ^ 3 = 1 ∧ a * (b * a * b) ≠ 1 := by decide
    obtain ⟨a1, a2⟩ := (orderOf_two a).1 ha
    obtain ⟨b1, b2⟩ := (orderOf_two b).1 hb
    exact this a a1 a2 b b1 b2 hab
  have o3 : orderOf (a * (b * a * b)) = 3 := orderOf_eq_prime key.1 key.2
  have inl : (⟨a * (b * a * b), 1⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) =
      SemidirectProduct.inl (a * (b * a * b)) := rfl
  refine ⟨sq, o3, orderOf_eq_prime u2 hu, ?_⟩
  have g2 : orderOf ((⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) ^ 2) = 3 := by
    rw [sq, inl, orderOf_injective _ SemidirectProduct.inl_injective, o3]
  have d2 : 2 ∣ orderOf (⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) := by
    have := orderOf_map_dvd (SemidirectProduct.rightHom (φ := φ)) ⟨a, u⟩
    rwa [show SemidirectProduct.rightHom (φ := φ) ⟨a, u⟩ = u from rfl,
      orderOf_eq_prime u2 hu] at this
  rw [orderOf_pow_of_dvd (by norm_num) d2] at g2
  omega

/-- `which-orders-divide`: for finite `N` and `H` the order of `h` divides the order of `(n, h)`, and
this divides `|N|` times the order of `h`. The other two statements are false. In `C₇ ⋊₂ C₃` the
element `(1, 1)` has order `3`, and `1` has order `7`. If `a ≠ b` are reflections in `S₃` and the
element `u ≠ e` of a group with two elements acts as conjugation by `b`, then
`(a, u) ^ 2 = (a b a b, e)`, the first entry has order `3`, and `(a, u)` has order `6`; such an action
exists. -/
theorem which_orders_divide :
    (∀ (N H : Type*) [Group N] [Group H] [Finite N] [Finite H] (φ : H →* MulAut N) (g : N ⋊[φ] H),
      orderOf g.right ∣ orderOf g ∧ orderOf g ∣ Nat.card N * orderOf g.right ∧
      (g ^ orderOf g.right).right = 1) ∧
    (¬ ∀ (N H : Type) [Group N] [Group H] [Finite N] [Finite H] (φ : H →* MulAut N) (g : N ⋊[φ] H),
      orderOf g.left ∣ orderOf g) ∧
    (¬ ∀ (N H : Type) [Group N] [Group H] [Finite N] [Finite H] (φ : H →* MulAut N) (g : N ⋊[φ] H),
      orderOf g ∣ orderOf g.left * orderOf g.right) ∧
    ((∃ φ : Act 7 3, ActsBy 2 φ) ∧ ∀ φ : Act 7 3, ActsBy 2 φ → pair φ 1 1 ^ 3 = 1 ∧
      orderOf (pair φ 1 1) = 3 ∧ orderOf (pair φ 1 1).left = 7) ∧
    (∀ a b : Equiv.Perm (Fin 3), orderOf a = 2 → orderOf b = 2 → a ≠ b →
      (∃ (φ : Subgroup.zpowers b →* MulAut (Equiv.Perm (Fin 3))) (u : Subgroup.zpowers b),
        Nat.card (Subgroup.zpowers b) = 2 ∧ u ≠ 1 ∧ φ u = MulAut.conj b) ∧
      ∀ (H : Type*) [Group H] (φ : H →* MulAut (Equiv.Perm (Fin 3))) (u : H), Nat.card H = 2 →
        u ≠ 1 → φ u = MulAut.conj b →
        (⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) ^ 2 = ⟨a * (b * a * b), 1⟩ ∧
        orderOf (a * (b * a * b)) = 3 ∧ orderOf u = 2 ∧
        orderOf (⟨a, u⟩ : Equiv.Perm (Fin 3) ⋊[φ] H) = 6) := by
  have e7 : ∀ φ : Act 7 3, ActsBy 2 φ → pair φ 1 1 ^ 3 = 1 ∧
      orderOf (pair φ 1 1) = 3 ∧ orderOf (pair φ 1 1).left = 7 := fun φ h => by
    have o : orderOf (pair φ 1 1) = 3 := orderOf_pair h (by norm_num) (by decide) (by decide)
    refine ⟨orderOf_dvd_iff_pow_eq_one.1 o.dvd, o, ?_⟩
    change orderOf (ofAdd (1 : ZMod 7)) = 7
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have x7 : ∃ φ : Act 7 3, ActsBy 2 φ := (exists_actsBy_iff (by norm_num) _).2 (by decide)
  refine ⟨fun N H _ _ _ _ φ g => ?_, fun h => ?_, fun h => ?_, ⟨x7, e7⟩, reflections⟩
  · have hr : (g ^ orderOf g.right).right = 1 := by
      have := map_pow SemidirectProduct.rightHom g (orderOf g.right)
      exact this.trans (pow_orderOf_eq_one _)
    refine ⟨orderOf_map_dvd SemidirectProduct.rightHom g, ?_, hr⟩
    apply orderOf_dvd_of_pow_eq_one
    have : g ^ orderOf g.right = SemidirectProduct.inl (g ^ orderOf g.right).left :=
      SemidirectProduct.ext rfl hr
    rw [mul_comm, pow_mul, this, ← map_pow, pow_card_eq_one', map_one]
  · obtain ⟨φ, hφ⟩ := x7
    have := h _ _ φ (pair φ 1 1)
    rw [(e7 φ hφ).2.1, (e7 φ hφ).2.2] at this
    exact absurd this (by decide)
  · have ha : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := (orderOf_two _).2 (by decide)
    have hb : orderOf (Equiv.swap (1 : Fin 3) 2) = 2 := (orderOf_two _).2 (by decide)
    obtain ⟨φ, u, hc, hu, hφ⟩ := (reflections.{0} _ _ ha hb (by decide)).1
    obtain ⟨-, -, o2, o6⟩ := (reflections _ _ ha hb (by decide)).2 _ φ u hc hu hφ
    have := h _ _ φ ⟨Equiv.swap 0 1, u⟩
    rw [o6] at this
    change 6 ∣ orderOf (Equiv.swap (0 : Fin 3) 1) * orderOf u at this
    rw [ha, o2] at this
    exact absurd this (by decide)

/-- The map `x ↦ c x + k` of the residues modulo `q`, for an invertible `c`. -/
def aff {q : ℕ} (c : (ZMod q)ˣ) (k : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := c * x + k
  invFun y := (c⁻¹ : (ZMod q)ˣ) * (y - k)
  left_inv x := by simp
  right_inv y := by simp

theorem aff_apply {q : ℕ} (c : (ZMod q)ˣ) (k x : ZMod q) : aff c k x = c * x + k := rfl

/-- Two such maps are equal only if `c` and `k` are. -/
theorem aff_inj {q : ℕ} {c d : (ZMod q)ˣ} {k l : ZMod q} : aff c k = aff d l ↔ c = d ∧ k = l := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 : k = l := by simpa [aff_apply] using Equiv.congr_fun h 0
  have h1 := Equiv.congr_fun h 1
  rw [aff_apply, aff_apply, h0, mul_one, mul_one] at h1
  exact ⟨Units.ext (add_right_cancel h1), h0⟩

theorem aff_mul {q : ℕ} (c d : (ZMod q)ˣ) (k l : ZMod q) :
    aff c k * aff d l = aff (c * d) (c * l + k) := by
  ext x
  change (c : ZMod q) * (d * x + l) + k = (c * d : (ZMod q)ˣ) * x + (c * l + k)
  push_cast; ring

theorem aff_one {q : ℕ} : aff (1 : (ZMod q)ˣ) 0 = 1 := by
  ext x; change ((1 : (ZMod q)ˣ) : ZMod q) * x + 0 = x; simp

theorem aff_inv {q : ℕ} (c : (ZMod q)ˣ) (k : ZMod q) :
    (aff c k)⁻¹ = aff c⁻¹ (-((c⁻¹ : (ZMod q)ˣ) * k)) := by
  rw [inv_eq_iff_mul_eq_one, aff_mul, ← aff_one, aff_inj]
  simp

/-- The group `G_U` of the maps `x ↦ c x + k` with `c` in `U`, under composition. -/
def maps {q : ℕ} (U : Subgroup (ZMod q)ˣ) : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {f | ∃ c ∈ U, ∃ k, f = aff c k}
  one_mem' := ⟨1, U.one_mem, 0, aff_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, k, rfl⟩ ⟨d, hd, l, rfl⟩
    exact ⟨_, U.mul_mem hc hd, _, aff_mul c d k l⟩
  inv_mem' := by
    rintro _ ⟨c, hc, k, rfl⟩
    exact ⟨_, U.inv_mem hc, _, aff_inv c k⟩

/-- The map `x ↦ c x + k` as an element of `G_U`. -/
def el {q : ℕ} {U : Subgroup (ZMod q)ˣ} (c : U) (k : ZMod q) : maps U := ⟨aff c k, c, c.2, k, rfl⟩

theorem exists_el {q : ℕ} {U : Subgroup (ZMod q)ˣ} (f : maps U) : ∃ c k, f = el c k := by
  obtain ⟨_, c, hc, k, rfl⟩ := f
  exact ⟨⟨c, hc⟩, k, rfl⟩

theorem el_inj {q : ℕ} {U : Subgroup (ZMod q)ˣ} {c d : U} {k l : ZMod q} :
    el c k = el d l ↔ c = d ∧ k = l := by
  rw [Subtype.ext_iff, el, el, aff_inj, Subtype.ext_iff]

theorem el_mul {q : ℕ} {U : Subgroup (ZMod q)ˣ} (c d : U) (k l : ZMod q) :
    el c k * el d l = el (c * d) ((c : (ZMod q)ˣ) * l + k) := Subtype.ext (aff_mul _ _ _ _)

/-- Conjugation keeps `c`, and it turns `k` into `u k + (1 - c) s`. -/
theorem isConj_iff_exists {q : ℕ} {U : Subgroup (ZMod q)ˣ} (c d : U) (k l : ZMod q) :
    IsConj (el c k) (el d l) ↔
      c = d ∧ ∃ (u : U) (s : ZMod q), l = (u : (ZMod q)ˣ) * k + (1 - (c : (ZMod q)ˣ)) * s := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨u, s, rfl⟩ := exists_el g
    rw [mul_inv_eq_iff_eq_mul, el_mul, el_mul, el_inj] at hg
    have hcd : c = d := mul_left_cancel (hg.1.trans (mul_comm _ _))
    subst hcd
    exact ⟨rfl, u, s, by linear_combination -hg.2⟩
  · rintro ⟨rfl, u, s, rfl⟩
    refine ⟨el u s, ?_⟩
    rw [mul_inv_eq_iff_eq_mul, el_mul, el_mul, el_inj]
    exact ⟨mul_comm _ _, by ring⟩

/-- Two translations are conjugate in `G_U` if and only if a number of `U` carries one to the other. -/
theorem isConj_translation {q : ℕ} {U : Subgroup (ZMod q)ˣ} (s : ZMod q) (d : U) (l : ZMod q) :
    IsConj (el (1 : U) s) (el d l) ↔ d = 1 ∧ ∃ u : U, l = (u : (ZMod q)ˣ) * s := by
  rw [isConj_iff_exists]
  simp [eq_comm]

/-- For `q` prime and `c ≠ 1` all maps with the same `c` are conjugate, and no others. -/
theorem isConj_of_ne_one {q : ℕ} (hq : q.Prime) {U : Subgroup (ZMod q)ˣ} {c : U} (hc : c ≠ 1)
    (k : ZMod q) (d : U) (l : ZMod q) : IsConj (el c k) (el d l) ↔ c = d := by
  have : Fact q.Prime := ⟨hq⟩
  rw [isConj_iff_exists]
  refine and_iff_left ⟨1, (l - k) / (1 - (c : (ZMod q)ˣ)), ?_⟩
  have h : (1 : ZMod q) - ((c : (ZMod q)ˣ) : ZMod q) ≠ 0 := fun h => hc <| Subtype.ext <|
    Units.ext (sub_eq_zero.1 h).symm
  rw [mul_div_cancel₀ _ h]; simp

/-- The orbits of `U` on all residues modulo `q`: there are `1 + (q - 1) / d`. -/
theorem card_orbits {q : ℕ} (hq : q.Prime) (U : Subgroup (ZMod q)ˣ) :
    Nat.card (MulAction.orbitRel.Quotient U (ZMod q)) = 1 + (q - 1) / Nat.card U := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype U := Fintype.ofFinite U
  have : Fintype (MulAction.orbitRel.Quotient U (ZMod q)) := Fintype.ofFinite _
  have b := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group U (ZMod q)
  have f : ∀ u : U, Fintype.card (MulAction.fixedBy (ZMod q) u) = if u = 1 then q else 1 := by
    intro u
    split_ifs with h
    · subst h
      rw [← Nat.card_eq_fintype_card, MulAction.fixedBy_one_eq_univ, Nat.card_univ, Nat.card_zmod]
    · rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, smul_zero u⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
      by_contra h0
      have hx : ((u : (ZMod q)ˣ) : ZMod q) * x = x := hx
      exact h (Subtype.ext (Units.ext (mul_right_cancel₀ h0 (hx.trans (one_mul x).symm))))
  rw [Finset.sum_congr rfl fun u _ => f u, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton, one_smul,
    smul_eq_mul, mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at b
  have hU : 0 < Nat.card U := Nat.card_pos
  have h2 := hq.two_le
  obtain ⟨r, hr⟩ : ∃ r, Nat.card (MulAction.orbitRel.Quotient U (ZMod q)) = r + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => by rw [h, zero_mul] at b; omega
  rw [hr] at b ⊢
  have : q - 1 = r * Nat.card U := by rw [add_mul, one_mul] at b; omega
  rw [this, Nat.mul_div_cancel _ hU, add_comm]

/-- The number of conjugacy classes of `G_U`, for `q` prime and `U` with `d` elements. -/
theorem card_classes {q : ℕ} (hq : q.Prime) (U : Subgroup (ZMod q)ˣ) :
    Nat.card (ConjClasses (maps U)) = 1 + (q - 1) / Nat.card U + (Nat.card U - 1) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let F : MulAction.orbitRel.Quotient U (ZMod q) ⊕ {c : U // c ≠ 1} → ConjClasses (maps U) :=
    Sum.elim (Quotient.lift (fun s => ConjClasses.mk (el 1 s)) fun s t h => by
      obtain ⟨u, hu⟩ := h
      exact (ConjClasses.mk_eq_mk_iff_isConj.2 ((isConj_translation t 1 s).2 ⟨rfl, u, hu.symm⟩)).symm)
      fun c => ConjClasses.mk (el c.1 0)
  have hF : Function.Bijective F := by
    constructor
    · rintro (s | ⟨c, hc⟩) (t | ⟨d, hd⟩) h
      · induction s using Quotient.inductionOn with | _ s
        induction t using Quotient.inductionOn with | _ t
        obtain ⟨-, u, hu⟩ := (isConj_translation t 1 s).1 (ConjClasses.mk_eq_mk_iff_isConj.1 h.symm)
        exact congrArg Sum.inl (Quotient.sound ⟨u, hu.symm⟩)
      · induction s using Quotient.inductionOn with | _ s
        exact absurd ((isConj_translation s d 0).1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)).1 hd
      · induction t using Quotient.inductionOn with | _ t
        exact absurd ((isConj_translation t c 0).1 (ConjClasses.mk_eq_mk_iff_isConj.1 h.symm)).1 hc
      · exact congrArg Sum.inr (Subtype.ext ((isConj_of_ne_one hq hc 0 d 0).1
          (ConjClasses.mk_eq_mk_iff_isConj.1 h)))
    · rintro ⟨f⟩
      obtain ⟨c, k, rfl⟩ := exists_el f
      by_cases hc : c = 1
      · subst hc
        exact ⟨Sum.inl (Quotient.mk _ k), rfl⟩
      · exact ⟨Sum.inr ⟨c, hc⟩, ConjClasses.mk_eq_mk_iff_isConj.2
          ((isConj_of_ne_one hq hc 0 c k).2 rfl)⟩
  have e : Nat.card {c : U // c ≠ 1} = Nat.card U - 1 := by
    have : Fintype U := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum, card_orbits hq, e]

/-- The sizes of the classes: `1` for the identity, `d` for every other translation, `q` for every
map with `c ≠ 1`. -/
theorem class_sizes {q : ℕ} (hq : q.Prime) (U : Subgroup (ZMod q)ˣ) :
    {g | IsConj (1 : maps U) g}.ncard = 1 ∧
    (∀ s : ZMod q, s ≠ 0 → {g | IsConj (el (1 : U) s) g}.ncard = Nat.card U) ∧
    (∀ (c : U) (k : ZMod q), c ≠ 1 → {g | IsConj (el c k) g}.ncard = q) := by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨?_, fun s hs => ?_, fun c k hc => ?_⟩
  · have : {g | IsConj (1 : maps U) g} = {1} := by
      ext g; simp [eq_comm]
    rw [this, Set.ncard_singleton]
  · have : {g | IsConj (el (1 : U) s) g} =
        Set.range fun u : U => el (1 : U) ((u : (ZMod q)ˣ) * s) := by
      ext g
      obtain ⟨d, l, rfl⟩ := exists_el g
      rw [Set.mem_ofPred_eq, isConj_translation]
      constructor
      · rintro ⟨rfl, u, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, hu⟩
        obtain ⟨rfl, rfl⟩ := el_inj.1 hu
        exact ⟨rfl, u, rfl⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ fun u v h => Subtype.ext (Units.ext
      (mul_right_cancel₀ hs (el_inj.1 h).2)), Set.ncard_univ]
  · have : {g | IsConj (el c k) g} = Set.range fun l : ZMod q => el c l := by
      ext g
      obtain ⟨d, l, rfl⟩ := exists_el g
      rw [Set.mem_ofPred_eq, isConj_of_ne_one hq hc]
      constructor
      · rintro rfl; exact ⟨l, rfl⟩
      · rintro ⟨m, hm⟩; exact (el_inj.1 hm).1
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ fun u v h => (el_inj.1 h).2,
      Set.ncard_univ, Nat.card_zmod]

/-- `G` is the group of the maps `x ↦ c x + k` modulo `q` with `c` in the set `S`. -/
def IsMaps {q : ℕ} (S : Finset (ZMod q)) (G : Subgroup (Equiv.Perm (ZMod q))) : Prop :=
  ∀ f, f ∈ G ↔ ∃ c ∈ S, ∃ k, ∀ x, f x = c * x + k

/-- If `S` consists of the residues of the elements of `U`, then `G_U` is the group of the maps with
`c` in `S`, and it is the only one. -/
theorem isMaps_iff {q : ℕ} {S : Finset (ZMod q)} {U : Subgroup (ZMod q)ˣ}
    (hS : ∀ c, c ∈ S ↔ ∃ u ∈ U, (u : ZMod q) = c) (G : Subgroup (Equiv.Perm (ZMod q))) :
    IsMaps S G ↔ G = maps U := by
  have h : IsMaps S (maps U) := fun f => by
    constructor
    · rintro ⟨c, hc, k, rfl⟩
      exact ⟨c, (hS _).2 ⟨c, hc, rfl⟩, k, fun _ => rfl⟩
    · rintro ⟨c, hc, k, hf⟩
      obtain ⟨u, hu, rfl⟩ := (hS _).1 hc
      exact ⟨u, hu, k, Equiv.ext hf⟩
  exact ⟨fun hG => Subgroup.ext fun f => (hG f).trans (h f).symm, by rintro rfl; exact h⟩

/-- A set of `d` powers `1, g, …, g ^ (d - 1)` with `g ^ d = 1` is the set of residues of a subgroup
with `d` elements. -/
theorem exists_units {q d : ℕ} (g : (ZMod q)ˣ) (S : Finset (ZMod q)) (hd : 0 < d) (hg : g ^ d = 1)
    (hS : S = (Finset.range d).image fun i => (g : ZMod q) ^ i) (hc : S.card = d) :
    ∃ U : Subgroup (ZMod q)ˣ, (∀ c, c ∈ S ↔ ∃ u ∈ U, (u : ZMod q) = c) ∧ Nat.card U = d := by
  have hU : ∀ c, c ∈ S ↔ ∃ u ∈ Subgroup.zpowers g, (u : ZMod q) = c := fun c => by
    rw [hS, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨g ^ i, Subgroup.pow_mem _ (Subgroup.mem_zpowers g) i, by push_cast; rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hf : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hg⟩
      obtain ⟨i, rfl⟩ := hf.mem_powers_iff_mem_zpowers.2 hu
      refine ⟨i % d, Finset.mem_range.2 (Nat.mod_lt _ hd), ?_⟩
      change (g : ZMod q) ^ (i % d) = ((g ^ i : (ZMod q)ˣ) : ZMod q)
      rw [← Units.val_pow_eq_pow_val, ← pow_mod_natCard, pow_mod_natCard]
      congr 1
      conv_rhs => rw [← Nat.mod_add_div i d, pow_add, pow_mul, hg, one_pow, mul_one]
  refine ⟨_, hU, ?_⟩
  have e : ((Units.val : (ZMod q)ˣ → ZMod q) '' (Subgroup.zpowers g : Set (ZMod q)ˣ)) = S := by
    ext c; exact (hU c).symm
  rw [← hc, ← Set.ncard_coe_finset, ← e, Set.ncard_image_of_injective _ Units.val_injective]
  rfl

/-- `how-many-classes`: there are `5`, `7`, `7`, `5` classes; the groups exist. In general, for `q`
prime and `U` with `d` elements, the class of the identity has one element, the translations by `s`
and by `l` are conjugate if and only if `l = u s` for some `u` in `U`, and for `s ≠ 0` this class has `d`
elements; for `c ≠ 1` the class of `x ↦ c x + k` consists of the `q` maps with the same `c`; and there
are `1 + (q - 1) / d + (d - 1)` classes. -/
theorem how_many_classes :
    ((∀ G : Subgroup (Equiv.Perm (ZMod 7)), IsMaps {1, 6} G → Nat.card (ConjClasses G) = 5) ∧
      (∀ G : Subgroup (Equiv.Perm (ZMod 11)), IsMaps {1, 3, 4, 5, 9} G →
        Nat.card (ConjClasses G) = 7) ∧
      (∀ G : Subgroup (Equiv.Perm (ZMod 13)), IsMaps {1, 5, 8, 12} G →
        Nat.card (ConjClasses G) = 7) ∧
      (∀ G : Subgroup (Equiv.Perm (ZMod 5)), IsMaps {1, 2, 3, 4} G →
        Nat.card (ConjClasses G) = 5)) ∧
    ((∃ G : Subgroup (Equiv.Perm (ZMod 7)), IsMaps {1, 6} G) ∧
      (∃ G : Subgroup (Equiv.Perm (ZMod 11)), IsMaps {1, 3, 4, 5, 9} G) ∧
      (∃ G : Subgroup (Equiv.Perm (ZMod 13)), IsMaps {1, 5, 8, 12} G) ∧
      (∃ G : Subgroup (Equiv.Perm (ZMod 5)), IsMaps {1, 2, 3, 4} G)) ∧
    (∀ q : ℕ, q.Prime → ∀ U : Subgroup (ZMod q)ˣ,
      Nat.card (ConjClasses (maps U)) = 1 + (q - 1) / Nat.card U + (Nat.card U - 1) ∧
      (∀ s l : ZMod q, IsConj (el (1 : U) s) (el 1 l) ↔ ∃ u : U, l = (u : (ZMod q)ˣ) * s) ∧
      (∀ (c : U) (k : ZMod q), c ≠ 1 → ∀ (d : U) (l : ZMod q),
        IsConj (el c k) (el d l) ↔ c = d) ∧
      {g | IsConj (1 : maps U) g}.ncard = 1 ∧
      (∀ s : ZMod q, s ≠ 0 → {g | IsConj (el (1 : U) s) g}.ncard = Nat.card U) ∧
      (∀ (c : U) (k : ZMod q), c ≠ 1 → {g | IsConj (el c k) g}.ncard = q)) := by
  obtain ⟨U7, h7, c7⟩ := exists_units (q := 7) (d := 2) (ZMod.unitOfCoprime 6 (by norm_num))
    {1, 6} (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨U11, h11, c11⟩ := exists_units (q := 11) (d := 5) (ZMod.unitOfCoprime 3 (by norm_num))
    {1, 3, 4, 5, 9} (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨U13, h13, c13⟩ := exists_units (q := 13) (d := 4) (ZMod.unitOfCoprime 5 (by norm_num))
    {1, 5, 8, 12} (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨U5, h5, c5⟩ := exists_units (q := 5) (d := 4) (ZMod.unitOfCoprime 2 (by norm_num))
    {1, 2, 3, 4} (by norm_num) (by decide) (by decide) (by decide)
  refine ⟨⟨fun G hG => ?_, fun G hG => ?_, fun G hG => ?_, fun G hG => ?_⟩,
    ⟨⟨_, (isMaps_iff h7 _).2 rfl⟩, ⟨_, (isMaps_iff h11 _).2 rfl⟩, ⟨_, (isMaps_iff h13 _).2 rfl⟩,
      ⟨_, (isMaps_iff h5 _).2 rfl⟩⟩,
    fun q hq U => ⟨card_classes hq U, fun s l => (isConj_translation s 1 l).trans
      (and_iff_right rfl), fun c k hc => isConj_of_ne_one hq hc k, class_sizes hq U⟩⟩
  · obtain rfl := (isMaps_iff h7 G).1 hG
    rw [card_classes (by norm_num), c7]
  · obtain rfl := (isMaps_iff h11 G).1 hG
    rw [card_classes (by norm_num), c11]
  · obtain rfl := (isMaps_iff h13 G).1 hG
    rw [card_classes (by norm_num), c13]
  · obtain rfl := (isMaps_iff h5 G).1 hG
    rw [card_classes (by norm_num), c5]

/-- `conjugate-to-the-inverse`: no. The maps `x ↦ x + 1` and `x ↦ x - 1` lie in the group and are
inverse to each other, but they are not conjugate in it. Conjugation by `x ↦ c x + k` turns the first
into the translation by `c`, and `-1 = 10` is not one of the five numbers. The group exists. -/
theorem conjugate_to_the_inverse :
    (∃ G : Subgroup (Equiv.Perm (ZMod 11)), IsMaps {1, 3, 4, 5, 9} G) ∧
    (∀ G : Subgroup (Equiv.Perm (ZMod 11)), IsMaps {1, 3, 4, 5, 9} G →
      (∃ f : G, ∀ x, (f : Equiv.Perm (ZMod 11)) x = x + 1) ∧
      ∀ f : G, (∀ x, (f : Equiv.Perm (ZMod 11)) x = x + 1) →
        (∀ x, ((f⁻¹ : G) : Equiv.Perm (ZMod 11)) x = x - 1) ∧ ¬ IsConj f f⁻¹) ∧
    (∀ (c k : ZMod 11) (f g : Equiv.Perm (ZMod 11)), (∀ x, f x = x + 1) → (∀ x, g x = c * x + k) →
      ∀ x, (g * f * g⁻¹) x = x + c) ∧
    ((-1 : ZMod 11) = 10 ∧ (10 : ZMod 11) ∉ ({1, 3, 4, 5, 9} : Finset (ZMod 11))) := by
  have conj : ∀ (c k : ZMod 11) (f g : Equiv.Perm (ZMod 11)), (∀ x, f x = x + 1) →
      (∀ x, g x = c * x + k) → ∀ x, (g * f * g⁻¹) x = x + c := fun c k f g hf hg x => by
    obtain ⟨y, rfl⟩ := g.surjective x
    change g (f (g.symm (g y))) = _
    rw [Equiv.symm_apply_apply, hf, hg, hg]
    ring
  refine ⟨how_many_classes.2.1.2.1, fun G hG => ⟨⟨⟨Equiv.addRight 1, (hG _).2
    ⟨1, by decide, 1, fun x => by simp⟩⟩, fun _ => rfl⟩, fun f hf => ?_⟩, conj, by decide⟩
  have inv : ∀ x, ((f⁻¹ : G) : Equiv.Perm (ZMod 11)) x = x - 1 := fun x => by
    rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, hf, sub_add_cancel]
  refine ⟨inv, fun h => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  obtain ⟨c, hc, k, hk⟩ := (hG g).1 g.2
  have h1 := conj c k f g hf hk 0
  have h2 := inv 0
  rw [← hg] at h2
  have h3 : (0 : ZMod 11) + c = 0 - 1 := h1.symm.trans h2
  exact (by decide : ∀ c ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), (0 : ZMod 11) + c ≠ 0 - 1) c hc h3

/-- The subgroup of the maps with `c` in `V` is normal in `G_U`. -/
theorem normal_maps {q : ℕ} (U V : Subgroup (ZMod q)ˣ) : ((maps V).subgroupOf (maps U)).Normal := by
  refine ⟨fun f hf g => ?_⟩
  obtain ⟨c, k, rfl⟩ := exists_el f
  obtain ⟨d, l, hd⟩ := exists_el (g * el c k * g⁻¹)
  have h : IsConj (el c k) (el d l) := isConj_iff.2 ⟨g, hd⟩
  obtain ⟨rfl, -⟩ := (isConj_iff_exists c d k l).1 h
  rw [hd]
  obtain ⟨c', hc', k', he⟩ := hf
  obtain ⟨rfl, -⟩ := aff_inj.1 he
  exact ⟨_, hc', l, rfl⟩

/-- `G_U` has `d q` elements. -/
theorem card_maps {q : ℕ} (U : Subgroup (ZMod q)ˣ) : Nat.card (maps U) = Nat.card U * q := by
  have : Function.Bijective fun p : U × ZMod q => el p.1 p.2 :=
    ⟨fun a b h => Prod.ext (el_inj.1 h).1 (el_inj.1 h).2, fun f => by
      obtain ⟨c, k, rfl⟩ := exists_el f; exact ⟨(c, k), rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_prod, Nat.card_zmod]

/-- `sizes-of-normal-subgroups`: of the five numbers exactly `5` and `10` are orders of normal
subgroups of the group of all maps `x ↦ c x + k` modulo `5` with `c ≠ 0`, which has `20` elements. In
all, the orders are `1`, `5`, `10`, `20`. There are five classes: that of the identity with one
element, the translations `≠ e` with `4`, and for each `c ≠ 1` one with `5`. A normal subgroup is a
union of classes, and the only sums `1 + 4 a + 5 b` that divide `20` are the four numbers. The
translations form a normal subgroup with `5` elements, and the maps with `c = 1` or `c = 4` one with
`10` elements and index two. -/
theorem sizes_of_normal_subgroups :
    (∃ G : Subgroup (Equiv.Perm (ZMod 5)), IsMaps {1, 2, 3, 4} G) ∧
    (∀ G : Subgroup (Equiv.Perm (ZMod 5)), IsMaps {1, 2, 3, 4} G →
      (∀ n ∈ ({2, 4, 5, 10, 15} : Finset ℕ),
        (∃ K : Subgroup G, K.Normal ∧ Nat.card K = n) ↔ n = 5 ∨ n = 10) ∧
      (∀ n : ℕ, (∃ K : Subgroup G, K.Normal ∧ Nat.card K = n) ↔
        n ∈ ({1, 5, 10, 20} : Finset ℕ)) ∧
      Nat.card G = 20 ∧ Nat.card (ConjClasses G) = 5 ∧
      {g | IsConj (1 : G) g}.ncard = 1 ∧
      (∀ f : G, f ≠ 1 → (∃ k, ∀ x, (f : Equiv.Perm (ZMod 5)) x = x + k) →
        {g | IsConj f g}.ncard = 4) ∧
      (∀ f : G, (∀ k, ¬ ∀ x, (f : Equiv.Perm (ZMod 5)) x = x + k) →
        {g | IsConj f g}.ncard = 5) ∧
      (∀ K : Subgroup G, K.Normal → ∀ f ∈ K, ∀ g, IsConj f g → g ∈ K) ∧
      (∃ K : Subgroup G, (∀ f : G, f ∈ K ↔ ∃ k, ∀ x, (f : Equiv.Perm (ZMod 5)) x = 1 * x + k) ∧
        K.Normal ∧ Nat.card K = 5) ∧
      (∃ K : Subgroup G, (∀ f : G, f ∈ K ↔ ∃ c ∈ ({1, 4} : Finset (ZMod 5)), ∃ k, ∀ x,
          (f : Equiv.Perm (ZMod 5)) x = c * x + k) ∧
        K.Normal ∧ Nat.card K = 10 ∧ K.index = 2)) ∧
    (∀ a ≤ 1, ∀ b ≤ 3, 1 + 4 * a + 5 * b ∣ 20 →
      1 + 4 * a + 5 * b ∈ ({1, 5, 10, 20} : Finset ℕ)) := by
  refine ⟨how_many_classes.2.1.2.2.2, fun G hG => ?_, by decide⟩
  have hq : Nat.Prime 5 := by norm_num
  have four : ∀ r : ZMod 5, r ≠ 0 → r ∈ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  have unit : ∀ v : (ZMod 5)ˣ, (v : ZMod 5) ≠ 0 := by decide
  obtain ⟨U, h5, c5⟩ := exists_units (q := 5) (d := 4) (ZMod.unitOfCoprime 2 (by norm_num))
    {1, 2, 3, 4} (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨V, hV, cV⟩ := exists_units (q := 5) (d := 2) (ZMod.unitOfCoprime 4 (by norm_num))
    {1, 4} (by norm_num) (by decide) (by decide) (by decide)
  have hVU : V ≤ U := fun v _ => by
    obtain ⟨u, hu, e⟩ := (h5 v).1 (four _ (unit v))
    rwa [← Units.ext e]
  obtain rfl := (isMaps_iff h5 G).1 hG
  have cG : Nat.card (maps U) = 20 := by rw [card_maps, c5]
  have sub : ∀ W ≤ U, Nat.card ((maps W).subgroupOf (maps U)) = Nat.card W * 5 := fun W hW => by
    have : maps W ≤ maps U := by
      rintro _ ⟨c, hc, k, rfl⟩
      exact ⟨c, hW hc, k, rfl⟩
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe this).toEquiv, card_maps]
  have sizes := class_sizes hq U
  have : Fact (Nat.Prime 5) := ⟨hq⟩
  -- a normal subgroup other than `{e}` contains all translations
  have trans : ∀ K : Subgroup (maps U), K.Normal → K ≠ ⊥ → (maps ⊥).subgroupOf (maps U) ≤ K := by
    intro K hK hb
    have hun : ∀ f ∈ K, ∀ g, IsConj f g → g ∈ K := fun f hf g h => by
      obtain ⟨c, rfl⟩ := isConj_iff.1 h
      exact hK.conj_mem f hf c
    have one : ∃ s : ZMod 5, s ≠ 0 ∧ el (1 : U) s ∈ K := by
      obtain ⟨⟨f, hf⟩, h⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hb
      have h1 : f ≠ 1 := fun e => h (Subtype.ext e)
      obtain ⟨c, k, hk⟩ := exists_el f
      rw [hk] at hf h1
      by_cases hc : c = 1
      · subst hc
        refine ⟨k, ?_, hf⟩
        rintro rfl
        exact h1 (Subtype.ext aff_one)
      · have m1 := hun _ hf (el c 1) ((isConj_of_ne_one hq hc k c 1).2 rfl)
        have m0 := hun _ hf (el c 0) ((isConj_of_ne_one hq hc k c 0).2 rfl)
        refine ⟨1, one_ne_zero, ?_⟩
        have := K.mul_mem m1 (K.inv_mem m0)
        have e : el c 1 * (el c 0)⁻¹ = el (1 : U) 1 := by
          rw [mul_inv_eq_iff_eq_mul, el_mul, el_inj]; simp
        rwa [e] at this
    obtain ⟨s, hs, hsK⟩ := one
    rintro ⟨_, hf'⟩ ⟨c, hc, k, rfl⟩
    obtain rfl := Subgroup.mem_bot.1 hc
    by_cases hk : k = 0
    · subst hk
      have : (⟨_, hf'⟩ : maps U) = 1 := Subtype.ext aff_one
      rw [this]; exact K.one_mem
    · obtain ⟨u, hu, e⟩ := (h5 (k / s)).1 (four _ (div_ne_zero hk hs))
      exact hun _ hsK _ ((isConj_translation s 1 k).2 ⟨rfl, ⟨u, hu⟩, by
        change k = (u : ZMod 5) * s
        rw [e, div_mul_cancel₀ _ hs]⟩)
  have all : ∀ n : ℕ, (∃ K : Subgroup (maps U), K.Normal ∧ Nat.card K = n) ↔
      n ∈ ({1, 5, 10, 20} : Finset ℕ) := by
    intro n
    constructor
    · rintro ⟨K, hK, rfl⟩
      by_cases hb : K = ⊥
      · rw [hb, Subgroup.card_bot]; decide
      · have d1 := Subgroup.card_dvd_of_le (trans K hK hb)
        rw [sub ⊥ bot_le, Subgroup.card_bot, one_mul] at d1
        have d2 := Subgroup.card_subgroup_dvd_card K
        rw [cG] at d2
        have := Nat.le_of_dvd (by norm_num) d2
        generalize Nat.card K = n at *
        interval_cases n <;> revert d1 d2 <;> decide
    · intro hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact ⟨⊥, inferInstance, Subgroup.card_bot⟩
      · exact ⟨_, normal_maps U ⊥, by rw [sub ⊥ bot_le, Subgroup.card_bot]⟩
      · exact ⟨_, normal_maps U V, by rw [sub V hVU, cV]⟩
      · exact ⟨⊤, inferInstance, by rw [Subgroup.card_top, cG]⟩
  refine ⟨fun n hn => (all n).trans (by revert n; decide), all, cG,
    by rw [card_classes hq, c5], sizes.1, fun f hf => ?_, fun f hf => ?_, fun K hK f hf g h => ?_,
    ⟨_, fun f => ?_, normal_maps U ⊥, by rw [sub ⊥ bot_le, Subgroup.card_bot]⟩,
    ⟨_, fun f => ?_, normal_maps U V, by rw [sub V hVU, cV], ?_⟩⟩
  · rintro ⟨k, hk⟩
    have e : f = el (1 : U) k := Subtype.ext (Equiv.ext fun x => by
      rw [hk]; change _ = ((1 : (ZMod 5)ˣ) : ZMod 5) * x + k; simp)
    rw [e, sizes.2.1 k, c5]
    rintro rfl
    exact hf (e.trans (Subtype.ext aff_one))
  · obtain ⟨c, k, rfl⟩ := exists_el f
    refine sizes.2.2 c k ?_
    rintro rfl
    exact hf k fun x => by change ((1 : (ZMod 5)ˣ) : ZMod 5) * x + k = _; simp
  · obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact hK.conj_mem f hf c
  · constructor
    · rintro ⟨c, hc, k, he⟩
      obtain rfl := Subgroup.mem_bot.1 hc
      exact ⟨k, fun x => Equiv.congr_fun he x⟩
    · rintro ⟨k, hk⟩
      exact ⟨1, Subgroup.one_mem _, k, Equiv.ext hk⟩
  · exact (isMaps_iff hV (maps V)).2 rfl f
  · have := Subgroup.card_mul_index ((maps V).subgroupOf (maps U))
    rw [sub V hVU, cV, cG] at this
    omega

/-- Every element of `K` is a product of an element of `K ∩ N` and an element of `K ∩ H`. -/
def Splits {G : Type*} [Group G] (N H K : Subgroup G) : Prop :=
  ∀ k ∈ K, ∃ n ∈ K ⊓ N, ∃ h ∈ K ⊓ H, k = n * h

/-- `made-of-its-parts`: it is enough that `K` contains `N`, and it is enough that `K` contains `H`,
for infinite groups too. It is not enough that `K` is normal, nor that `K` has the same order as `H`:
in the group `{e, a, b, a b}` with `N = {e, a}` and `H = {e, b}` the subgroup `K = {e, a b}` has both
properties and meets `N` and `H` only in `e`. -/
theorem made_of_its_parts :
    (∀ (G : Type*) [Group G] (N H K : Subgroup G), N.Normal → N.IsComplement' H →
      (N ≤ K → Splits N H K) ∧ (H ≤ K → Splits N H K)) ∧
    (¬ ∀ (G : Type) [Group G] (N H K : Subgroup G), N.Normal → N.IsComplement' H → K.Normal →
      Splits N H K) ∧
    (¬ ∀ (G : Type) [Group G] (N H K : Subgroup G), N.Normal → N.IsComplement' H →
      Nat.card K = Nat.card H → Splits N H K) ∧
    (∃ (a b : C 2 × C 2) (N H K : Subgroup (C 2 × C 2)),
      (∀ g, g ∈ ({1, a, b, a * b} : Finset (C 2 × C 2))) ∧ Nat.card (C 2 × C 2) = 4 ∧
      a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a ∧
      (∀ g, g ∈ N ↔ g = 1 ∨ g = a) ∧ (∀ g, g ∈ H ↔ g = 1 ∨ g = b) ∧
      (∀ g, g ∈ K ↔ g = 1 ∨ g = a * b) ∧ N.Normal ∧ N.IsComplement' H ∧ K.Normal ∧
      Nat.card K = Nat.card H ∧ K ⊓ N = ⊥ ∧ K ⊓ H = ⊥ ∧ ¬ Splits N H K) := by
  have ex : ∃ (a b : C 2 × C 2) (N H K : Subgroup (C 2 × C 2)),
      (∀ g, g ∈ ({1, a, b, a * b} : Finset (C 2 × C 2))) ∧ Nat.card (C 2 × C 2) = 4 ∧
      a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a ∧
      (∀ g, g ∈ N ↔ g = 1 ∨ g = a) ∧ (∀ g, g ∈ H ↔ g = 1 ∨ g = b) ∧
      (∀ g, g ∈ K ↔ g = 1 ∨ g = a * b) ∧ N.Normal ∧ N.IsComplement' H ∧ K.Normal ∧
      Nat.card K = Nat.card H ∧ K ⊓ N = ⊥ ∧ K ⊓ H = ⊥ ∧ ¬ Splits N H K := by
    have z : ∀ z : C 2 × C 2, z ≠ 1 → ∀ g, g ∈ Subgroup.zpowers z ↔ g = 1 ∨ g = z := by
      intro z hz g
      have h2 : z ^ 2 = 1 := by revert z; decide
      constructor
      · intro hg
        have hf : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, h2⟩
        obtain ⟨k, rfl⟩ := hf.mem_powers_iff_mem_zpowers.2 hg
        change z ^ k = 1 ∨ z ^ k = z
        rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
        · left; rw [pow_mul, h2, one_pow]
        · right; rw [pow_succ, pow_mul, h2, one_pow, one_mul]
      · rintro (rfl | rfl)
        · exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers _
    have c : ∀ z : C 2 × C 2, z ≠ 1 → Nat.card (Subgroup.zpowers z) = 2 := fun z hz => by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by revert z; decide) hz
    have c4 : Nat.card (C 2 × C 2) = 4 := by rw [Nat.card_eq_fintype_card]; rfl
    let a : C 2 × C 2 := (ofAdd 1, 1)
    let b : C 2 × C 2 := (1, ofAdd 1)
    have ha := z a (by decide)
    have hb := z b (by decide)
    have hab := z (a * b) (by decide)
    have meet : ∀ x y : C 2 × C 2, x ≠ 1 → y ≠ 1 → x ≠ y →
        Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := fun x y hx hy hxy => by
      rw [eq_bot_iff]
      rintro g ⟨h1, h2⟩
      rcases (z x hx g).1 h1 with rfl | rfl
      · exact Subgroup.one_mem _
      · exact absurd ((z y hy _).1 h2) (by simp [hx, hxy])
    have m1 := meet (a * b) a (by decide) (by decide) (by decide)
    have m2 := meet (a * b) b (by decide) (by decide) (by decide)
    refine ⟨a, b, Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers (a * b), by decide, c4,
      by decide, by decide, by decide, ha, hb, hab, inferInstance, ?_, inferInstance,
      by rw [c _ (by decide), c _ (by decide)], m1, m2, fun h => ?_⟩
    · refine Subgroup.isComplement'_of_card_mul_and_disjoint
        (by rw [c _ (by decide), c _ (by decide), c4]) (disjoint_iff.2 ?_)
      exact meet a b (by decide) (by decide) (by decide)
    · obtain ⟨n, hn, k, hk, e⟩ := h (a * b) (Subgroup.mem_zpowers _)
      rw [m1, Subgroup.mem_bot] at hn
      rw [m2, Subgroup.mem_bot] at hk
      rw [hn, hk] at e
      exact absurd e (by decide)
  refine ⟨fun G _ N H K _ hc => ⟨fun hN k hk => ?_, fun hH k hk => ?_⟩, fun h => ?_, fun h => ?_, ex⟩
  · obtain ⟨⟨n, h⟩, rfl⟩ := hc.2 k
    exact ⟨n, ⟨hN n.2, n.2⟩, h, ⟨(K.mul_mem_cancel_left (hN n.2)).1 hk, h.2⟩, rfl⟩
  · obtain ⟨⟨n, h⟩, rfl⟩ := hc.2 k
    exact ⟨n, ⟨(K.mul_mem_cancel_right (hH h.2)).1 hk, n.2⟩, h, ⟨hH h.2, h.2⟩, rfl⟩
  · obtain ⟨a, b, N, H, K, -, -, -, -, -, -, -, -, hN, hc, hK, -, -, -, hs⟩ := ex
    exact hs (h _ N H K hN hc hK)
  · obtain ⟨a, b, N, H, K, -, -, -, -, -, -, -, -, hN, hc, -, hK, -, -, hs⟩ := ex
    exact hs (h _ N H K hN hc hK)

end Arche.Drills.Items.CentreAndClasses
