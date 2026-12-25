import Mathlib

/-! Certificates for the drills of `library/drills/grp.cosets.quotient-group.yaml`.

`G ⧸ N` is the set of cosets `aN`, with the multiplication `(aN)(bN) = abN` when `N` is normal. The
coset of `a` is written `(a : G ⧸ N)`, and as a set of elements of `G` it is `a • (N : Set G)`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.QuotientGroup

open AddSubgroup (zmultiples)
open scoped Pointwise

/-! ### Which questions still have an answer? -/

/-- What `f` finds, up to whole numbers, is known as soon as the coset `x + ℤ` is known: replacing `x` by
`x + m` with a whole number `m` changes the value of `f` by a whole number, for every real `x`. -/
def Known (f : ℝ → ℝ) : Prop := ∀ (x : ℝ) (m : ℤ), ∃ k : ℤ, f (x + m) = f x + k

/-- `Known f` says that `x + ℤ ↦ f(x) + ℤ` is a map from `ℝ/ℤ` to `ℝ/ℤ`. -/
theorem known_iff (f : ℝ → ℝ) : Known f ↔
    ∃ g : ℝ ⧸ zmultiples (1 : ℝ) → ℝ ⧸ zmultiples (1 : ℝ), ∀ x : ℝ, g x = (f x : ℝ) := by
  constructor
  · intro h
    refine ⟨Quotient.lift (fun x => ((f x : ℝ) : ℝ ⧸ zmultiples (1 : ℝ))) ?_, fun x => rfl⟩
    intro a b hab
    obtain ⟨m, hm⟩ := QuotientAddGroup.leftRel_apply.1 hab
    obtain ⟨k, hk⟩ := h a m
    have hb : b = a + m := by
      have : (m : ℝ) = -a + b := by simpa using hm
      linarith
    refine QuotientAddGroup.eq.2 ⟨k, ?_⟩
    rw [hb, hk]
    simp
  · rintro ⟨g, hg⟩ x m
    have e : ((x + m : ℝ) : ℝ ⧸ zmultiples (1 : ℝ)) = (x : ℝ) :=
      QuotientAddGroup.eq.2 ⟨-m, by simp⟩
    have h := (hg x).symm.trans ((congrArg g e.symm).trans (hg (x + m)))
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.1 h
    refine ⟨k, ?_⟩
    have : (k : ℝ) = -f x + f (x + m) := by simpa using hk
    linarith

/-- Drill `grp.cosets.quotient-group/turns-known-up-to-whole-turns`. Up to whole numbers, `3x` and `-x`
are known when `x + ℤ` is known, and `⅓x` and `x²` are not. The changes are those of the explanation:
`3m`, `-m`, `⅓m` and `2mx + m²`. The number `⅓m` need not be whole, and neither need `2mx`; if `2mx` is not
whole, then the change `2mx + m²` is not whole either. -/
theorem turns_known_up_to_whole_turns :
    (Known (fun x => 3 * x) ∧ ¬ Known (fun x => 1 / 3 * x) ∧ Known (fun x => -x) ∧
      ¬ Known (fun x => x ^ 2)) ∧
    (∀ (x : ℝ) (m : ℤ), 3 * (x + m) = 3 * x + (3 * m : ℤ) ∧ -(x + m) = -x + (-m : ℤ) ∧
      1 / 3 * (x + m) = 1 / 3 * x + 1 / 3 * m ∧ (x + m) ^ 2 = x ^ 2 + 2 * m * x + (m ^ 2 : ℤ)) ∧
    (∃ m : ℤ, ¬ ∃ k : ℤ, (1 / 3 * m : ℝ) = k) ∧
    (∃ (x : ℝ) (m : ℤ), ¬ ∃ k : ℤ, 2 * m * x = k) ∧
    (∀ (x : ℝ) (m : ℤ), (¬ ∃ k : ℤ, 2 * m * x = k) → ¬ ∃ k : ℤ, 2 * m * x + (m : ℝ) ^ 2 = k) := by
  have half : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := by
    intro k hk
    have : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have third : ∀ k : ℤ, (1 / 3 : ℝ) ≠ k := by
    intro k hk
    have : (1 : ℝ) = ((3 * k : ℤ) : ℝ) := by push_cast; linarith
    have : (1 : ℤ) = 3 * k := by exact_mod_cast this
    omega
  refine ⟨⟨fun x m => ⟨3 * m, by push_cast; ring⟩, fun h => ?_, fun x m => ⟨-m, by push_cast; ring⟩,
    fun h => ?_⟩, fun x m => ⟨by push_cast; ring, by push_cast; ring, by ring, by push_cast; ring⟩,
    ⟨1, ?_⟩, ⟨1 / 4, 1, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := h 0 1
    exact third k (by norm_num at hk ⊢; linarith)
  · obtain ⟨k, hk⟩ := h (1 / 4) 1
    refine half (k - 1) ?_
    push_cast at hk ⊢
    linarith
  · rintro ⟨k, hk⟩
    exact third k (by push_cast at hk; linarith)
  · rintro ⟨k, hk⟩
    exact half k (by push_cast at hk; linarith)
  · rintro x m h ⟨k, hk⟩
    exact h ⟨k - m ^ 2, by push_cast; linarith⟩

/-- Drill `grp.cosets.quotient-group/squares-of-one-coset`. For every normal subgroup `N` of every group:
if `aN = bN`, then `a²N = b²N`, for the cosets as sets. The set of all products of two members of `aN` is
`a²N`, and in `G/N` the square of the coset of `a` is the coset of `a²`. -/
theorem squares_of_one_coset {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (∀ a b : G, a • (N : Set G) = b • (N : Set G) → a ^ 2 • (N : Set G) = b ^ 2 • (N : Set G)) ∧
    (∀ a : G, (a • (N : Set G)) * (a • (N : Set G)) = a ^ 2 • (N : Set G)) ∧
    (∀ a : G, (a : G ⧸ N) * (a : G ⧸ N) = ((a ^ 2 : G) : G ⧸ N)) := by
  have key : ∀ a : G, (a • (N : Set G)) * (a • (N : Set G)) = a ^ 2 • (N : Set G) := by
    intro a
    ext x
    simp only [Set.mem_mul, mem_leftCoset_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      have h := N.mul_mem (Subgroup.Normal.conj_mem _ hy a⁻¹) hz
      convert h using 1
      group
    · intro hx
      exact ⟨a, by simp, a⁻¹ * x, by convert hx using 1; group, by group⟩
  refine ⟨fun a b h => ?_, key, fun a => by rw [pow_two]; rfl⟩
  rw [← key a, ← key b, h]

/-- Drill `grp.cosets.quotient-group/order-of-a-member`. The order of `a` cannot always be told from `aN`
(`orderOf a = 0` means that the order is infinite). More exactly, for every normal subgroup `N` of every
group, the order is known from the coset exactly when `N` is trivial. For the coset `N` itself: `aN = N`
exactly when `a` lies in `N`, the identity is such an `a` and has order `1`, and every other element of
`N` has another order. The additive group `ℤ` with `N = ℤ` is an instance with `N` not trivial. -/
theorem order_of_a_member :
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      (a : G ⧸ N) = b → orderOf a = orderOf b) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      ((∃ o : G ⧸ N → ℕ, ∀ a : G, o a = orderOf a) ↔ N = ⊥) ∧
      (∀ a : G, a • (N : Set G) = N ↔ a ∈ N) ∧
      (1 ∈ N ∧ orderOf (1 : G) = 1) ∧ (∀ a ∈ N, a ≠ 1 → orderOf a ≠ 1)) := by
  constructor
  · intro h
    have := h (Multiplicative ℤ) ⊤ 1 (Multiplicative.ofAdd 1) (QuotientGroup.eq.2 trivial)
    rw [orderOf_one, eq_comm, orderOf_eq_one_iff] at this
    exact absurd this (by decide)
  · intro G _ N _
    refine ⟨⟨?_, ?_⟩, fun a => ?_, ⟨N.one_mem, orderOf_one⟩, fun a _ ha h => ha (orderOf_eq_one_iff.1 h)⟩
    · rintro ⟨o, ho⟩
      refine (Subgroup.eq_bot_iff_forall N).2 fun a ha => ?_
      have e : (a : G ⧸ N) = (1 : G) := QuotientGroup.eq.2 (by simpa using ha)
      rw [← orderOf_eq_one_iff, ← ho, e, ho, orderOf_one]
    · rintro rfl
      refine ⟨fun q => orderOf q.out, fun a => ?_⟩
      have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : G ⧸ (⊥ : Subgroup G)))
      rw [Subgroup.mem_bot, inv_mul_eq_one] at h
      exact congrArg orderOf h
    · constructor
      · intro h
        have : a • (1 : G) ∈ a • (N : Set G) := Set.smul_mem_smul_set N.one_mem
        rw [h] at this
        simpa using this
      · exact fun h => leftCoset_mem_leftCoset N h |>.trans rfl

/-! ### Up to `N` -/

/-- Among the permutations of `0, 1, 2` the exchanges `(0 1)` and `(1 2)` do not commute. -/
theorem swaps_do_not_commute :
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

/-- Drill `grp.cosets.quotient-group/index-six`. If the normal subgroup `N` of any group has `6` cosets, then
`G/N` has `6` elements, `(gN)⁶` is the identity, and `g⁶ ∈ N`. The other three options fail for some group:
`g⁶ = e`, "the order of `g` divides `6`" (that is, `g` has finite order and this divides `6`), and "`gᵏ ∈ N`
for some `k` with `1 ≤ k ≤ 5`". The example is that of the explanation, stated last with sums: `6ℤ` has `6`
cosets in `ℤ`, the element `1` has infinite order, and its smallest positive multiple in `6ℤ` is the
sixth. -/
theorem index_six :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], N.index = 6 → ∀ g : G,
      Nat.card (G ⧸ N) = 6 ∧ (g : G ⧸ N) ^ 6 = 1 ∧ g ^ 6 ∈ N) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], N.index = 6 → ∀ g : G, g ^ 6 = 1) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], N.index = 6 → ∀ g : G,
      IsOfFinOrder g ∧ orderOf g ∣ 6) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], N.index = 6 → ∀ g : G,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ g ^ k ∈ N) ∧
    ((zmultiples (6 : ℤ)).index = 6 ∧ ¬ IsOfFinAddOrder (1 : ℤ) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 : ℤ) ∈ zmultiples (6 : ℤ)} 6) := by
  have ind : (zmultiples (6 : ℤ)).index = 6 := by simp [Int.index_zmultiples]
  have ind' : (AddSubgroup.toSubgroup (zmultiples (6 : ℤ))).index = 6 := by
    rw [← ind]; exact AddSubgroup.index_toSubgroup _
  have inf : ¬ IsOfFinAddOrder (1 : ℤ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h⟩
    simp at h
    omega
  have least : ∀ k : ℕ, 1 ≤ k → k • (1 : ℤ) ∈ zmultiples (6 : ℤ) → 6 ≤ k := by
    intro k hk h
    rw [Int.mem_zmultiples_iff] at h
    simp at h
    omega
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, ind, inf,
    ⟨by norm_num, by rw [Int.mem_zmultiples_iff]; norm_num⟩, fun k hk => least k hk.1 hk.2⟩
  · intro G _ N _ hN g
    have h : g ^ 6 ∈ N := hN ▸ N.pow_index_mem g
    exact ⟨hN, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 h, h⟩
  · exact absurd (h (Multiplicative ℤ) _ ind' (Multiplicative.ofAdd 1)) (by decide)
  · exact inf (isOfFinOrder_ofAdd_iff.1 (h (Multiplicative ℤ) _ ind' (Multiplicative.ofAdd 1)).1)
  · obtain ⟨k, h1, h5, hk⟩ := h (Multiplicative ℤ) _ ind' (Multiplicative.ofAdd 1)
    have := least k h1 hk
    omega

/-- Drill `grp.cosets.quotient-group/commuting-cosets`. For every normal subgroup `N` of every group, `aN`
and `bN` commute exactly when `aba⁻¹b⁻¹ ∈ N`. Each of the other three conditions is sufficient in every
group, and none of them is necessary. The steps of the explanation follow: `abN = baN` says that
`(ba)⁻¹ab = a⁻¹b⁻¹ab` lies in `N`, conjugating this element by `ba` gives `aba⁻¹b⁻¹`, and one of the two
lies in `N` exactly when the other does. -/
theorem commuting_cosets :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      ((a : G ⧸ N) * b = b * a ↔ a * b * a⁻¹ * b⁻¹ ∈ N) ∧
      (a * b = b * a → (a : G ⧸ N) * b = b * a) ∧
      (a ∈ N ∨ b ∈ N → (a : G ⧸ N) * b = b * a) ∧
      (a * b ∈ N → (a : G ⧸ N) * b = b * a) ∧
      (((a * b : G) : G ⧸ N) = (b * a : G) ↔ (b * a)⁻¹ * (a * b) ∈ N) ∧
      (b * a)⁻¹ * (a * b) = a⁻¹ * b⁻¹ * a * b ∧
      (b * a) * (a⁻¹ * b⁻¹ * a * b) * (b * a)⁻¹ = a * b * a⁻¹ * b⁻¹ ∧
      (a⁻¹ * b⁻¹ * a * b ∈ N ↔ a * b * a⁻¹ * b⁻¹ ∈ N)) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      (a : G ⧸ N) * b = b * a → a * b = b * a) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      (a : G ⧸ N) * b = b * a → a ∈ N ∨ b ∈ N) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      (a : G ⧸ N) * b = b * a → a * b ∈ N) := by
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · intro G _ N _ a b
    have e1 : (b * a)⁻¹ * (a * b) = a⁻¹ * b⁻¹ * a * b := by group
    have e2 : (b * a) * (a⁻¹ * b⁻¹ * a * b) * (b * a)⁻¹ = a * b * a⁻¹ * b⁻¹ := by group
    have e3 : a⁻¹ * b⁻¹ * a * b ∈ N ↔ a * b * a⁻¹ * b⁻¹ ∈ N := by
      rw [← e2]
      refine ⟨fun h => Subgroup.Normal.conj_mem _ h _, fun h => ?_⟩
      have := Subgroup.Normal.conj_mem _ h (b * a)⁻¹
      convert this using 1
      group
    have e4 : ((a * b : G) : G ⧸ N) = (b * a : G) ↔ (b * a)⁻¹ * (a * b) ∈ N := by
      rw [eq_comm]; exact QuotientGroup.eq
    have key : (a : G ⧸ N) * b = b * a ↔ a * b * a⁻¹ * b⁻¹ ∈ N := by
      rw [← e3, ← e1, ← e4]; rfl
    refine ⟨key, fun h => ?_, ?_, fun h => ?_, e4, e1, e2, e3⟩
    · exact congrArg (fun x : G => (x : G ⧸ N)) h
    · rintro (h | h) <;> rw [(QuotientGroup.eq_one_iff _).2 h] <;> simp
    · have : (a : G ⧸ N) * b = 1 := (QuotientGroup.eq_one_iff _).2 h
      rw [this, mul_eq_one_iff_eq_inv.1 this, mul_inv_cancel]
  · exact swaps_do_not_commute (h (Equiv.Perm (Fin 3)) ⊤ _ _ (QuotientGroup.eq.2 trivial))
  · have := h (Multiplicative ℤ) ⊥ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) rfl
    simp only [Subgroup.mem_bot, or_self] at this
    exact absurd this (by decide)
  · have := h (Multiplicative ℤ) ⊥ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) rfl
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)

/-- For a fraction `q` the order of `q + ℤ` in `ℝ/ℤ` is the denominator of `q` in lowest terms. -/
theorem order_eq_den (q : ℚ) : addOrderOf (((q : ℝ) : ℝ ⧸ zmultiples (1 : ℝ))) = q.den := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := q)
  rwa [mul_one] at h

/-- Drill `grp.cosets.quotient-group/orders-of-turns`. The orders in `ℝ/ℤ` are `8`, `6` and `5`. For every
element of finite order, the order is the least `k ≥ 1` for which `kx` is a whole number, as the question
says. For every fraction it is the denominator in lowest terms, and `½ + ⅓ = ⅚`, `12/10 = 6/5`. -/
theorem orders_of_turns :
    (addOrderOf ((3 / 8 : ℝ) : ℝ ⧸ zmultiples (1 : ℝ)) = 8 ∧
      addOrderOf (((1 / 2 : ℝ) : ℝ ⧸ zmultiples (1 : ℝ)) + ((1 / 3 : ℝ) : ℝ ⧸ zmultiples (1 : ℝ))) = 6 ∧
      addOrderOf ((12 / 10 : ℝ) : ℝ ⧸ zmultiples (1 : ℝ)) = 5) ∧
    (∀ (x : ℝ) (k : ℕ), 1 ≤ k → (addOrderOf (x : ℝ ⧸ zmultiples (1 : ℝ)) = k ↔
      IsLeast {k : ℕ | 1 ≤ k ∧ ∃ m : ℤ, (k : ℝ) * x = m} k)) ∧
    (∀ q : ℚ, addOrderOf (((q : ℝ) : ℝ ⧸ zmultiples (1 : ℝ))) = q.den) ∧
    ((1 / 2 + 1 / 3 : ℝ) = 5 / 6 ∧ (12 / 10 : ℝ) = 6 / 5) ∧
    ((3 / 8 : ℚ).den = 8 ∧ (5 / 6 : ℚ).den = 6 ∧ (6 / 5 : ℚ).den = 5) := by
  have d : (3 / 8 : ℚ).den = 8 ∧ (5 / 6 : ℚ).den = 6 ∧ (6 / 5 : ℚ).den = 5 := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, fun x k hk => ?_, order_eq_den, by norm_num, d⟩
  · rw [← d.1, ← order_eq_den]; norm_num
  · rw [← QuotientAddGroup.mk_add, ← d.2.1, ← order_eq_den]; norm_num
  · rw [← d.2.2, ← order_eq_den]; norm_num
  · have z : ∀ n : ℕ, n • (x : ℝ ⧸ zmultiples (1 : ℝ)) = 0 ↔ ∃ m : ℤ, (n : ℝ) * x = m := by
      intro n
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      simp [eq_comm]
    rw [addOrderOf_eq_iff (by omega), z]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨hk, h1⟩, fun n hn => ?_⟩
      by_contra hlt
      exact h2 n (not_le.1 hlt) hn.1 ((z n).2 hn.2)
    · rintro ⟨h1, h2⟩
      exact ⟨h1.2, fun n hn h0 h => absurd (h2 ⟨h0, (z n).1 h⟩) (not_le.2 hn)⟩

/-! ### What is left? -/

/-- The subgroup `{1, -1}` of the real numbers except `0` under multiplication. -/
def signs : Subgroup ℝˣ where
  carrier := {x | x = 1 ∨ x = -1}
  one_mem' := .inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro _ (rfl | rfl) <;> simp

/-- The positive real numbers, as a subgroup of the real numbers except `0` under multiplication. -/
def positives : Subgroup ℝˣ where
  carrier := {x | 0 < (x : ℝ)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simpa using mul_pos ha hb
  inv_mem' {a} ha := by simpa using ha

/-- The absolute value `x ↦ |x|`, a homomorphism to the positive real numbers. -/
noncomputable def absolute : ℝˣ →* positives where
  toFun x := ⟨.mk0 |(x : ℝ)| (abs_ne_zero.2 x.ne_zero), abs_pos.2 x.ne_zero⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [abs_mul]

/-- The sign `x ↦ x / |x|`, a homomorphism to `{1, -1}`. -/
noncomputable def sign : ℝˣ →* signs where
  toFun x := ⟨x * (absolute x : ℝˣ)⁻¹, by
    rcases abs_choice (x : ℝ) with h | h
    · left; ext; simp [absolute, h]
    · right; ext; simp [absolute, h]⟩
  map_one' := by ext; simp
  map_mul' x y := Subtype.ext <| by
    change x * y * (absolute (x * y) : ℝˣ)⁻¹ = x * (absolute x : ℝˣ)⁻¹ * (y * (absolute y : ℝˣ)⁻¹)
    rw [map_mul, Subgroup.coe_mul, mul_inv, mul_mul_mul_comm]

/-- Drill `grp.cosets.quotient-group/forget-the-sign`. The quotient of the real numbers except `0` by
`{1, -1}` is isomorphic to the group of positive real numbers, and not to `{1, -1}`, not to the real numbers
except `0`, and not to a group with one element. The coset of `x` is `{x, -x}`; two numbers lie in one coset
exactly when they have the same absolute value; `x ↦ |x|` is a homomorphism, it takes every positive number
as a value, and its kernel is `{1, -1}`. The sign is a homomorphism onto `{1, -1}`, and its kernel consists
of the positive numbers. -/
theorem forget_the_sign :
    (Nonempty (ℝˣ ⧸ signs ≃* positives) ∧ ¬ Nonempty (ℝˣ ⧸ signs ≃* signs) ∧
      ¬ Nonempty (ℝˣ ⧸ signs ≃* ℝˣ) ∧ Nat.card (ℝˣ ⧸ signs) ≠ 1) ∧
    (∀ x : ℝˣ, x • (signs : Set ℝˣ) = {x, -x}) ∧
    (∀ x y : ℝˣ, (x : ℝˣ ⧸ signs) = y ↔ |(x : ℝ)| = |(y : ℝ)|) ∧
    ((∀ x : ℝˣ, ((absolute x : ℝˣ) : ℝ) = |(x : ℝ)|) ∧ Function.Surjective absolute ∧
      absolute.ker = signs) ∧
    ((∀ x : ℝˣ, (0 < (x : ℝ) → (sign x : ℝˣ) = 1) ∧ ((x : ℝ) < 0 → (sign x : ℝˣ) = -1)) ∧
      Function.Surjective sign ∧ sign.ker = positives) := by
  have habs : ∀ x : ℝˣ, ((absolute x : ℝˣ) : ℝ) = |(x : ℝ)| := fun x => rfl
  have surj : Function.Surjective absolute := by
    rintro ⟨x, hx⟩
    exact ⟨x, by ext; exact abs_of_pos hx⟩
  have ker : absolute.ker = signs := by
    ext x
    have e : absolute x = 1 ↔ |(x : ℝ)| = 1 := by
      rw [← habs, Subtype.ext_iff, Units.ext_iff]; rfl
    rw [MonoidHom.mem_ker, e, abs_eq zero_le_one]
    change _ ↔ x = 1 ∨ x = -1
    rw [Units.ext_iff, Units.ext_iff, Units.val_neg, Units.val_one]
  have iso : ℝˣ ⧸ signs ≃* positives :=
    (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective absolute surj)
  have two : ∀ x : positives, x ^ 2 = 1 → x = 1 := by
    rintro ⟨x, hx⟩ h
    have h' : (x : ℝ) ^ 2 = 1 := congrArg (fun z : positives => ((z : ℝˣ) : ℝ)) h
    have : (x : ℝ) = 1 := (pow_eq_one_iff_of_nonneg (le_of_lt hx) two_ne_zero).1 h'
    ext; exact this
  have big : ∃ x : positives, x ≠ 1 :=
    ⟨⟨.mk0 2 two_ne_zero, by change (0 : ℝ) < 2; norm_num⟩, fun h => by
      have : (2 : ℝ) = 1 := congrArg (fun z : positives => ((z : ℝˣ) : ℝ)) h
      norm_num at this⟩
  have neg : (-1 : ℝˣ) ≠ 1 := fun h => by
    have : (-1 : ℝ) = 1 := congrArg Units.val h
    norm_num at this
  have sq : ∀ s : signs, s ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    have hx' : x = 1 ∨ x = -1 := hx
    refine Subtype.ext ?_
    change x ^ 2 = 1
    rcases hx' with rfl | rfl <;> simp
  have pos : ∀ x : ℝˣ, 0 < (x : ℝ) → (sign x : ℝˣ) = 1 := by
    intro x h
    ext
    simp [sign, absolute, abs_of_pos h]
  have negs : ∀ x : ℝˣ, (x : ℝ) < 0 → (sign x : ℝˣ) = -1 := by
    intro x h
    ext
    simp [sign, absolute, abs_of_neg h]
  refine ⟨⟨⟨iso⟩, ?_, ?_, ?_⟩, ?_, ?_, ⟨habs, surj, ker⟩, fun x => ⟨pos x, negs x⟩, ?_, ?_⟩
  · rintro ⟨f⟩
    obtain ⟨x, hx⟩ := big
    apply hx
    apply two
    apply (iso.symm.trans f).injective
    rw [map_pow, map_one]
    exact sq _
  · rintro ⟨f⟩
    have h := two ((f.symm.trans iso) (-1)) (by rw [← map_pow]; simp)
    exact neg ((f.symm.trans iso).injective (h.trans (map_one _).symm))
  · intro h
    obtain ⟨x, hx⟩ := big
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact hx (iso.symm.injective (Subsingleton.elim _ _))
  · intro x
    ext y
    rw [mem_leftCoset_iff]
    change x⁻¹ * y = 1 ∨ x⁻¹ * y = -1 ↔ y = x ∨ y = -x
    rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
    simp
  · intro x y
    rw [QuotientGroup.eq, ← ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one,
      Subtype.ext_iff, Units.ext_iff, habs, habs]
  · rintro ⟨x, hx⟩
    have hx' : x = 1 ∨ x = -1 := hx
    rcases hx' with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, Subtype.ext (negs _ (by simp))⟩
  · ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    constructor
    · intro h
      rcases lt_or_gt_of_ne x.ne_zero with hx | hx
      · exact absurd ((negs x hx).symm.trans h) neg
      · exact hx
    · exact pos x

/-- The pairs `(m, m)` in `ℤ × ℤ`. -/
def diagonal : AddSubgroup (ℤ × ℤ) where
  carrier := {p | ∃ m : ℤ, p = (m, m)}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, rfl⟩
  neg_mem' := by rintro _ ⟨m, rfl⟩; exact ⟨-m, rfl⟩

/-- The pairs `(2m, 2m)` in `ℤ × ℤ`. -/
def evenDiagonal : AddSubgroup (ℤ × ℤ) where
  carrier := {p | ∃ m : ℤ, p = (2 * m, 2 * m)}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, by ext <;> simp <;> ring⟩
  neg_mem' := by rintro _ ⟨m, rfl⟩; exact ⟨-m, by ext <;> simp⟩

/-- The difference `(x, y) ↦ x - y`, a homomorphism from `ℤ × ℤ` to `ℤ`. -/
def diff : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

/-- Drill `grp.cosets.quotient-group/along-the-diagonal`. The quotient of `ℤ × ℤ` by the pairs `(m, m)` is
isomorphic to `ℤ`, and not to `ℤ × ℤ`; it does not have two elements, nor one. Two pairs lie in one coset
exactly when they have the same difference, and `(x, y) ↦ x - y` is a homomorphism that takes every whole
number as a value. -/
theorem along_the_diagonal :
    (Nonempty ((ℤ × ℤ) ⧸ diagonal ≃+ ℤ) ∧ ¬ Nonempty ((ℤ × ℤ) ⧸ diagonal ≃+ ℤ × ℤ) ∧
      Nat.card ((ℤ × ℤ) ⧸ diagonal) ≠ 2 ∧ Nat.card ((ℤ × ℤ) ⧸ diagonal) ≠ 1) ∧
    (∀ p q : ℤ × ℤ, (p : (ℤ × ℤ) ⧸ diagonal) = q ↔ p.1 - p.2 = q.1 - q.2) ∧
    ((∀ x y : ℤ, diff (x, y) = x - y) ∧ Function.Surjective diff ∧ diff.ker = diagonal) := by
  have hd : ∀ x y : ℤ, diff (x, y) = x - y := fun x y => rfl
  have surj : Function.Surjective diff := fun m => ⟨(m, 0), by simp [hd]⟩
  have ker : diff.ker = diagonal := by
    ext ⟨x, y⟩
    rw [AddMonoidHom.mem_ker, hd, sub_eq_zero]
    change _ ↔ ∃ m : ℤ, (x, y) = (m, m)
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨m, h⟩; rw [Prod.mk.injEq] at h; exact h.1.trans h.2.symm
  have iso : (ℤ × ℤ) ⧸ diagonal ≃+ ℤ :=
    (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective diff surj)
  have card : Nat.card ((ℤ × ℤ) ⧸ diagonal) = 0 := by
    rw [Nat.card_congr iso.toEquiv]; exact Nat.card_eq_zero_of_infinite
  refine ⟨⟨⟨iso⟩, ?_, by omega, by omega⟩, fun p q => ?_, hd, surj, ker⟩
  · rintro ⟨f⟩
    let g : ℤ ≃+ ℤ × ℤ := iso.symm.trans f
    have hg : ∀ n : ℤ, g n = n • g 1 := fun n => by rw [← map_zsmul]; simp
    obtain ⟨m, hm⟩ := g.surjective (1, 0)
    obtain ⟨n, hn⟩ := g.surjective (0, 1)
    rw [hg] at hm hn
    have a1 : m * (g 1).1 = 1 := by simpa using congrArg Prod.fst hm
    have a2 : m * (g 1).2 = 0 := by simpa using congrArg Prod.snd hm
    have b2 : n * (g 1).2 = 1 := by simpa using congrArg Prod.snd hn
    rcases mul_eq_zero.1 a2 with h | h
    · simp [h] at a1
    · simp [h] at b2
  · rw [QuotientAddGroup.eq, ← ker, AddMonoidHom.mem_ker, map_add, map_neg, neg_add_eq_zero]
    rfl

/-- The homomorphism `(x, y) ↦ (x - y, y mod 2)` from `ℤ × ℤ` to `ℤ × ℤ/2`. -/
def both : ℤ × ℤ →+ ℤ × ZMod 2 :=
  diff.prod ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd ℤ ℤ))

/-- Drill `grp.cosets.quotient-group/every-second-on-the-diagonal`. The quotient of `ℤ × ℤ` by the pairs
`(2m, 2m)` is isomorphic to `ℤ × ℤ/2`, and to none of `ℤ`, `ℤ/2` and `ℤ/2 × ℤ/2`. Within a coset the
difference is the same; `(0, 0)` and `(1, 1)` have the same difference and lie in different cosets. Two pairs
lie in one coset exactly when they have the same difference and their second entries are both even or both
odd. The homomorphism `(x, y) ↦ (x - y, y mod 2)` has the pairs `(2m, 2m)` as its kernel and takes every
value. -/
theorem every_second_on_the_diagonal :
    (¬ Nonempty ((ℤ × ℤ) ⧸ evenDiagonal ≃+ ℤ) ∧ ¬ Nonempty ((ℤ × ℤ) ⧸ evenDiagonal ≃+ ZMod 2) ∧
      Nonempty ((ℤ × ℤ) ⧸ evenDiagonal ≃+ ℤ × ZMod 2) ∧
      ¬ Nonempty ((ℤ × ℤ) ⧸ evenDiagonal ≃+ ZMod 2 × ZMod 2)) ∧
    (∀ p q : ℤ × ℤ, (p : (ℤ × ℤ) ⧸ evenDiagonal) = q → p.1 - p.2 = q.1 - q.2) ∧
    ((0 : ℤ) - 0 = 1 - 1 ∧
      (((0, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ evenDiagonal) ≠ ((1, 1) : ℤ × ℤ)) ∧
    (∀ p q : ℤ × ℤ, (p : (ℤ × ℤ) ⧸ evenDiagonal) = q ↔
      p.1 - p.2 = q.1 - q.2 ∧ (Even p.2 ↔ Even q.2)) ∧
    ((∀ x y : ℤ, both (x, y) = (x - y, (y : ZMod 2))) ∧ both.ker = evenDiagonal ∧
      Function.Surjective both) := by
  have hb : ∀ x y : ℤ, both (x, y) = (x - y, (y : ZMod 2)) := fun x y => rfl
  have surj : Function.Surjective both := by
    rintro ⟨m, e⟩
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective e
    exact ⟨(m + y, y), by simp [hb]⟩
  have ker : both.ker = evenDiagonal := by
    ext ⟨x, y⟩
    rw [AddMonoidHom.mem_ker, hb, Prod.mk_eq_zero, sub_eq_zero, ZMod.intCast_eq_zero_iff_even]
    change _ ↔ ∃ m : ℤ, (x, y) = (2 * m, 2 * m)
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, k, rfl⟩; exact ⟨k, by omega, by omega⟩
    · rintro ⟨m, rfl, rfl⟩; exact ⟨rfl, m, by omega⟩
  have iso : (ℤ × ℤ) ⧸ evenDiagonal ≃+ ℤ × ZMod 2 :=
    (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective both surj)
  have inf : Infinite ((ℤ × ℤ) ⧸ evenDiagonal) := iso.toEquiv.infinite_iff.2 inferInstance
  have crit : ∀ p q : ℤ × ℤ, (p : (ℤ × ℤ) ⧸ evenDiagonal) = q ↔
      p.1 - p.2 = q.1 - q.2 ∧ (Even p.2 ↔ Even q.2) := by
    rintro ⟨x, y⟩ ⟨z, w⟩
    rw [QuotientAddGroup.eq, ← ker, AddMonoidHom.mem_ker, map_add, map_neg, neg_add_eq_zero, hb, hb,
      Prod.mk.injEq, ← sub_eq_zero (a := (y : ZMod 2)), ← Int.cast_sub, ZMod.intCast_eq_zero_iff_even,
      Int.even_sub]
  refine ⟨⟨?_, ?_, ⟨iso⟩, ?_⟩, fun p q h => ((crit p q).1 h).1, ⟨by norm_num, fun h => ?_⟩, crit, hb,
    ker, surj⟩
  · rintro ⟨f⟩
    let g : ℤ × ZMod 2 ≃+ ℤ := iso.symm.trans f
    have h : 2 • g (0, 1) = 0 := by
      rw [← map_nsmul, show 2 • ((0, 1) : ℤ × ZMod 2) = 0 by decide, map_zero]
    simp at h
  · rintro ⟨f⟩
    exact not_finite_iff_infinite.2 inf (Finite.of_equiv _ f.symm.toEquiv)
  · rintro ⟨f⟩
    exact not_finite_iff_infinite.2 inf (Finite.of_equiv _ f.symm.toEquiv)
  · have := ((crit _ _).1 h).2
    revert this
    decide

end Arche.Drills.Items.QuotientGroup
