import Arche.Lessons.Next.N11Portraits.ReversedHalf

/-!
# A group described by telephone

Certificate for `x.grp.portrait.by-telephone.solution`.  A group with twelve elements has an element
`a` of order six.  `C n` is the cyclic group with `n` elements, `DihedralGroup 6` the group of the
hexagon, and `QuaternionGroup 3` the dicyclic group with twelve elements.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Portraits.ByTelephone

open Subgroup ReversedHalf

/-- The cyclic group with `n` elements. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

section

variable {G : Type*} [Group G] {a b : G}

/-- The powers of `a` have index `2`. -/
theorem index (hG : Nat.card G = 12) (ha : orderOf a = 6) : (zpowers a).index = 2 := by
  have := (zpowers a).index_mul_card
  rw [Nat.card_zpowers, ha, hG] at this
  omega

theorem exists_outside (hG : Nat.card G = 12) (ha : orderOf a = 6) : ∃ b, b ∉ zpowers a := by
  by_contra! h
  have := index hG ha
  rw [(eq_top_iff' _).2 h, index_top] at this
  omega

/-- A power of `a` is `aᵏ` with `k < 6`. -/
theorem small (ha : orderOf a = 6) {g : G} (hg : g ∈ zpowers a) : ∃ k < 6, a ^ k = g := by
  have fin : IsOfFinOrder a := orderOf_pos_iff.1 (by omega)
  obtain ⟨k, rfl⟩ := fin.mem_powers_iff_mem_zpowers.2 hg
  exact ⟨k % 6, Nat.mod_lt _ (by norm_num), by simp only; rw [← ha, pow_mod_orderOf]⟩

/-- Part (a). -/
theorem part_a (hG : Nat.card G = 12) (ha : orderOf a = 6) (b : G) :
    b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a⁻¹ := by
  have normal : (zpowers a).Normal := normal_of_index_eq_two (index hG ha)
  obtain ⟨k, hk, e⟩ := small ha (normal.conj_mem a (mem_zpowers a) b)
  have order : orderOf (a ^ k) = 6 := by
    rw [e, ← ha]; exact MulEquiv.orderOf_eq (MulAut.conj b) a
  have a6 : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
  have fin : IsOfFinOrder a := orderOf_pos_iff.1 (by omega)
  rw [fin.orderOf_pow, ha] at order
  rw [← e]
  -- the powers of `a` of order six are `a` and `a⁵`
  interval_cases k <;> norm_num at order
  · left; simp
  · right; exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, a6])

/-- If `b` does not turn `a` round, the group is commutative. -/
theorem commutative (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a)
    (x y : G) : x * y = y * x := by
  have ba : Commute b a := mul_inv_eq_iff_eq_mul.1 h
  have key (g : G) : ∃ (i : ℤ) (j : ℕ), g = a ^ i * b ^ j := by
    by_cases hg : g ∈ zpowers a
    · obtain ⟨i, rfl⟩ := hg
      exact ⟨i, 0, by simp⟩
    · obtain ⟨i, rfl⟩ := outside hi hb hg
      exact ⟨i, 1, by simp⟩
  obtain ⟨i, j, rfl⟩ := key x
  obtain ⟨k, l, rfl⟩ := key y
  have c (j : ℕ) (k : ℤ) : Commute (b ^ j) (a ^ k) := (ba.pow_left j).zpow_right k
  exact (((Commute.refl a).zpow_zpow i k).mul_right (c l i).symm).mul_left
    ((c j k).mul_right ((Commute.refl b).pow_pow j l))

/-- Part (b): the order of one element outside is two or four, and it names the group. -/
theorem part_b (hG : Nat.card G = 12) (ha : orderOf a = 6) (nc : ¬ ∀ x y : G, x * y = y * x)
    (hb : b ∉ zpowers a) :
    (orderOf b = 2 ∧ Nonempty (G ≃* DihedralGroup 6)) ∨
      (orderOf b = 4 ∧ Nonempty (G ≃* QuaternionGroup 3)) := by
  have hi := index hG ha
  have h := (part_a hG ha b).resolve_left fun h => nc (commutative hi hb h)
  by_cases h2 : b ^ 2 = 1
  · exact .inl ⟨order_two h2 hb, ha ▸ dihedral hi hb h h2⟩
  · obtain ⟨n, -, hn, -, -, e⟩ := dicyclic hi hb h h2
    obtain rfl : n = 3 := by omega
    exact .inr ⟨orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2)
      (ReversedHalf.part_a hi h).1, e⟩

/-! ### Part (c): the group is commutative -/

/-- `c = b³` is outside, and its square is `e` or `a³`. -/
theorem cube (hi : (zpowers a).index = 2) (ha : orderOf a = 6) (hb : b ∉ zpowers a) :
    b ^ 3 ∉ zpowers a ∧ ((b ^ 3) ^ 2 = 1 ∨ (b ^ 3) ^ 2 = a ^ 3) := by
  obtain ⟨k, hk⟩ := square_mem (b := b) hi
  have a6 : a ^ (6 : ℤ) = 1 := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast, ← ha, pow_orderOf_eq_one]
  refine ⟨fun h => hb ?_, ?_⟩
  · rw [pow_succ, hk] at h
    exact (mul_mem_cancel_left (zpow_mem_zpowers a k)).1 h
  · have e : (b ^ 3) ^ 2 = a ^ (k * 3) := by
      rw [← pow_mul, mul_comm, pow_mul, hk, zpow_mul, zpow_ofNat]
    rw [e]
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · left; rw [show 2 * l * 3 = 6 * l by ring, zpow_mul, a6, one_zpow]
    · right
      rw [show (2 * l + 1) * 3 = 6 * l + 3 by ring, zpow_add, zpow_mul, a6, one_zpow, one_mul,
        zpow_ofNat]

variable {c : G}

/-- If `c² = e`, the group is `C₆ × C₂`, and the elements of order two are `a³`, `c`, `a³c`. -/
theorem split (hG : Nat.card G = 12) (ha : orderOf a = 6) (com : ∀ x y : G, x * y = y * x)
    (hc : c ∉ zpowers a) (c2 : c ^ 2 = 1) :
    Nonempty (G ≃* C 6 × C 2) ∧ {g : G | orderOf g = 2} = {a ^ 3, c, a ^ 3 * c} ∧
      {g : G | orderOf g = 2}.ncard = 3 := by
  have hi := index hG ha
  have cm (x y : G) : Commute x y := com x y
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have oc : orderOf c = 2 := order_two c2 hc
  have half (g : G) := in_half (n := 3) (by norm_num) ha g
  have o3 := (half (a ^ 3)).2 rfl
  have set : {g : G | orderOf g = 2} = {a ^ 3, c, a ^ 3 * c} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hg
      by_cases mem : g ∈ zpowers a
      · exact .inl ((half g).1 ⟨mem, hg⟩)
      · obtain ⟨i, rfl⟩ := outside hi hc mem
        have sq1 : (a ^ i) ^ 2 = 1 := by
          have := pow_orderOf_eq_one (a ^ i * c)
          rwa [hg, (cm (a ^ i) c).mul_pow, c2, mul_one] at this
        by_cases one : a ^ i = 1
        · right; left; rw [one, one_mul]
        · right; right
          rw [(half (a ^ i)).1 ⟨zpow_mem_zpowers a i, orderOf_eq_prime sq1 one⟩]
    · rintro (rfl | rfl | rfl)
      · exact o3.2
      · exact oc
      · refine orderOf_eq_prime ?_ fun h => ?_
        · rw [(cm (a ^ 3) c).mul_pow, c2, mul_one, ← o3.2, pow_orderOf_eq_one]
        · exact hc ((mul_mem_cancel_left o3.1).1 (h ▸ one_mem _))
  refine ⟨?_, set, ?_⟩
  · -- `(aⁱ, cʲ) ↦ aⁱcʲ`
    let ea : C 6 ≃* zpowers a := mulEquivOfCyclicCardEq (by simp [Nat.card_zpowers, ha])
    let ec : C 2 ≃* zpowers c := mulEquivOfCyclicCardEq (by simp [Nat.card_zpowers, oc])
    let f : C 6 × C 2 →* G := MonoidHom.mk' (fun p => (ea p.1 : G) * ec p.2) (by
      intro p q
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
      exact (cm (ea q.1) (ec p.2)).mul_mul_mul_comm _ _)
    have injective : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      rintro ⟨p, q⟩ h
      have h : (ea p : G) * ec q = 1 := h
      have mem : (ec q : G) ∈ zpowers a :=
        (mul_mem_cancel_left (ea p).2).1 (h ▸ one_mem _)
      have q1 : (ec q : G) = 1 := by
        obtain ⟨i, hi⟩ := (ec q).2
        simp only at hi
        rcases Int.even_or_odd' i with ⟨l, rfl | rfl⟩
        · rw [← hi, zpow_mul, zpow_ofNat, c2, one_zpow]
        · rw [zpow_add, zpow_mul, zpow_ofNat, c2, one_zpow, one_mul, zpow_one] at hi
          exact (hc (hi ▸ mem)).elim
      rw [q1, mul_one] at h
      exact Prod.ext (ea.injective (Subtype.ext (h.trans (by simp))))
        (ec.injective (Subtype.ext (q1.trans (by simp))))
    have bij := (Nat.bijective_iff_injective_and_card f).2 ⟨injective, by simp [hG]⟩
    exact ⟨(MulEquiv.ofBijective f bij).symm⟩
  · rw [set, Set.ncard_eq_three]
    refine ⟨a ^ 3, c, a ^ 3 * c, fun h => hc (h ▸ o3.1), fun h => ?_, fun h => ?_, rfl⟩
    · rw [left_eq_mul] at h
      rw [h, orderOf_one] at oc
      omega
    · rw [right_eq_mul] at h
      have := o3.2
      rw [h, orderOf_one] at this
      omega

/-- If `c² = a³`, then `a²c` has order twelve, and `a³` is the only element of order two. -/
theorem whole (hG : Nat.card G = 12) (ha : orderOf a = 6) (com : ∀ x y : G, x * y = y * x)
    (hc : c ∉ zpowers a) (c2 : c ^ 2 = a ^ 3) :
    Nonempty (G ≃* C 12) ∧ {g : G | orderOf g = 2}.ncard = 1 := by
  have hi := index hG ha
  have cm (x y : G) : Commute x y := com x y
  have half (g : G) := in_half (n := 3) (by norm_num) ha g
  have o3 := (half (a ^ 3)).2 rfl
  have oc : orderOf c = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
    (by rw [pow_one, c2]; intro h; have := o3.2; rw [h, orderOf_one] at this; omega)
    (by rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, c2, ← o3.2, pow_orderOf_eq_one])
  have oa : orderOf (a ^ 2) = 3 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [ha]; norm_num), ha]
  have twelve : orderOf (a ^ 2 * c) = 12 := by
    rw [(cm (a ^ 2) c).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [oa, oc]; norm_num), oa, oc]
  constructor
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have cyc : IsCyclic G := isCyclic_of_orderOf_eq_card _ (twelve.trans hG.symm)
    exact ⟨mulEquivOfCyclicCardEq (by simp [hG])⟩
  · rw [Set.ncard_eq_one]
    refine ⟨a ^ 3, Set.ext fun g => ?_⟩
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← half g]
    refine ⟨fun hg => ⟨?_, hg⟩, fun hg => hg.2⟩
    by_contra out
    obtain ⟨i, rfl⟩ := outside hi hc out
    have e : a ^ (2 * i + 3) = 1 := by
      rw [zpow_add, mul_comm 2 i, zpow_mul, zpow_ofNat, zpow_ofNat, ← c2,
        ← (cm (a ^ i) c).mul_pow, ← hg, pow_orderOf_eq_one]
    have := orderOf_dvd_iff_zpow_eq_one.2 e
    rw [ha] at this
    omega

end

theorem dihedral_not_comm : ¬ ∀ x y : DihedralGroup 6, x * y = y * x := by decide

theorem dicyclic_not_comm : ¬ ∀ x y : QuaternionGroup 3, x * y = y * x := by
  intro h
  exact absurd (h (.a 1) (.xa 0)) (by decide)

/-- `x.grp.portrait.by-telephone.solution`: parts (a), (b) and (c). -/
theorem by_telephone :
    -- (a)
    (∀ (G : Type*) [Group G] (a b : G), Nat.card G = 12 → orderOf a = 6 → b ∉ zpowers a →
      b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a⁻¹) ∧
    -- (b) one question is enough
    (∀ (G : Type*) [Group G] (a : G), Nat.card G = 12 → orderOf a = 6 →
      (¬ ∀ x y : G, x * y = y * x) → (∃ b, b ∉ zpowers a) ∧ ∀ b, b ∉ zpowers a →
        (orderOf b = 2 ∨ orderOf b = 4) ∧
        (orderOf b = 2 ↔ Nonempty (G ≃* DihedralGroup 6)) ∧
        (orderOf b = 4 ↔ Nonempty (G ≃* QuaternionGroup 3))) ∧
    -- (b) without a question both groups are possible, and they are different
    ((Nat.card (DihedralGroup 6) = 12 ∧ (∃ a : DihedralGroup 6, orderOf a = 6) ∧
        ¬ ∀ x y : DihedralGroup 6, x * y = y * x) ∧
      (Nat.card (QuaternionGroup 3) = 12 ∧ (∃ a : QuaternionGroup 3, orderOf a = 6) ∧
        ¬ ∀ x y : QuaternionGroup 3, x * y = y * x) ∧
      IsEmpty (DihedralGroup 6 ≃* QuaternionGroup 3)) ∧
    -- (c)
    (∀ (G : Type*) [Group G] (a : G), Nat.card G = 12 → orderOf a = 6 →
      (∀ x y : G, x * y = y * x) →
        (Nonempty (G ≃* C 12) ∧ {g : G | orderOf g = 2}.ncard = 1) ∨
        (Nonempty (G ≃* C 6 × C 2) ∧ {g : G | orderOf g = 2}.ncard = 3)) ∧
    -- (c) both groups are possible
    (Nat.card (C 12) = 12 ∧ ∃ a : C 12, orderOf a = 6) ∧
    (Nat.card (C 6 × C 2) = 12 ∧ ∃ a : C 6 × C 2, orderOf a = 6) := by
  have differ : IsEmpty (DihedralGroup 6 ≃* QuaternionGroup 3) :=
    (reversed_half.{0}.2.2 3 (by norm_num)).2.2
  refine ⟨fun G _ a b hG ha _ => part_a hG ha b, fun G _ a hG ha nc =>
    ⟨exists_outside hG ha, fun b hb => ?_⟩, ⟨⟨DihedralGroup.nat_card, ⟨.r 1, ?_⟩,
    dihedral_not_comm⟩, ⟨?_, ⟨.a 1, ?_⟩, dicyclic_not_comm⟩, differ⟩, fun G _ a hG ha com => ?_,
    ⟨by simp, .ofAdd 2, ?_⟩, ⟨by simp, (.ofAdd 1, 1), ?_⟩⟩
  · rcases part_b hG ha nc hb with ⟨o, ⟨e⟩⟩ | ⟨o, ⟨e⟩⟩
    · exact ⟨.inl o, iff_of_true o ⟨e⟩, iff_of_false (by omega)
        fun ⟨e'⟩ => differ.false (e.symm.trans e')⟩
    · exact ⟨.inr o, iff_of_false (by omega) fun ⟨e'⟩ => differ.false (e'.symm.trans e),
        iff_of_true o ⟨e⟩⟩
  · exact DihedralGroup.orderOf_r_one
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · exact QuaternionGroup.orderOf_a_one
  · obtain ⟨b, hb⟩ := exists_outside hG ha
    obtain ⟨hc, c2 | c2⟩ := cube (index hG ha) ha hb
    · exact .inr ⟨(split hG ha com hc c2).1, (split hG ha com hc c2).2.2⟩
    · exact .inl (whole hG ha com hc c2)
  · rw [orderOf_ofAdd_eq_addOrderOf, show (2 : ZMod 12) = ((2 : ℕ) : ZMod 12) from rfl,
      ZMod.addOrderOf_coe _ (by norm_num)]
    norm_num
  · rw [Prod.orderOf_mk, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, orderOf_one]
    norm_num

end Arche.Lessons.Next.N11Portraits.ByTelephone
