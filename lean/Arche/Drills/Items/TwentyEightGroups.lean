import Arche.Drills.Items.TwentyAndTwentyEight
import Arche.Drills.Items.TwoRunsPSquaredQ
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Certificates for the drills of
`library/drills/dev.grp.classification.up-to-fifteen.twenty-eight-groups.yaml`. `C n` is, for `n > 0`,
the cyclic group with `n` elements: the residues modulo `n`, written multiplicatively. `DihedralGroup n`
is, for `n ≥ 3`, the group of the `2n` symmetries of a regular polygon with `n` corners. By convention
`DihedralGroup 1` has two elements and `DihedralGroup 2` is `C₂ × C₂`. `QuaternionGroup 2` is `Q₈`, with
`i = a 1` and `j = xa 0`, and `QuaternionGroup 3` is `Dic₃`; `quaternion_names` and
`dicyclic_of_rules` tie both to the descriptions in the drills. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TwentyEightGroups

open Subgroup TwentyAndTwentyEight
open TwoRunsPSquaredQ (C subgroupsOfOrder)

/-! ### A cyclic subgroup that is half of the group -/

section Half

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

theorem index_half (hn : 0 < n) (hG : Nat.card G = 2 * n) (ha : orderOf a = n) :
    (zpowers a).index = 2 := by
  have := (zpowers a).index_mul_card
  rw [Nat.card_zpowers, ha, hG] at this
  exact Nat.eq_of_mul_eq_mul_right hn this

theorem exists_outside (hn : 0 < n) (hG : Nat.card G = 2 * n) (ha : orderOf a = n) :
    ∃ b, b ∉ zpowers a := by
  by_contra! h
  have := index_half hn hG ha
  rw [(eq_top_iff' _).2 h, index_top] at this
  omega

/-- A cyclic subgroup of index two and one element outside it generate the whole group. -/
theorem generate (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) : closure {a, b} = ⊤ := by
  have ma : a ∈ closure {a, b} := subset_closure (by simp)
  have mb : b ∈ closure {a, b} := subset_closure (by simp)
  have le : zpowers a ≤ closure {a, b} := zpowers_le.2 ma
  rw [eq_top_iff']
  intro g
  by_cases hg : g ∈ zpowers a
  · exact le hg
  · have := (mul_mem_iff_of_index_two hi (a := g) (b := b)).2 (by simp [hg, hb])
    simpa using mul_mem (le this) (inv_mem mb)

/-- In a finite group an element of `⟨a⟩` is `aᵗ` with `t` smaller than the order of `a`. -/
theorem as_power [Finite G] {x : G} (hx : x ∈ zpowers a) : ∃ t < orderOf a, a ^ t = x := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hx
  obtain ⟨t, ht, h⟩ := hx
  exact ⟨t, Finset.mem_range.1 ht, h⟩

/-- If half of the group consists of powers of `a`, and an element `b` outside this half commutes
with `a`, the group is commutative. -/
theorem comm_of_half (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a = a * b) :
    ∀ x y : G, x * y = y * x := by
  have key : ∀ x ∈ closure {a, b}, ∀ y ∈ closure {a, b}, x * y = y * x := by
    intro x hx y hy
    refine closure_induction₂ (p := fun x y _ _ => x * y = y * x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro x y (rfl | rfl) (rfl | rfl) <;> simp [h]
    · intros; simp
    · intros; simp
    · intro x y z _ _ _ h1 h2
      exact (show Commute x z from h1).mul_left (show Commute y z from h2)
    · intro x y z _ _ _ h1 h2
      exact (show Commute z x from h1).mul_right (show Commute z y from h2)
    · intro x y _ _ h1
      exact (show Commute x y from h1).inv_left
    · intro x y _ _ h1
      exact (show Commute x y from h1).inv_right
  rw [generate hi hb] at key
  exact fun x y => key x trivial y trivial

/-- Let a group with `2n` elements have an element `a` of order `n`. If an element of order `2`
outside the powers of `a` inverts `a`, the group is the dihedral group, for `n ≥ 3` that of the
symmetries of a regular polygon. -/
theorem dihedral_of_rules [NeZero n] (hG : Nat.card G = 2 * n) (ha : orderOf a = n)
    (hb : b ∉ zpowers a) (h2 : b ^ 2 = 1) (h : b * a * b⁻¹ = a⁻¹) :
    Nonempty (G ≃* DihedralGroup n) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; have := NeZero.ne n; omega)
  have hi := powers_inj ha
  have hc (x : Multiplicative (ZMod n)) : b * powers a (ha ▸ pow_orderOf_eq_one a) x * b⁻¹ =
      powers a (ha ▸ pow_orderOf_eq_one a) x⁻¹ := by
    rw [map_inv, powers_apply, ← conj_pow, h, inv_pow]
  have ho : orderOf b = 2 := orderOf_eq_prime h2 fun e => hb (e ▸ one_mem _)
  have hd := disj_of_two hi h2 fun x e => hb (e ▸ by rw [powers_apply]; exact npow_mem_zpowers a _)
  exact Split.iso ⟨hc, hi, ho, hd, surj_of_card hi ho hd (by rw [hG]; simp [mul_comm])⟩
    (split_dihedral n)

/-- Let a group with `2n` elements have an element `a` of order `n`. If an element of order `2`
outside the powers of `a` commutes with `a`, the group is `Cₙ × C₂`. -/
theorem product_of_rules [NeZero n] (hG : Nat.card G = 2 * n) (ha : orderOf a = n)
    (hb : b ∉ zpowers a) (h2 : b ^ 2 = 1) (h : b * a * b⁻¹ = a) :
    Nonempty (G ≃* C n × C 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; have := NeZero.ne n; omega)
  have hi := powers_inj ha
  have hc (x : Multiplicative (ZMod n)) : b * powers a (ha ▸ pow_orderOf_eq_one a) x * b⁻¹ =
      powers a (ha ▸ pow_orderOf_eq_one a) x := by
    rw [powers_apply, ← conj_pow, h]
  have ho : orderOf b = 2 := orderOf_eq_prime h2 fun e => hb (e ▸ one_mem _)
  have hd := disj_of_two hi h2 fun x e => hb (e ▸ by rw [powers_apply]; exact npow_mem_zpowers a _)
  exact Split.iso ⟨hc, hi, ho, hd, surj_of_card hi ho hd (by rw [hG]; simp [mul_comm])⟩
    (split_prod n)

/-- A group that is generated by `a` of order `2n` and `b` with `b² = aⁿ` and `b a b⁻¹ = a⁻¹` is the
dicyclic group with `4n` elements, for `n ≥ 2`. For `n = 2` this is `Q₈`, and for `n = 3` it is
`Dic₃`. -/
theorem dicyclic_of_rules (hn : 2 ≤ n) (ha : orderOf a = 2 * n) (h2 : b ^ 2 = a ^ n)
    (h : b * a * b⁻¹ = a⁻¹) (hg : closure {a, b} = ⊤) : Nonempty (G ≃* QuaternionGroup n) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  let f := powers a (ha ▸ pow_orderOf_eq_one a : a ^ (2 * n) = 1)
  have hi : Function.Injective f := powers_inj ha
  have f1 : f (Multiplicative.ofAdd 1) = a := by
    change a ^ (1 : ZMod (2 * n)).val = a
    rw [ZMod.val_one'' (by omega), pow_one]
  have fn : f (Multiplicative.ofAdd (n : ZMod (2 * n))) = a ^ n := by
    change a ^ (n : ZMod (2 * n)).val = a ^ n
    rw [ZMod.val_natCast_of_lt (by omega)]
  have hc (x) : f x * b = b * f x⁻¹ := by
    have : b * f x * b⁻¹ = f x⁻¹ := by
      change b * a ^ _ * b⁻¹ = f x⁻¹
      rw [← conj_pow, h, map_inv, inv_pow]; rfl
    have e := congrArg (·⁻¹) this
    simp only [mul_inv_rev, inv_inv, ← map_inv] at e
    have e2 : b * f x⁻¹ * b⁻¹ = f x := by rw [mul_assoc]; exact e
    rw [← e2]; group
  let F : QuaternionGroup n →* G := MonoidHom.mk'
    (fun x => match x with
      | .a i => f (Multiplicative.ofAdd i)
      | .xa i => b * f (Multiplicative.ofAdd i)) (by
    rintro (i | i) (j | j)
    · simp only [QuaternionGroup.a_mul_a]
      rw [ofAdd_add, map_mul]
    · simp only [QuaternionGroup.a_mul_xa]
      rw [← mul_assoc, hc, mul_assoc, ← map_mul, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
    · simp only [QuaternionGroup.xa_mul_a]
      rw [ofAdd_add, map_mul, mul_assoc]
    · simp only [QuaternionGroup.xa_mul_xa]
      rw [show b * f (.ofAdd i) * (b * f (.ofAdd j)) = b * (f (.ofAdd i) * b) * f (.ofAdd j) by group,
        hc, ← mul_assoc, ← pow_two, h2, ← fn, ← map_mul, ← map_mul, ← ofAdd_neg, ← ofAdd_add,
        ← ofAdd_add]
      congr 2; ring)
  have out : ∀ x, b ≠ f x := by
    intro x e
    have c : b * a = a * b := by
      rw [e, ← f1, ← map_mul, ← map_mul]
      exact congrArg f (mul_comm _ _)
    rw [c, mul_inv_cancel_right] at h
    have : a ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [h]; exact mul_inv_cancel a
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
    omega
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) e
    · have : f (Multiplicative.ofAdd i) = f 1 := by rw [map_one]; exact e
      have := hi this
      rw [show i = 0 from this]; rfl
    · refine absurd ?_ (out (Multiplicative.ofAdd i)⁻¹)
      rw [map_inv]; exact eq_inv_of_mul_eq_one_left e
  have sur : Function.Surjective F := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hg, closure_le]
    rintro x (rfl | rfl)
    · exact ⟨.a 1, f1⟩
    · exact ⟨.xa 0, by change x * f 1 = x; rw [map_one, mul_one]⟩
  exact ⟨(MulEquiv.ofBijective F ⟨inj, sur⟩).symm⟩

end Half

/-! ### Twice a prime -/

/-- A group with `2p` elements, for an odd prime `p`, is cyclic or consists of the symmetries of a
regular polygon with `p` corners. -/
theorem order_two_p {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {G : Type*} [Group G]
    (hG : Nat.card G = 2 * p) : IsCyclic G ∨ Nonempty (G ≃* DihedralGroup p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp0 := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_left _ _)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right _ _)
  have out : b ∉ zpowers a := fun h => by
    have := orderOf_dvd_of_mem_zpowers h
    rw [ha, hb] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this).symm
  have hi := index_half hp0 hG ha
  have nor := normal_of_index_eq_two hi
  have hb2 : b ^ 2 = 1 := hb ▸ pow_orderOf_eq_one b
  obtain ⟨t, -, ht⟩ := as_power (nor.conj_mem a (mem_zpowers a) b)
  have t2 := twist_pow (n := 2) ha ht.symm (by rw [hb2]; simp)
  rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans t2) with h5 | h5
  · left
    have : t ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h5)
    rw [pow_eq_pow_iff_modEq.2 (ha ▸ this), pow_one] at ht
    have c : Commute a b := eq_mul_inv_iff_mul_eq.1 ht
    refine isCyclic_of_orderOf_eq_card (a * b) ?_
    rw [c.orderOf_mul_eq_mul_orderOf_of_coprime, ha, hb, hG, mul_comm]
    rw [ha, hb]
    exact (Nat.coprime_primes hp Nat.prime_two).2 h2
  · right
    have : t + 1 ≡ 0 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simp [h5])
    refine dihedral_of_rules hG ha out hb2 ?_
    rw [← ht, eq_inv_iff_mul_eq_one, ← pow_succ]
    exact (pow_eq_pow_iff_modEq.2 (ha ▸ this)).trans (pow_zero a)

/-! ### Eight elements -/

section Eight

variable {G : Type*} [Group G] {a b : G}

/-- What is possible for `b a b⁻¹` and `b²`, if `a` has order `4` in a group with eight
elements that is not cyclic. -/
theorem two_facts (hG : Nat.card G = 8) (ha : orderOf a = 4)
    (h8 : ∀ g : G, orderOf g ≠ 8) :
    (b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a⁻¹) ∧ (b ^ 2 = 1 ∨ b ^ 2 = a ^ 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hi := index_half (n := 4) (by norm_num) hG ha
  have nor := normal_of_index_eq_two hi
  have a4 : a ^ 4 = 1 := ha ▸ pow_orderOf_eq_one a
  have a2 : a ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  have mem : ∀ x ∈ zpowers a, x = 1 ∨ x = a ∨ x = a ^ 2 ∨ x = a⁻¹ := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := as_power hx
    rw [ha] at ht
    interval_cases t
    · simp
    · simp
    · simp
    · right; right; right
      rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact a4
  constructor
  · rcases mem _ (nor.conj_mem a (mem_zpowers a) b) with h | h | h | h
    · rw [conj_eq_one_iff] at h
      exact absurd (by rw [h, one_pow]) a2
    · exact .inl h
    · refine absurd ?_ a2
      have : b * a ^ 2 * b⁻¹ = 1 := by rw [← conj_pow, h, ← pow_mul]; exact a4
      rwa [conj_eq_one_iff] at this
    · exact .inr h
  · have b8 : b ^ 8 = 1 := by rw [← hG]; exact pow_card_eq_one'
    have b4 : b ^ 4 = 1 := by
      by_contra h
      exact h8 b (orderOf_eq_prime_pow (p := 2) (n := 2) h b8)
    rcases mem _ (sq_mem_of_index_two hi b) with h | h | h | h
    · exact .inl h
    · refine absurd ?_ a2
      rw [← h, ← pow_mul]; exact b4
    · exact .inr h
    · refine absurd ?_ a2
      rw [← inv_inj, ← inv_pow, ← h, ← pow_mul, inv_one]; exact b4

/-- The five groups with eight elements: `C₈`, `C₄ × C₂`, `C₂ × C₂ × C₂`, the symmetries of a square
and `Q₈`. -/
theorem list8 (hG : Nat.card G = 8) :
    Nonempty (G ≃* C 8) ∨ Nonempty (G ≃* C 4 × C 2) ∨
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_cases h8 : ∃ g : G, orderOf g = 8
  · left
    obtain ⟨g, hg⟩ := h8
    have := isCyclic_of_orderOf_eq_card g (hg.trans hG.symm)
    exact ⟨mulEquivOfCyclicCardEq (by rw [hG]; simp)⟩
  push Not at h8
  by_cases h2 : ∀ g : G, g ^ 2 = 1
  · right; right; left
    have com : ∀ x y : G, x * y = y * x := by
      intro x y
      have inv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_left (pow_two z ▸ h2 z)
      rw [← inv (x * y), mul_inv_rev, inv, inv]
    let _ : CommGroup G := { ‹Group G› with mul_comm := com }
    let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) fun x => h2 x.toMul
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
    have fr : Module.finrank (ZMod 2) (Additive G) = 3 := by
      have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive G)
      rw [show Nat.card (Additive G) = 2 ^ 3 from hG, Nat.card_zmod] at this
      exact (Nat.pow_right_injective le_rfl this).symm
    have e : Additive G ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2 :=
      LinearEquiv.ofFinrankEq _ _ (by rw [fr]; simp)
    exact ⟨MulEquiv.toAdditive.symm (e.toAddEquiv.trans (AddEquiv.refl _))⟩
  push Not at h2
  obtain ⟨a, ha2⟩ := h2
  have ha : orderOf a = 4 := by
    have a8 : a ^ 8 = 1 := by rw [← hG]; exact pow_card_eq_one'
    have a4 : a ^ 4 = 1 := by
      by_contra h
      exact h8 a (orderOf_eq_prime_pow (p := 2) (n := 2) h a8)
    exact orderOf_eq_prime_pow (p := 2) (n := 1) ha2 a4
  have a4 : a ^ 4 = 1 := ha ▸ pow_orderOf_eq_one a
  obtain ⟨b, hb⟩ := exists_outside (n := 4) (by norm_num) hG ha
  have hi := index_half (n := 4) (by norm_num) hG ha
  obtain ⟨h | h, k | k⟩ := two_facts hG ha h8 (b := b)
  · exact .inr (.inl (product_of_rules (n := 4) hG ha hb k h))
  · refine .inr (.inl (product_of_rules (n := 4) (b := a * b) hG ha ?_ ?_ ?_))
    · rwa [mul_mem_cancel_left (mem_zpowers a)]
    · have c : Commute a b := (mul_inv_eq_iff_eq_mul.1 h).symm
      rw [c.mul_pow, k, ← pow_add]; exact a4
    · rw [mul_inv_rev, show a * b * a * (b⁻¹ * a⁻¹) = a * (b * a * b⁻¹) * a⁻¹ by group, h]
      group
  · exact .inr (.inr (.inr (.inl (dihedral_of_rules (n := 4) hG ha hb k h))))
  · exact .inr (.inr (.inr (.inr (dicyclic_of_rules (n := 2) le_rfl ha k h (generate hi hb)))))

end Eight

/-! ### Twelve elements -/

section Twelve

variable {G : Type*} [Group G]

/-- A group with twelve elements that has an element of order `6`. -/
theorem list12_of_six (hG : Nat.card G = 12) {a : G} (ha : orderOf a = 6) :
    Nonempty (G ≃* C 12) ∨ Nonempty (G ≃* C 6 × C 2) ∨ Nonempty (G ≃* DihedralGroup 6) ∨
    Nonempty (G ≃* QuaternionGroup 3) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨b, hb⟩ := exists_outside (n := 6) (by norm_num) hG ha
  have hi := index_half (n := 6) (by norm_num) hG ha
  have nor := normal_of_index_eq_two hi
  have a6 : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
  have ne : ∀ k, 0 < k → k < 6 → a ^ k ≠ 1 := fun k h0 h h1 => by
    have := Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one h1); omega
  have bab : b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a⁻¹ := by
    obtain ⟨t, ht, h⟩ := as_power (nor.conj_mem a (mem_zpowers a) b)
    have o : orderOf (a ^ t) = 6 := by
      rw [h, ← ha]; exact orderOf_injective (MulAut.conj b).toMonoidHom (MulAut.conj b).injective a
    have p2 : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rw [orderOf_pow, ha] at o <;> norm_num at o
    rw [ha] at ht
    rw [← h]
    obtain rfl | rfl : t = 1 ∨ t = 5 := by omega
    · simp
    · right; rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact a6
  obtain ⟨t, ht, h⟩ := as_power (sq_mem_of_index_two hi b)
  rw [ha] at ht
  rcases bab with k | k
  · have com := comm_of_half hi hb (mul_inv_eq_iff_eq_mul.1 k)
    -- `d = b³` lies outside too, and its square is `e` or `a³`
    have hd : b ^ 3 ∉ zpowers a := fun h3 => hb (by
      have := mul_mem h3 (inv_mem (sq_mem_of_index_two hi b))
      rwa [pow_succ' b 2, mul_inv_cancel_right] at this)
    have d2 : (b ^ 3) ^ 2 = (a ^ 3) ^ t := by
      rw [← pow_mul, mul_comm, pow_mul, ← h, ← pow_mul, ← pow_mul, mul_comm]
    have a3 : (a ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact a6
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · rw [pow_mul, a3, one_pow] at d2
      exact .inr (.inl (product_of_rules (n := 6) hG ha hd d2 (by
        rw [com, inv_mul_cancel_left])))
    · rw [pow_add, pow_mul, a3, one_pow, one_mul, pow_one] at d2
      left
      have o4 : orderOf (b ^ 3) = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
        (by rw [pow_one, d2]; exact ne 3 (by norm_num) (by norm_num))
        (by rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, d2, a3])
      have o3 : orderOf (a ^ 2) = 3 := by rw [orderOf_pow, ha]; norm_num
      have : IsCyclic G := isCyclic_of_orderOf_eq_card (b ^ 3 * a ^ 2) (by
        rw [(show Commute (b ^ 3) (a ^ 2) from com _ _).orderOf_mul_eq_mul_orderOf_of_coprime
          (by rw [o4, o3]; norm_num), o4, o3, hG])
      exact ⟨mulEquivOfCyclicCardEq (by rw [hG]; simp)⟩
  · -- `b²` is inverted by `b` and commutes with it
    have e : b ^ 2 * b ^ 2 = 1 := by
      have : b * a ^ t * b⁻¹ = (a ^ t)⁻¹ := by rw [← conj_pow, k, inv_pow]
      rw [h, show b * b ^ 2 * b⁻¹ = b ^ 2 by group] at this
      nth_rw 2 [this]; exact mul_inv_cancel _
    obtain rfl | rfl : t = 0 ∨ t = 3 := by
      rw [← h, ← pow_add] at e
      by_contra! hc
      have : 6 ∣ t + t := ha ▸ orderOf_dvd_of_pow_eq_one e
      omega
    · rw [pow_zero] at h
      exact .inr (.inr (.inl (dihedral_of_rules (n := 6) hG ha hb h.symm k)))
    · exact .inr (.inr (.inr (dicyclic_of_rules (n := 3) (by norm_num) ha h.symm k
        (generate hi hb))))

theorem card_sylow_three (hG : Nat.card G = 12) (P : Sylow 3 G) [Finite G] : Nat.card P = 3 := by
  have := P.card_eq_multiplicity
  rw [this, hG, show 12 = 3 ^ 1 * 4 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_three.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]

/-- In a group with `12` elements that has only one subgroup of order `3` there is an element of order `6`. -/
theorem six_of_one [Finite G] (hG : Nat.card G = 12) (P : Sylow 3 G) (hP : (P : Subgroup G).Normal) :
    ∃ a : G, orderOf a = 6 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have cP := card_sylow_three hG P
  obtain ⟨⟨c, hc⟩, oc⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [cP])
  rw [Subgroup.orderOf_mk] at oc
  have c3 : c ^ 3 = 1 := oc ▸ pow_orderOf_eq_one c
  have eP : zpowers c = P := eq_of_le_of_card_ge (zpowers_le.2 hc) (by
    rw [Nat.card_zpowers, oc]; exact cP.le)
  have act : ∀ g : G, g * c = c * g ∨ g * c = c⁻¹ * g := by
    intro g
    have m := hP.conj_mem c hc g
    rw [← eP] at m
    obtain ⟨t, ht, h⟩ := as_power m
    rw [oc] at ht
    interval_cases t
    · rw [pow_zero, eq_comm, conj_eq_one_iff] at h
      rw [h, orderOf_one] at oc; omega
    · left; rw [pow_one] at h; exact (mul_inv_eq_iff_eq_mul.1 h.symm)
    · right
      rw [← mul_inv_eq_iff_eq_mul, ← h, eq_inv_iff_mul_eq_one, ← pow_succ]
      exact c3
  have inv : ∃ t : G, orderOf t = 2 ∧ t * c = c * t := by
    by_cases all : ∀ g : G, g * c = c * g
    · obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; norm_num)
      exact ⟨t, ht, all t⟩
    · push Not at all
      obtain ⟨g, hg⟩ := all
      let Z := centralizer {c}
      have mZ : ∀ x, x ∈ Z ↔ x * c = c * x := fun x => by
        rw [mem_centralizer_singleton_iff]; exact Iff.rfl
      have i2 : Z.index = 2 := index_eq_two_iff_exists_notMem_and.2 ⟨g, fun h => hg ((mZ g).1 h),
        fun x => by
          rcases act x with h | h
          · exact .inr ((mZ x).2 h)
          · left
            have hg' := (act g).resolve_left hg
            have : x * c⁻¹ = c * x := by
              have := congrArg (·⁻¹) (mul_inv_eq_iff_eq_mul.2 h)
              simp only [mul_inv_rev, inv_inv] at this
              rw [← mul_assoc] at this
              exact mul_inv_eq_iff_eq_mul.1 this
            rw [mZ, mul_assoc, hg', ← mul_assoc, this, mul_assoc]⟩
      have cZ := Z.index_mul_card
      rw [i2, hG] at cZ
      obtain ⟨⟨t, hZ⟩, ht⟩ := exists_prime_orderOf_dvd_card' (G := Z) 2 (by omega)
      rw [Subgroup.orderOf_mk] at ht
      exact ⟨t, ht, (mZ t).1 hZ⟩
  obtain ⟨t, ht, h⟩ := inv
  exact ⟨t * c, by
    rw [(show Commute t c from h).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ht, oc]; norm_num),
      ht, oc]⟩

/-- A group with `12` elements and four subgroups of order `3` is isomorphic to `A₄`. By Sylow's theorem there are
four if there is more than one. -/
theorem alternating_of_four [Finite G] (hG : Nat.card G = 12) (h4 : Nat.card (Sylow 3 G) = 4) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have own : ∀ P : Sylow 3 G, normalizer (P : Set G) = (P : Subgroup G) := by
    intro P
    refine (eq_of_le_of_card_ge le_normalizer ?_).symm
    have := (normalizer (P : Set G)).index_mul_card
    rw [← P.card_eq_index_normalizer, h4, hG] at this
    rw [show Nat.card (P : Subgroup G) = 3 from card_sylow_three hG P]
    change Nat.card (normalizer (P : Set G)) ≤ 3
    omega
  let e : Sylow 3 G ≃ Fin 4 := Finite.equivFinOfCardEq h4
  let ψ : G →* Equiv.Perm (Fin 4) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Sylow 3 G))
  have hψ : Function.Injective ψ := by
    refine e.permCongrHom.injective.comp ?_
    rw [injective_iff_map_eq_one]
    intro g hg
    have mem : ∀ P : Sylow 3 G, g ∈ (P : Subgroup G) := by
      intro P
      rw [← own P, ← Sylow.smul_eq_iff_mem_normalizer]
      exact congrArg (fun f : Equiv.Perm (Sylow 3 G) => f P) hg
    by_contra g1
    have eq : ∀ P : Sylow 3 G, zpowers g = P := by
      intro P
      have d := card_dvd_of_le (zpowers_le.2 (mem P))
      have c := card_sylow_three hG P
      refine eq_of_le_of_card_ge (zpowers_le.2 (mem P)) ?_
      rw [show Nat.card (P : Subgroup G) = 3 from c] at d ⊢
      rcases (Nat.dvd_prime Nat.prime_three).1 d with h | h
      · rw [Nat.card_zpowers, orderOf_eq_one_iff] at h; exact absurd h g1
      · exact h.ge
    have : Subsingleton (Sylow 3 G) := ⟨fun P Q => Sylow.ext ((eq P).symm.trans (eq Q))⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  have cr : Nat.card ψ.range = 12 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv, hG]
  have ri : ψ.range.index = 2 := by
    have := ψ.range.index_mul_card
    rw [cr, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 from rfl] at this
    omega
  exact ⟨(MonoidHom.ofInjective hψ).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two ri))⟩

/-- The five groups with twelve elements. -/
theorem list12 (hG : Nat.card G = 12) :
    Nonempty (G ≃* C 12) ∨ Nonempty (G ≃* C 6 × C 2) ∨ Nonempty (G ≃* DihedralGroup 6) ∨
    Nonempty (G ≃* QuaternionGroup 3) ∨ Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have d := P.card_dvd_index
  have i := (P : Subgroup G).index_mul_card
  rw [show Nat.card (P : Subgroup G) = 3 from card_sylow_three hG P, hG] at i
  rw [show (P : Subgroup G).index = 4 by omega] at d
  have m := card_sylow_modEq_one 3 G
  have le := Nat.le_of_dvd (by norm_num) d
  obtain h | h : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    unfold Nat.ModEq at m
    omega
  · have := Finite.card_le_one_iff_subsingleton.1 h.le
    obtain ⟨a, ha⟩ := six_of_one hG P P.normal_of_subsingleton
    rcases list12_of_six hG ha with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (alternating_of_four hG h))))

end Twelve

/-! ### The drills -/

/-- Drill `dev.grp.classification.up-to-fifteen.twenty-eight-groups/twenty-six`. Every group with `26`
elements that is not commutative has `13` elements of order `2`, `12` of order `13`, none of order `26`,
and `13` subgroups with `2` elements. The reasons: a group with `2p` elements is cyclic or the group of
the symmetries of a regular polygon with `p` corners, for every odd prime `p`; an element of order `26`
would make the group commutative; the reflections have order `2` and the turns other than `e` order `13`;
an element of order `2` forms a subgroup together with `e`. Such a group exists. -/
theorem twenty_six :
    (∀ (G : Type*) [Group G], Nat.card G = 26 → ¬ (∀ x y : G, x * y = y * x) →
      Nat.card {g : G // orderOf g = 2} = 13 ∧ Nat.card {g : G // orderOf g = 13} = 12 ∧
      Nat.card {g : G // orderOf g = 26} = 0 ∧ Nat.card {H : Subgroup G // Nat.card H = 2} = 13 ∧
      Nonempty (G ≃* DihedralGroup 13)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (G : Type*) [Group G], Nat.card G = 2 * p →
      IsCyclic G ∨ Nonempty (G ≃* DihedralGroup p)) ∧
    (∀ (G : Type*) [Group G] (g : G), Nat.card G = 26 → orderOf g = 26 → IsCyclic G) ∧
    ((∀ i, orderOf (.sr i : DihedralGroup 13) = 2) ∧
      ∀ i, i ≠ 0 → orderOf (.r i : DihedralGroup 13) = 13) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 2 → (zpowers g : Set G) = {1, g}) ∧
    (Nat.card (DihedralGroup 13) = 26 ∧ ¬ ∀ x y : DihedralGroup 13, x * y = y * x) := by
  refine ⟨fun G _ hG hc => ?_, fun p hp h2 G _ hG => order_two_p hp h2 hG, fun G _ g hG hg => ?_,
    ⟨fun i => DihedralGroup.orderOf_sr i, fun i hi => ?_⟩, fun G _ g hg => ?_,
    by rw [DihedralGroup.nat_card], dihedral_not_comm (by norm_num)⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain h | ⟨⟨e⟩⟩ := order_two_p (p := 13) (by norm_num) (by norm_num) hG
    · let _ := h.commGroup
      exact absurd (fun x y => mul_comm x y) hc
    have c2 : count G 2 = 13 := by
      rw [count_congr e, count_eq (order_dihedral 13)]; decide +kernel
    have c13 : count G 13 = 12 := by
      rw [count_congr e, count_eq (order_dihedral 13)]; decide +kernel
    have c26 : count G 26 = 0 := by
      rw [count_congr e, count_eq (order_dihedral 13)]; decide +kernel
    refine ⟨c2, c13, c26, ?_, ⟨e⟩⟩
    have := TwoRunsPSquaredQ.card_elements (G := G) Nat.prime_two
    rw [show Nat.card {g : G // orderOf g = 2} = 13 from c2] at this
    change subgroupsOfOrder G 2 = 13
    omega
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact isCyclic_of_orderOf_eq_card g (hg.trans hG.symm)
  · rw [order_dihedral]; revert i; decide +kernel
  · have g2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
    have : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
    ext x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := this.mem_powers_iff_mem_zpowers.2 hx
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> simp [pow_add, pow_mul, g2]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _

/-- Drill `…/all-outside-have-order-two`. In every group with `2n` elements in which `a` has order `n` and
all elements outside `⟨a⟩` have order `2`, each `b` outside inverts `a`. The group is commutative only
for `n = 1` and `n = 2`. The group of four elements in which every square is `e` is such a group for
`n = 2`, and it is commutative. The symmetries of a square are such a group with `n = 4`: a quarter turn
has order `4`, the elements outside its powers are the four reflections, and they have order `2`. -/
theorem all_outside_have_order_two :
    (∀ (G : Type*) [Group G] (n : ℕ) (a : G), 0 < n → Nat.card G = 2 * n → orderOf a = n →
      (∀ b, b ∉ zpowers a → orderOf b = 2) →
      (∀ b, b ∉ zpowers a → a * b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹) ∧
      (2 < n → ¬ ∀ x y : G, x * y = y * x) ∧ ((∀ x y : G, x * y = y * x) → n = 1 ∨ n = 2)) ∧
    (∃ a : C 2 × C 2, Nat.card (C 2 × C 2) = 2 * 2 ∧ orderOf a = 2 ∧
      (∀ b, b ∉ zpowers a → orderOf b = 2) ∧ (∀ x : C 2 × C 2, x ^ 2 = 1) ∧
      ∀ x y : C 2 × C 2, x * y = y * x) ∧
    (∃ a : DihedralGroup 4, a = .r 1 ∧ Nat.card (DihedralGroup 4) = 2 * 4 ∧ orderOf a = 4 ∧
      (∀ b, b ∉ zpowers a ↔ ∃ i, b = .sr i) ∧ (∀ b, b ∉ zpowers a → orderOf b = 2) ∧
      Nat.card {b // b ∉ zpowers a} = 4 ∧ ¬ Odd 4) := by
  refine ⟨fun G _ n a hn hG ha h => ?_, ?_, ?_⟩
  · have key : ∀ b, b ∉ zpowers a → a * b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹ := by
      intro b hb
      have hab : a * b ∉ zpowers a := by rwa [mul_mem_cancel_left (mem_zpowers a)]
      have b2 : b * b = 1 := by rw [← pow_two, ← h b hb]; exact pow_orderOf_eq_one b
      have ab2 : a * b * (a * b) = 1 := by
        rw [← pow_two, ← h _ hab]; exact pow_orderOf_eq_one _
      refine ⟨hab, ?_⟩
      rw [← eq_inv_of_mul_eq_one_left b2, eq_inv_iff_mul_eq_one, ← mul_left_cancel_iff (a := a),
        ← mul_right_cancel_iff (a := a⁻¹)]
      simpa [mul_assoc] using ab2
    have small : (∀ x y : G, x * y = y * x) → n = 1 ∨ n = 2 := by
      intro com
      obtain ⟨b, hb⟩ := exists_outside hn hG ha
      have := (key b hb).2
      rw [com b a, mul_inv_cancel_right] at this
      have a2 : a ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [this]; exact mul_inv_cancel a
      exact (Nat.dvd_prime Nat.prime_two).1 (ha ▸ orderOf_dvd_of_pow_eq_one a2)
    exact ⟨key, fun h2 com => by have := small com; omega, small⟩
  · have sq : ∀ x : C 2 × C 2, x ^ 2 = 1 := by decide
    refine ⟨(Multiplicative.ofAdd 1, 1), by simp, orderOf_eq_prime (sq _) (by decide),
      fun b hb => orderOf_eq_prime (sq b) fun h => hb (h ▸ one_mem _), sq, fun x y => mul_comm x y⟩
  · have mem : ∀ b : DihedralGroup 4, b ∉ zpowers (.r 1) ↔ ∃ i, b = .sr i := by
      rintro (i | i)
      · refine ⟨fun h => absurd ?_ h, fun ⟨j, hj⟩ => by cases hj⟩
        refine mem_zpowers_iff.2 ⟨(i.val : ℤ), ?_⟩
        rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      · refine ⟨fun _ => ⟨i, rfl⟩, fun _ h => ?_⟩
        obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
        rw [DihedralGroup.r_one_zpow] at hk
        cases hk
    refine ⟨.r 1, rfl, by rw [DihedralGroup.nat_card], DihedralGroup.orderOf_r_one, mem, ?_, ?_,
      by decide⟩
    · intro b hb
      obtain ⟨i, rfl⟩ := (mem b).1 hb
      exact DihedralGroup.orderOf_sr i
    · simp only [mem]
      rw [Nat.card_eq_fintype_card]; decide

/-- Drill `…/calculate-with-a-and-b`. In every group with `a` of order `4`, `b` outside `⟨a⟩`,
`b a b⁻¹ = a⁻¹` and `b² = a²`: for `i ≤ 3` the element `ba` is `aⁱ` or `aⁱb` only for `i = 3`, `b⁻¹` only
for `i = 2`, `(ab)²` only for `i = 2`, and `abab⁻¹` only for `i = 0`. In detail `ba = a³b`, `b⁻¹ = a²b`,
`(ab)² = a² = b²` and `abab⁻¹ = e`. Such `a` and `b` exist in `Q₈`. -/
theorem calculate_with_a_and_b :
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 4 → b ∉ zpowers a → b * a * b⁻¹ = a⁻¹ →
      b ^ 2 = a ^ 2 →
      (∀ i : ℕ, i ≤ 3 →
        ((b * a = a ^ i ∨ b * a = a ^ i * b) ↔ i = 3) ∧
        ((b⁻¹ = a ^ i ∨ b⁻¹ = a ^ i * b) ↔ i = 2) ∧
        (((a * b) ^ 2 = a ^ i ∨ (a * b) ^ 2 = a ^ i * b) ↔ i = 2) ∧
        ((a * b * a * b⁻¹ = a ^ i ∨ a * b * a * b⁻¹ = a ^ i * b) ↔ i = 0)) ∧
      b * a = a⁻¹ * b ∧ b * a = a ^ 3 * b ∧ b * (a ^ 2 * b) = 1 ∧ b⁻¹ = a ^ 2 * b ∧
      (a * b) ^ 2 = b ^ 2 ∧ (a * b) ^ 2 = a ^ 2 ∧ a * b * a * b⁻¹ = 1) ∧
    (∃ a b : QuaternionGroup 2, orderOf a = 4 ∧ b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹ ∧
      b ^ 2 = a ^ 2) := by
  constructor
  · intro G _ a b ha hb h h2
    have a4 : a ^ 4 = 1 := ha ▸ pow_orderOf_eq_one a
    have a3 : a⁻¹ = a ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact a4)).symm
    have e1 : b * a = a⁻¹ * b := mul_inv_eq_iff_eq_mul.1 h
    have e2 : b * a = a ^ 3 * b := by rw [e1, a3]
    have e3 : b * (a ^ 2 * b) = 1 := by
      have : b * a ^ 2 * b⁻¹ = (a ^ 2)⁻¹ := by rw [← conj_pow, h, inv_pow]
      rw [show b * (a ^ 2 * b) = b * a ^ 2 * b⁻¹ * b ^ 2 by group, this, h2, inv_mul_cancel]
    have e4 : b⁻¹ = a ^ 2 * b := inv_eq_of_mul_eq_one_right e3
    have e5 : (a * b) ^ 2 = b ^ 2 := by
      rw [show (a * b) ^ 2 = a * (b * a * b⁻¹) * b ^ 2 by simp [pow_two, mul_assoc], h, mul_inv_cancel, one_mul]
    have e6 : a * b * a * b⁻¹ = 1 := by
      rw [show a * b * a * b⁻¹ = a * (b * a * b⁻¹) by group, h, mul_inv_cancel]
    have pw : ∀ i ≤ 3, ∀ j ≤ 3, a ^ i = a ^ j → i = j := fun i hi j hj e =>
      pow_injOn_Iio_orderOf (by simp [ha]; omega) (by simp [ha]; omega) e
    have mix : ∀ i j : ℕ, a ^ i * b ≠ a ^ j := fun i j e => hb (by
      rw [eq_inv_mul_of_mul_eq e]
      exact mul_mem (inv_mem (npow_mem_zpowers a i)) (npow_mem_zpowers a j))
    have outer : ∀ i ≤ 3, ∀ j ≤ 3, ((a ^ j * b = a ^ i ∨ a ^ j * b = a ^ i * b) ↔ i = j) :=
      fun i hi j hj => ⟨fun e => e.elim (fun e => absurd e (mix _ _))
        fun e => pw i hi j hj (mul_right_cancel e).symm, fun e => .inr (by rw [e])⟩
    have inner : ∀ i ≤ 3, ∀ j ≤ 3, ((a ^ j = a ^ i ∨ a ^ j = a ^ i * b) ↔ i = j) :=
      fun i hi j hj => ⟨fun e => e.elim (fun e => pw i hi j hj e.symm)
        fun e => absurd e.symm (mix _ _), fun e => .inl (by rw [e])⟩
    refine ⟨fun i hi => ⟨?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5, e5.trans h2, e6⟩
    · rw [e2]; exact outer i hi 3 le_rfl
    · rw [e4]; exact outer i hi 2 (by norm_num)
    · rw [e5, h2]; exact inner i hi 2 (by norm_num)
    · rw [e6, ← pow_zero a]; exact inner i hi 0 (by norm_num)
  · refine ⟨.a 1, .xa 0, QuaternionGroup.orderOf_a_one, fun h => ?_, by decide, by decide⟩
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
    have c : (QuaternionGroup.xa 0 : QuaternionGroup 2) * .a 1 = .a 1 * .xa 0 := by
      rw [← hk]; exact (Commute.refl _).zpow_left k
    exact absurd c (by decide)

/-- Every subgroup is normal. -/
def AllNormal (G : Type*) [Group G] : Prop := ∀ H : Subgroup G, H.Normal

theorem allNormal_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : AllNormal G) :
    AllNormal H := fun K => by
  have := (h (K.comap e.toMonoidHom)).map e.toMonoidHom e.surjective
  rwa [map_comap_eq_self_of_surjective e.surjective] at this

theorem allNormal_of_comm {G : Type*} [Group G] (h : ∀ x y : G, x * y = y * x) : AllNormal G :=
  fun K => ⟨fun n hn g => by rwa [h g n, mul_inv_cancel_right]⟩

/-- The triples of residues modulo `2`. -/
abbrev Triples : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

theorem order_triples (x : Triples) : orderOf x = if x = 1 then 1 else 2 := by
  split
  · next h => rw [h, orderOf_one]
  · next h =>
    have : ∀ x : Triples, x ^ 2 = 1 := by decide
    exact orderOf_eq_prime (this x) h

/-- The eight elements of `QuaternionGroup 2` are `±1, ±i, ±j, ±k` with the rules of the quaternions:
`i = a 1`, `j = xa 0`, and `z = a 2` is `-1`. -/
theorem quaternion_names : ∃ i j k z : QuaternionGroup 2, i = .a 1 ∧ j = .xa 0 ∧ z = .a 2 ∧
    i * j = k ∧ j * i = z * k ∧ i ^ 2 = z ∧ j ^ 2 = z ∧ k ^ 2 = z ∧ z ^ 2 = 1 ∧
    (∀ x, z * x = x * z) ∧ [1, z, i, z * i, j, z * j, k, z * k].Nodup ∧
    ∀ x, x ∈ [1, z, i, z * i, j, z * j, k, z * k] :=
  ⟨.a 1, .xa 0, .a 1 * .xa 0, .a 2, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- In the five groups with eight elements: the number of elements of order `2`, the number of elements
of order `4`, and whether the group is commutative. -/
theorem table8 :
    (count (C 8) 2 = 1 ∧ count (C 8) 4 = 2 ∧ Comm (C 8)) ∧
    (count (C 4 × C 2) 2 = 3 ∧ count (C 4 × C 2) 4 = 4 ∧ Comm (C 4 × C 2)) ∧
    (count Triples 2 = 7 ∧ count Triples 4 = 0 ∧ Comm Triples) ∧
    (count (DihedralGroup 4) 2 = 5 ∧ count (DihedralGroup 4) 4 = 2 ∧ ¬ Comm (DihedralGroup 4)) ∧
    (count (QuaternionGroup 2) 2 = 1 ∧ count (QuaternionGroup 2) 4 = 6 ∧
      ¬ Comm (QuaternionGroup 2)) := by
  refine ⟨⟨?_, ?_, fun x y => mul_comm x y⟩, ⟨?_, ?_, fun x y => mul_comm x y⟩,
    ⟨?_, ?_, fun x y => mul_comm x y⟩, ⟨?_, ?_, dihedral_not_comm (by norm_num)⟩,
    ⟨?_, ?_, dicyclic_not_comm (by norm_num)⟩⟩
  · rw [count_eq (order_cyclic 8)]; decide
  · rw [count_eq (order_cyclic 8)]; decide
  · rw [count_eq (order_pair 4 2)]; decide
  · rw [count_eq (order_pair 4 2)]; decide
  · rw [count_eq order_triples]; decide
  · rw [count_eq order_triples]; decide
  · rw [count_eq (order_dihedral 4)]; decide
  · rw [count_eq (order_dihedral 4)]; decide
  · rw [count_eq (order_dicyclic 2)]; decide
  · rw [count_eq (order_dicyclic 2)]; decide

/-- In `Q₈` every subgroup is normal, since each element is carried to itself or to its inverse. -/
theorem quaternion_allNormal : AllNormal (QuaternionGroup 2) := fun K => ⟨fun n hn g => by
  have : ∀ g n : QuaternionGroup 2, g * n * g⁻¹ = n ∨ g * n * g⁻¹ = n⁻¹ := by decide
  rcases this g n with h | h <;> rw [h]
  · exact hn
  · exact inv_mem hn⟩

/-- Among the symmetries of a square, no reflection generates a normal subgroup. -/
theorem reflection_not_normal (i : ZMod 4) : ¬ (zpowers (.sr i : DihedralGroup 4)).Normal := by
  intro h
  have m := h.conj_mem _ (mem_zpowers _) (.r 1)
  obtain ⟨t, ht, e⟩ := as_power m
  rw [DihedralGroup.orderOf_sr] at ht
  clear h m
  revert e
  interval_cases t <;> revert i <;> decide

/-- Drill `…/force-the-quaternions`. For every group with eight elements, each of the following says that
the group is isomorphic to `Q₈`: it is not commutative and has exactly one element of order `2`; it has
six elements of order `4`; it is not commutative and all its subgroups are normal. The other two facts
hold in groups that are not `Q₈`: in `C₈`, and in every commutative group, all subgroups are normal, and
in `C₄ × C₂` the elements `a = (1, 0)` and `b = (1, 1)` have the square `(2, 0)`, `a` has order `4`, and
`b` lies outside `⟨a⟩`. The list of the five groups, the numbers of the explanation, and the reflection
in the symmetries of a square are proved too. -/
theorem force_the_quaternions :
    (∀ (G : Type*) [Group G], Nat.card G = 8 →
      ((¬ (∀ x y : G, x * y = y * x) ∧ Nat.card {g : G // orderOf g = 2} = 1) ↔
        Nonempty (G ≃* QuaternionGroup 2)) ∧
      (Nat.card {g : G // orderOf g = 4} = 6 ↔ Nonempty (G ≃* QuaternionGroup 2)) ∧
      ((¬ (∀ x y : G, x * y = y * x) ∧ ∀ H : Subgroup G, H.Normal) ↔
        Nonempty (G ≃* QuaternionGroup 2))) ∧
    (Nat.card (C 8) = 8 ∧ (∀ H : Subgroup (C 8), H.Normal) ∧
      ¬ Nonempty (C 8 ≃* QuaternionGroup 2)) ∧
    (∃ a b : C 4 × C 2, a = (.ofAdd 1, .ofAdd 0) ∧ b = (.ofAdd 1, .ofAdd 1) ∧
      Nat.card (C 4 × C 2) = 8 ∧ orderOf a = 4 ∧ b ∉ zpowers a ∧ b ^ 2 = a ^ 2 ∧
      a ^ 2 = (.ofAdd 2, .ofAdd 0) ∧ ¬ Nonempty (C 4 × C 2 ≃* QuaternionGroup 2)) ∧
    (∀ (G : Type*) [Group G], (∀ x y : G, x * y = y * x) → ∀ H : Subgroup G, H.Normal) ∧
    (∀ i, orderOf (.sr i : DihedralGroup 4) = 2 ∧
      ¬ (zpowers (.sr i : DihedralGroup 4)).Normal) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 →
      Nonempty (G ≃* C 8) ∨ Nonempty (G ≃* C 4 × C 2) ∨ Nonempty (G ≃* Triples) ∨
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2)) ∧
    (count (C 8) 2 = 1 ∧ count (C 4 × C 2) 2 = 3 ∧ count Triples 2 = 7 ∧
      count (DihedralGroup 4) 2 = 5 ∧ count (QuaternionGroup 2) 2 = 1) ∧
    (count (C 8) 4 = 2 ∧ count (C 4 × C 2) 4 = 4 ∧ count Triples 4 = 0 ∧
      count (DihedralGroup 4) 4 = 2 ∧ count (QuaternionGroup 2) 4 = 6) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩ := table8
  refine ⟨fun G _ hG => ?_, ⟨by simp, allNormal_of_comm a3, fun ⟨e⟩ => e3 ((comm_congr e).1 a3)⟩,
    ⟨_, _, rfl, rfl, by simp, ?_, fun h => ?_, by decide, by decide,
      fun ⟨e⟩ => e3 ((comm_congr e).1 b3)⟩, fun G _ h => allNormal_of_comm h,
    fun i => ⟨DihedralGroup.orderOf_sr i, reflection_not_normal i⟩, fun G _ hG => list8 hG,
    ⟨a1, b1, c1, d1, e1⟩, ⟨a2, b2, c2, d2, e2⟩⟩
  · have back : Nonempty (G ≃* QuaternionGroup 2) → ¬ Comm G ∧ count G 2 = 1 ∧ count G 4 = 6 ∧
        AllNormal G := fun ⟨e⟩ => ⟨fun h => e3 ((comm_congr e).1 h), (count_congr e 2).trans e1,
      (count_congr e 4).trans e2, allNormal_congr e.symm quaternion_allNormal⟩
    refine ⟨⟨fun ⟨h, k⟩ => ?_, fun h => ⟨(back h).1, (back h).2.1⟩⟩,
      ⟨fun h => ?_, fun h => (back h).2.2.1⟩, ⟨fun ⟨h, k⟩ => ?_, fun h => ⟨(back h).1, (back h).2.2.2⟩⟩⟩
    · change count G 2 = 1 at k
      rcases list8 hG with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h'
      · exact absurd ((comm_congr e).2 a3) h
      · exact absurd ((comm_congr e).2 b3) h
      · exact absurd ((comm_congr e).2 c3) h
      · rw [count_congr e, d1] at k; omega
      · exact h'
    · change count G 4 = 6 at h
      rcases list8 hG with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h'
      · rw [count_congr e, a2] at h; omega
      · rw [count_congr e, b2] at h; omega
      · rw [count_congr e, c2] at h; omega
      · rw [count_congr e, d2] at h; omega
      · exact h'
    · rcases list8 hG with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h'
      · exact absurd ((comm_congr e).2 a3) h
      · exact absurd ((comm_congr e).2 b3) h
      · exact absurd ((comm_congr e).2 c3) h
      · exact absurd (allNormal_congr e k _) (reflection_not_normal 0)
      · exact h'
  · rw [order_pair]; decide
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
    have := congrArg Prod.snd hk
    rw [Prod.pow_snd] at this
    simp only [ofAdd_zero, one_zpow] at this
    exact absurd this (by decide)

/-- A turn by a third in `S₃`, together with the element of order `2` in `C₂`. -/
theorem order_six : orderOf ((finRotate 3, .ofAdd 1) : Equiv.Perm (Fin 3) × C 2) = 6 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide +kernel, by decide +kernel⟩

/-- The symmetries of a regular hexagon that preserve one of the two equilateral triangles on every second corner:
the turns and the reflections with even numbers. -/
def triangle : Subgroup (DihedralGroup 6) where
  carrier := {x | x ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, .sr 4]}
  one_mem' := by decide
  mul_mem' := by
    have : ∀ x y : DihedralGroup 6, x ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, .sr 4] →
        y ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, .sr 4] →
        x * y ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, (.sr 4 : DihedralGroup 6)] := by decide
    exact fun {x y} => this x y
  inv_mem' := by
    have : ∀ x : DihedralGroup 6, x ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, .sr 4] →
        x⁻¹ ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, (.sr 4 : DihedralGroup 6)] := by decide
    exact fun {x} => this x

instance : DecidablePred (· ∈ triangle) := fun x =>
  inferInstanceAs (Decidable (x ∈ [.r 0, .r 2, .r 4, .sr 0, .sr 2, .sr 4]))

/-- The number of elements of order `2`, by `g² = e` and `g ≠ e`. -/
theorem count_two (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    count G 2 = (Finset.univ.filter fun g : G => g ^ 2 = 1 ∧ g ≠ 1).card := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [orderOf_eq_prime_iff]

/-- Drill `…/product-with-twelve`. `S₃ × C₂` has `12` elements and is isomorphic to `D₆`, the group of the
symmetries of a regular hexagon. It is not isomorphic to `C₆ × C₂`, to `A₄` or to `Dic₃`. The reasons: it is
not commutative; an element of order `3` and one of order `2` give an element of order `6`, and `A₄` has
none; it has seven elements of order `2`, the `(x, e)` and `(x, h)` for the exchanges `x` and `(e, h)`, and
`Dic₃` has one. Every group that is generated by `a` of order `6` and `b` with `b² = a³` and
`b a b⁻¹ = a⁻¹` is `Dic₃`, and there is one. Every group with `12` elements is one of five. In `D₆` the six
symmetries that preserve the equilateral triangle on every second corner form a subgroup isomorphic to `S₃`, and the half turn lies outside it,
has order `2` and commutes with everything. -/
theorem product_with_twelve :
    (Nat.card (Equiv.Perm (Fin 3) × C 2) = 12 ∧
      Nonempty (Equiv.Perm (Fin 3) × C 2 ≃* DihedralGroup 6) ∧
      ¬ Nonempty (Equiv.Perm (Fin 3) × C 2 ≃* C 6 × C 2) ∧
      ¬ Nonempty (Equiv.Perm (Fin 3) × C 2 ≃* alternatingGroup (Fin 4)) ∧
      ¬ Nonempty (Equiv.Perm (Fin 3) × C 2 ≃* QuaternionGroup 3)) ∧
    ((¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x) ∧
      (¬ ∀ x y : Equiv.Perm (Fin 3) × C 2, x * y = y * x) ∧
      (∀ x : Equiv.Perm (Fin 3), orderOf x = 3 → ∀ h : C 2, orderOf h = 2 → orderOf (x, h) = 6) ∧
      (∀ g : alternatingGroup (Fin 4), orderOf g ≠ 6) ∧
      count (Equiv.Perm (Fin 3) × C 2) 2 = 7 ∧
      (∀ g : Equiv.Perm (Fin 3) × C 2, orderOf g = 2 ↔
        (g.1.IsSwap ∧ (g.2 = 1 ∨ g.2 = .ofAdd 1)) ∨ g = (1, .ofAdd 1)) ∧
      count (QuaternionGroup 3) 2 = 1) ∧
    ((∀ (G : Type*) [Group G] (a b : G), orderOf a = 6 → b ^ 2 = a ^ 3 → b * a * b⁻¹ = a⁻¹ →
        closure {a, b} = ⊤ → Nonempty (G ≃* QuaternionGroup 3)) ∧
      ∃ a b : QuaternionGroup 3, orderOf a = 6 ∧ b ^ 2 = a ^ 3 ∧ b * a * b⁻¹ = a⁻¹ ∧
        closure {a, b} = ⊤) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 12 →
      Nonempty (G ≃* C 12) ∨ Nonempty (G ≃* C 6 × C 2) ∨ Nonempty (G ≃* DihedralGroup 6) ∨
      Nonempty (G ≃* QuaternionGroup 3) ∨ Nonempty (G ≃* alternatingGroup (Fin 4))) ∧
    (Nonempty (triangle ≃* Equiv.Perm (Fin 3)) ∧ (.r 3 : DihedralGroup 6) ∉ triangle ∧
      orderOf (.r 3 : DihedralGroup 6) = 2 ∧ ∀ x : DihedralGroup 6, .r 3 * x = x * .r 3) := by
  have s3 : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide +kernel
  have nc : ¬ Comm (Equiv.Perm (Fin 3) × C 2) := by unfold Comm; decide +kernel
  have cG : Nat.card (Equiv.Perm (Fin 3) × C 2) = 12 := by
    rw [Nat.card_prod, Nat.card_perm]; simp [Nat.factorial]
  have a4 : ∀ g : alternatingGroup (Fin 4), orderOf g ≠ 6 := by
    intro g hg
    have : ∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide +kernel
    rcases this g with h | h
    all_goals
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)
      omega
  have c7 : count (Equiv.Perm (Fin 3) × C 2) 2 = 7 := by rw [count_two]; decide +kernel
  have c1 : count (QuaternionGroup 3) 2 = 1 := by rw [count_eq (order_dicyclic 3)]; decide
  have out : ((Equiv.swap 0 1, 1) : Equiv.Perm (Fin 3) × C 2) ∉
      zpowers ((finRotate 3, .ofAdd 1) : Equiv.Perm (Fin 3) × C 2) := by
    intro h
    obtain ⟨t, ht, e⟩ := as_power h
    rw [order_six] at ht
    revert e
    interval_cases t <;> decide +kernel
  have three : ∀ (H : Type) [Group H], Nat.card H = 6 → (¬ ∀ x y : H, x * y = y * x) →
      Nonempty (H ≃* DihedralGroup 3) := fun H _ hH hc =>
    (order_two_p (p := 3) (by norm_num) (by norm_num) hH).resolve_left fun h => by
      let _ := h.commGroup
      exact hc fun x y => mul_comm x y
  refine ⟨⟨cG, dihedral_of_rules (n := 6) cG order_six out (by decide +kernel) (by decide +kernel),
      fun ⟨e⟩ => nc ((comm_congr e).2 fun x y => mul_comm x y),
      fun ⟨e⟩ => a4 (e (finRotate 3, .ofAdd 1)) (by rw [MulEquiv.orderOf_eq, order_six]),
      fun ⟨e⟩ => ?_⟩, ⟨s3, nc, fun x hx h hh => by rw [Prod.orderOf_mk, hx, hh]; rfl, a4, c7, ?_, c1⟩,
    ⟨fun G _ a b ha h2 h hg => dicyclic_of_rules (n := 3) (by norm_num) ha h2 h hg, ?_⟩,
    fun G _ hG => list12 hG, ⟨?_, by decide, orderOf_eq_prime (by decide) (by decide), by decide⟩⟩
  · have := count_congr e 2
    omega
  · have sw : ∀ x : Equiv.Perm (Fin 3), x.IsSwap ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
      unfold Equiv.Perm.IsSwap; decide +kernel
    simp only [orderOf_eq_prime_iff, sw]
    decide +kernel
  · have o : orderOf (.a 1 : QuaternionGroup 3) = 6 := QuaternionGroup.orderOf_a_one
    have cQ : Nat.card (QuaternionGroup 3) = 2 * 6 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    refine ⟨.a 1, .xa 0, o, by decide, by decide,
      generate (index_half (by norm_num) cQ o) fun h => ?_⟩
    obtain ⟨t, ht, e⟩ := as_power h
    rw [o] at ht
    revert e
    interval_cases t <;> decide
  · obtain ⟨e⟩ := three (Equiv.Perm (Fin 3)) (by rw [Nat.card_perm]; simp [Nat.factorial]) s3
    obtain ⟨f⟩ := three triangle (by rw [Nat.card_eq_fintype_card]; decide) (by decide)
    exact ⟨f.trans e.symm⟩

/-- `A₄`, the even permutations of four things. -/
abbrev A4 : Type := alternatingGroup (Fin 4)

/-- The elements of `A₄` that leave the thing `k` in place. -/
def keep (k : Fin 4) : Subgroup A4 where
  carrier := {g | (g : Equiv.Perm (Fin 4)) k = k}
  one_mem' := rfl
  mul_mem' := fun {x y} hx hy => by
    change (x : Equiv.Perm (Fin 4)) ((y : Equiv.Perm (Fin 4)) k) = k
    rw [show (y : Equiv.Perm (Fin 4)) k = k from hy]; exact hx
  inv_mem' := fun {x} hx => by
    change (x : Equiv.Perm (Fin 4))⁻¹ k = k
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (show (x : Equiv.Perm (Fin 4)) k = k from hx).symm

theorem mem_keep (k : Fin 4) (g : A4) : g ∈ keep k ↔ (g : Equiv.Perm (Fin 4)) k = k := Iff.rfl

instance (k : Fin 4) : DecidablePred (· ∈ keep k) := fun g =>
  inferInstanceAs (Decidable ((g : Equiv.Perm (Fin 4)) k = k))

theorem card_keep (k : Fin 4) : Nat.card (keep k) = 3 := by
  rw [Nat.card_eq_fintype_card]; revert k; decide +kernel

/-- The subgroup `gHg⁻¹`. -/
def carried {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- `g` carries the subgroup that belongs to `k` to the one that belongs to `g(k)`. -/
theorem carried_keep (g : A4) (k : Fin 4) :
    carried g (keep k) = keep ((g : Equiv.Perm (Fin 4)) k) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ((g * y * g⁻¹ : A4) : Equiv.Perm (Fin 4)) _ = _
    simp [show (y : Equiv.Perm (Fin 4)) k = k from hy]
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, by simp [mul_assoc]⟩
    change ((g⁻¹ * x * g : A4) : Equiv.Perm (Fin 4)) k = k
    simp [show (x : Equiv.Perm (Fin 4)) _ = _ from hx]

/-- The four subgroups of order `3` belong to the four things. -/
theorem keep_bijective : Function.Bijective
    (fun k => ⟨keep k, card_keep k⟩ : Fin 4 → {H : Subgroup A4 // Nat.card H = 3}) := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun k l h => ?_, ?_⟩
  · have e : keep k = keep l := congrArg Subtype.val h
    have : ∀ k l : Fin 4, (∀ g : A4, g ∈ keep k ↔ g ∈ keep l) → k = l := by decide +kernel
    exact this k l fun g => by rw [e]
  · have c := TwoRunsPSquaredQ.card_elements (G := A4) Nat.prime_three
    have e : Nat.card {g : A4 // orderOf g = 3} = 8 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : A4 => orderOf_eq_prime_iff),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
    rw [e] at c
    change _ = subgroupsOfOrder A4 3
    rw [Nat.card_fin]; omega

/-- The number of subgroups `H` of order `3` with `gHg⁻¹ = H`. -/
noncomputable def kept (g : A4) : ℕ :=
  Nat.card {H : Subgroup A4 // Nat.card H = 3 ∧ carried g H = H}

/-- `g` keeps as many subgroups of order `3` as it leaves things in place. -/
theorem kept_eq (g : A4) :
    kept g = (Finset.univ.filter fun k => (g : Equiv.Perm (Fin 4)) k = k).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun k => ⟨keep k.1, card_keep _, by
    rw [carried_keep, k.2]⟩) ⟨fun k l h => ?_, ?_⟩)
  · exact Subtype.ext (keep_bijective.1 (Subtype.ext (congrArg (fun H => H.1) h)))
  · rintro ⟨H, hH, e⟩
    obtain ⟨k, hk⟩ := keep_bijective.2 ⟨H, hH⟩
    have hk : keep k = H := congrArg Subtype.val hk
    subst hk
    rw [carried_keep] at e
    exact ⟨⟨k, keep_bijective.1 (Subtype.ext e)⟩, rfl⟩

/-- Drill `…/subgroups-kept-in-place`. `A₄` has `12` elements and four subgroups of order `3`. The number
of these with `gHg⁻¹ = H` is four for `1` element `g`, two for none, one for `8`, and none for `3`. Each of
the four subgroups consists of the elements that leave one of the four things in place, `g` carries the
subgroup of `k` to that of `g(k)`, and `g` keeps as many subgroups as it leaves things in place. The numbers
belong to `e`, to the three-cycles, and to the products of two exchanges without a common thing. -/
theorem subgroups_kept_in_place :
    (Nat.card A4 = 12 ∧ Nat.card {H : Subgroup A4 // Nat.card H = 3} = 4) ∧
    (Nat.card {g : A4 // kept g = 4} = 1 ∧ Nat.card {g : A4 // kept g = 2} = 0 ∧
      Nat.card {g : A4 // kept g = 1} = 8 ∧ Nat.card {g : A4 // kept g = 0} = 3) ∧
    (Function.Bijective
      (fun k => ⟨keep k, card_keep k⟩ : Fin 4 → {H : Subgroup A4 // Nat.card H = 3}) ∧
      (∀ k (g : A4), g ∈ keep k ↔ (g : Equiv.Perm (Fin 4)) k = k) ∧
      ∀ (g : A4) k, carried g (keep k) = keep ((g : Equiv.Perm (Fin 4)) k)) ∧
    (∀ g : A4, kept g = Nat.card {k // (g : Equiv.Perm (Fin 4)) k = k}) ∧
    (∀ g : A4, (kept g = 4 ↔ g = 1) ∧ (kept g = 1 ↔ (g : Equiv.Perm (Fin 4)).IsThreeCycle) ∧
      (kept g = 0 ↔ ∃ x y z w : Fin 4, [x, y, z, w].Nodup ∧
        (g : Equiv.Perm (Fin 4)) = Equiv.swap x y * Equiv.swap z w)) := by
  refine ⟨⟨by rw [Nat.card_eq_fintype_card]; decide +kernel, ?_⟩, ?_,
    ⟨keep_bijective, mem_keep, carried_keep⟩, fun g => ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ keep_bijective), Nat.card_fin]
  · simp only [kept_eq, Nat.card_eq_fintype_card]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Fintype.card_subtype] <;> decide +kernel
  · rw [kept_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · simp only [kept_eq, ← card_supportFinset_eq_three_iff]
    decide +kernel

/-! ### Subgroups with half of the elements -/

section Sets

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The sets of `m` elements that contain `e` and are closed under products. -/
def closedSets (m : ℕ) : Finset (Finset G) :=
  (Finset.univ.powersetCard m).filter fun S => 1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

variable {G}

/-- In a finite group such a set is a subgroup. -/
def ofSet (m : ℕ) (S : closedSets G m) : Subgroup G :=
  have h := (Finset.mem_filter.1 S.2).2
  { carrier := {x | x ∈ S.1}
    one_mem' := h.1
    mul_mem' := fun {x y} hx hy => h.2 x hx y hy
    inv_mem' := fun {x} hx => by
      have pw : ∀ k : ℕ, x ^ k ∈ S.1 := fun k => by
        induction k with
        | zero => rw [pow_zero]; exact h.1
        | succ k ih => rw [pow_succ]; exact h.2 _ ih _ hx
      change x⁻¹ ∈ S.1
      rw [inv_eq_of_mul_eq_one_left (a := x ^ (orderOf x - 1)) (by
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one])]
      exact pw _ }

theorem mem_ofSet (m : ℕ) (S : closedSets G m) (x : G) : x ∈ ofSet m S ↔ x ∈ S.1 := Iff.rfl

theorem card_ofSet (m : ℕ) (S : closedSets G m) : Nat.card (ofSet m S) = m := by
  have h := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 S.2).1).2
  exact (Nat.card_eq_finsetCard S.1).trans h

/-- Every subgroup with `m` elements comes from such a set. -/
theorem exists_set {m : ℕ} (H : Subgroup G) (hH : Nat.card H = m) :
    ∃ S : closedSets G m, ofSet m S = H := by
  classical
  let S : Finset G := Finset.univ.filter (· ∈ H)
  have hS : ∀ x, x ∈ S ↔ x ∈ H := by simp [S]
  refine ⟨⟨S, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨S.subset_univ, ?_⟩, (hS 1).2 H.one_mem,
    fun x hx y hy => (hS _).2 (H.mul_mem ((hS x).1 hx) ((hS y).1 hy))⟩⟩, ?_⟩
  · rw [← hH, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · ext x; exact hS x

/-- So these sets count the subgroups with `m` elements. -/
theorem count_sets (m : ℕ) : subgroupsOfOrder G m = (closedSets G m).card := by
  have : Function.Bijective
      (fun S => ⟨ofSet m S, card_ofSet m S⟩ : closedSets G m → {H : Subgroup G // Nat.card H = m}) :=
    ⟨fun S T h => Subtype.ext (Finset.ext fun x => by
      rw [← mem_ofSet m S, ← mem_ofSet m T, show ofSet m S = ofSet m T from congrArg Subtype.val h]),
      fun ⟨H, hH⟩ => by obtain ⟨S, hS⟩ := exists_set H hH; exact ⟨S, Subtype.ext hS⟩⟩
  rw [subgroupsOfOrder, ← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_eq_finsetCard]

end Sets

/-- The number of subgroups that contain exactly half of the elements of a finite group. (For an infinite group
`Nat.card` is `0`, and the equation does not say this.) -/
noncomputable def halves (G : Type*) [Group G] : ℕ :=
  Nat.card {H : Subgroup G // 2 * Nat.card H = Nat.card G}

theorem halves_eq {G : Type*} [Group G] {m : ℕ} (hG : Nat.card G = 2 * m) :
    halves G = subgroupsOfOrder G m :=
  Nat.card_congr (Equiv.subtypeEquivRight fun H => by rw [hG]; omega)

/-- A subgroup with `m` elements that contains `g` of order `m` consists of the powers of `g`. -/
theorem eq_powers {G : Type*} [Group G] {m : ℕ} (hm : 0 < m) {H : Subgroup G} {g : G}
    (hH : Nat.card H = m) (hg : g ∈ H) (o : orderOf g = m) : H = zpowers g := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  exact (eq_of_le_of_card_ge (zpowers_le.2 hg) (by rw [Nat.card_zpowers, hH, o])).symm

/-- The triples with `c₁x₁ + c₂x₂ + c₃x₃ = 0`. -/
def vanish (c x : Triples) : Prop :=
  c.toAdd.1 * x.toAdd.1 + c.toAdd.2.1 * x.toAdd.2.1 + c.toAdd.2.2 * x.toAdd.2.2 = 0

instance (c x : Triples) : Decidable (vanish c x) := inferInstanceAs (Decidable (_ = _))

/-- A subgroup with half of the elements of a finite group contains all squares. -/
theorem squares {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : 2 * Nat.card H = Nat.card G) (x : G) : x ^ 2 ∈ H := by
  have pos : 0 < Nat.card H := Nat.card_pos
  have := H.index_mul_card
  exact sq_mem_of_index_two (Nat.eq_of_mul_eq_mul_right pos (by omega)) x

set_option maxRecDepth 100000 in
/-- Drill `…/how-many-of-index-two`. The number of subgroups that contain exactly half of the elements is
`3` for `Q₈`, `7` for `C₂ × C₂ × C₂`, `1` for the symmetries of a regular pentagon, and `1` for every group
that is generated by `a` of order `6` and `b` with `b² = a³` and `b a b⁻¹ = a⁻¹`. In a finite group each such
subgroup contains all squares. In `Q₈` the squares are `1` and `-1`, and the subgroups consist of the powers
of `i`, of `j` and of `k`. In `C₂ × C₂ × C₂` they are the sets on which one of the seven sums of some of the
coordinates is `0`. In the symmetries of a pentagon every turn is the square of a turn, and the subgroup
consists of the turns. In `Dic₃` the squares are `e`, `a²`, `a⁴` and `a³ = b²`, they generate `⟨a⟩`, and
this is the only such subgroup. -/
theorem how_many_of_index_two :
    (halves (QuaternionGroup 2) = 3 ∧ halves Triples = 7 ∧ halves (DihedralGroup 5) = 1 ∧
      ∀ (G : Type*) [Group G] (a b : G), orderOf a = 6 → b ^ 2 = a ^ 3 → b * a * b⁻¹ = a⁻¹ →
        closure {a, b} = ⊤ → halves G = 1 ∧
        (∀ H : Subgroup G, 2 * Nat.card H = Nat.card G ↔ H = zpowers a) ∧
        (∀ g : G, (∃ x, x ^ 2 = g) ↔ g = 1 ∨ g = a ^ 2 ∨ g = a ^ 4 ∨ g = a ^ 3) ∧
        closure {1, a ^ 2, a ^ 4, a ^ 3} = zpowers a) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), 2 * Nat.card H = Nat.card G →
      ∀ x : G, x ^ 2 ∈ H) ∧
    ((∀ g : QuaternionGroup 2, (∃ x, x ^ 2 = g) ↔ g = 1 ∨ g = .a 2) ∧
      ∀ H : Subgroup (QuaternionGroup 2), 2 * Nat.card H = Nat.card (QuaternionGroup 2) ↔
        H = zpowers (.a 1) ∨ H = zpowers (.xa 0) ∨ H = zpowers (.a 1 * .xa 0)) ∧
    (Nat.card {c : Triples // c ≠ 1} = 7 ∧
      ∀ H : Subgroup Triples, 2 * Nat.card H = Nat.card Triples ↔
        ∃ c : Triples, c ≠ 1 ∧ ∀ x, x ∈ H ↔ vanish c x) ∧
    ((∀ i, ∃ j, (.r j : DihedralGroup 5) ^ 2 = .r i) ∧
      ∀ H : Subgroup (DihedralGroup 5), 2 * Nat.card H = Nat.card (DihedralGroup 5) ↔
        ∀ x, x ∈ H ↔ ∃ i, x = .r i) := by
  have cQ : Nat.card (QuaternionGroup 2) = 2 * 4 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have cT : Nat.card Triples = 2 * 4 := by simp
  have cD : Nat.card (DihedralGroup 5) = 2 * 5 := DihedralGroup.nat_card
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun G _ _ H h => squares H h, ⟨by decide, fun H => ?_⟩, ⟨?_, fun H => ?_⟩,
    ⟨by decide, fun H => ?_⟩⟩
  · rw [halves_eq cQ, count_sets]; decide +kernel
  · rw [halves_eq cT, count_sets]; decide +kernel
  · rw [halves_eq cD, count_sets]; decide +kernel
  · intro G _ a b ha h2 h hg
    obtain ⟨e⟩ := dicyclic_of_rules (n := 3) (by norm_num) ha h2 h hg
    have cG : Nat.card G = 2 * 6 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have a6 : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
    have hi := index_half (n := 6) (by norm_num) cG ha
    have gen : closure {1, a ^ 2, a ^ 4, a ^ 3} = zpowers a := by
      refine le_antisymm ((closure_le _).2 ?_) (zpowers_le.2 ?_)
      · rintro x (rfl | rfl | rfl | rfl)
        · exact one_mem _
        all_goals exact npow_mem_zpowers a _
      · have m2 : a ^ 2 ∈ closure {1, a ^ 2, a ^ 4, a ^ 3} := subset_closure (by simp)
        have m3 : a ^ 3 ∈ closure {1, a ^ 2, a ^ 4, a ^ 3} := subset_closure (by simp)
        have := mul_mem m3 (inv_mem m2)
        rwa [show a ^ 3 * (a ^ 2)⁻¹ = a by group] at this
    have only : ∀ H : Subgroup G, 2 * Nat.card H = Nat.card G ↔ H = zpowers a := by
      intro H
      constructor
      · intro hH
        have sq := squares H hH
        refine eq_powers (m := 6) (by norm_num) (by omega) ?_ ha
        have m2 := sq a
        have m3 := sq b
        rw [h2] at m3
        have := mul_mem m3 (inv_mem m2)
        rwa [show a ^ 3 * (a ^ 2)⁻¹ = a by group] at this
      · rintro rfl
        rw [Nat.card_zpowers, ha, cG]
    refine ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun H K => Subtype.ext (((only _).1 H.2).trans
      ((only _).1 K.2).symm)⟩, ⟨⟨_, (only _).2 rfl⟩⟩⟩, only, fun g => ⟨?_, ?_⟩, gen⟩
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ zpowers a
      · obtain ⟨t, ht, rfl⟩ := as_power hx
        rw [ha] at ht
        rw [← pow_mul]
        have : ∀ k, a ^ (6 + k) = a ^ k := fun k => by rw [pow_add, a6, one_mul]
        interval_cases t
        · simp
        · simp
        · simp
        · exact .inl a6
        · exact .inr (.inl (this 2))
        · exact .inr (.inr (.inl (this 4)))
      · -- `x = aⁱb`, and `(aⁱb)² = b²`
        have hb : b ∉ zpowers a := fun hb => by
          have : closure {a, b} ≤ zpowers a := (closure_le _).2 (by
            rintro x (rfl | rfl)
            · exact mem_zpowers _
            · exact hb)
          rw [hg, top_le_iff] at this
          rw [this, index_top] at hi
          omega
        obtain ⟨t, -, ht⟩ := as_power ((mul_mem_iff_of_index_two hi (a := x) (b := b⁻¹)).2
          (by simp [hx, hb]))
        have ex : x = a ^ t * b := by rw [ht]; simp
        refine .inr (.inr (.inr ?_))
        have : b * a ^ t * b⁻¹ = (a ^ t)⁻¹ := by rw [← conj_pow, h, inv_pow]
        rw [ex, show (a ^ t * b) ^ 2 = a ^ t * (b * a ^ t * b⁻¹) * b ^ 2 by
          simp [pow_two, mul_assoc], this, mul_inv_cancel, one_mul, h2]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, one_pow 2⟩
      · exact ⟨a, rfl⟩
      · exact ⟨a ^ 2, by rw [← pow_mul]⟩
      · exact ⟨b, h2⟩
  · have o1 : orderOf (.a 1 : QuaternionGroup 2) = 4 := QuaternionGroup.orderOf_a_one
    have o2 : orderOf (.xa 0 : QuaternionGroup 2) = 4 := QuaternionGroup.orderOf_xa 0
    have o3 : orderOf (.a 1 * .xa 0 : QuaternionGroup 2) = 4 := QuaternionGroup.orderOf_xa _
    constructor
    · intro hH
      have hH : Nat.card H = 4 := by omega
      obtain ⟨S, rfl⟩ := exists_set H hH
      have : ∀ S ∈ closedSets (QuaternionGroup 2) 4, .a 1 ∈ S ∨ .xa 0 ∈ S ∨ .a 1 * .xa 0 ∈ S := by
        decide +kernel
      rcases this S.1 S.2 with h | h | h
      · exact .inl (eq_powers (by norm_num) hH h o1)
      · exact .inr (.inl (eq_powers (by norm_num) hH h o2))
      · exact .inr (.inr (eq_powers (by norm_num) hH h o3))
    · rintro (rfl | rfl | rfl) <;> rw [Nat.card_zpowers, cQ]
      · rw [o1]
      · rw [o2]
      · rw [o3]
  · rw [Nat.card_eq_fintype_card]; decide
  · constructor
    · intro hH
      obtain ⟨S, rfl⟩ := exists_set (m := 4) H (by omega)
      have : ∀ S ∈ closedSets Triples 4, ∃ c : Triples, c ≠ 1 ∧ ∀ x, x ∈ S ↔ vanish c x := by
        decide +kernel
      exact this S.1 S.2
    · rintro ⟨c, hc, h⟩
      rw [cT, Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      clear h
      revert c
      decide +kernel
  · constructor
    · intro hH
      obtain ⟨S, rfl⟩ := exists_set (m := 5) H (by omega)
      have : ∀ S ∈ closedSets (DihedralGroup 5) 5, ∀ x, x ∈ S ↔ ∃ i, x = .r i := by
        decide +kernel
      exact this S.1 S.2
    · intro h
      rw [cD, Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      decide +kernel

theorem cyclic_comm {G : Type*} [Group G] (h : IsCyclic G) (x y : G) : x * y = y * x := by
  let _ := h.commGroup
  exact mul_comm x y

theorem prime_cyclic {G : Type*} [Group G] (h : (Nat.card G).Prime) : IsCyclic G := by
  have := Fact.mk h
  exact isCyclic_of_prime_card rfl

theorem square_comm {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (h : Nat.card G = p ^ 2) :
    ∀ x y : G, x * y = y * x := by
  have := Fact.mk hp
  exact (IsPGroup.commGroupOfCardEqPrimeSq h).mul_comm

/-- A group with `15` elements is cyclic. -/
theorem fifteen_cyclic {G : Type*} [Group G] (hG : Nat.card G = 15) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨d3, m3⟩ := TwoRunsPSquaredQ.sylow_conditions (G := G) (p := 3) (k := 1) (m := 5)
    (by norm_num) (by rw [hG]; norm_num) (by norm_num)
  obtain ⟨d5, m5⟩ := TwoRunsPSquaredQ.sylow_conditions (G := G) (p := 5) (k := 1) (m := 3)
    (by norm_num) (by rw [hG]; norm_num) (by norm_num)
  rw [pow_one] at d3 m3 d5 m5
  have u3 : subgroupsOfOrder G 3 = 1 := by
    rcases (Nat.dvd_prime Nat.prime_five).1 d3 with h | h
    · exact h
    · rw [h] at m3; omega
  have u5 : subgroupsOfOrder G 5 = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 d5 with h | h
    · exact h
    · rw [h] at m5; omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; norm_num)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; norm_num)
  have c3 : Nat.card (zpowers x) = 3 := by rw [Nat.card_zpowers, hx]
  have c5 : Nat.card (zpowers y) = 5 := by rw [Nat.card_zpowers, hy]
  have com := TwoRunsPSquaredQ.comm_of_two (TwoRunsPSquaredQ.normal_of_one u3 c3)
    (TwoRunsPSquaredQ.normal_of_one u5 c5) c3 c5 (by norm_num) (by norm_num) (by rw [hG])
    (TwoRunsPSquaredQ.comm_of_prime (by norm_num) c3)
    (TwoRunsPSquaredQ.comm_of_prime (by norm_num) c5)
  refine isCyclic_of_orderOf_eq_card (x * y) ?_
  rw [(show Commute x y from com x y).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [hx, hy]; norm_num), hx, hy, hG]

/-- Drill `…/odd-and-small`. Every group with an odd number of elements, at most `15`, is commutative.
The reasons: a group whose order is a prime is cyclic, a group whose order is the square of a prime is
commutative, and a group with `15` elements is cyclic. Groups with `17` and `19` elements are commutative
too, and there is a group with `21` elements that is not. -/
theorem odd_and_small :
    (∀ (G : Type*) [Group G], Nat.card G ≤ 15 → Odd (Nat.card G) → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G], (Nat.card G).Prime → IsCyclic G) ∧
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → Nat.card G = p ^ 2 → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 15 → IsCyclic G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 17 ∨ Nat.card G = 19 → ∀ x y : G, x * y = y * x) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ x y : G, x * y = y * x) := by
  refine ⟨fun G _ h odd => ?_, fun G _ => prime_cyclic, fun G _ p hp h => square_comm hp h,
    fun G _ => fifteen_cyclic, fun G _ h => cyclic_comm (prime_cyclic ?_),
    ⟨TwoRunsPSquaredQ.affineSeven, inferInstance, TwoRunsPSquaredQ.card_affineSeven, fun h => ?_⟩⟩
  · by_cases h1 : Nat.card G = 1
    · have := (Nat.card_eq_one_iff_unique.1 h1).1
      exact fun x y => Subsingleton.elim _ _
    by_cases h9 : Nat.card G = 9
    · exact square_comm (p := 3) (by norm_num) h9
    by_cases h15 : Nat.card G = 15
    · exact cyclic_comm (fifteen_cyclic h15)
    refine cyclic_comm (prime_cyclic ?_)
    generalize Nat.card G = n at *
    obtain ⟨k, rfl⟩ := odd
    have : k ≤ 7 := by omega
    interval_cases k <;> first | omega | norm_num
  · rcases h with h | h <;> rw [h] <;> norm_num
  · let a : TwoRunsPSquaredQ.affineSeven := ⟨Equiv.addRight 1, 1, 1, by decide, fun x => by simp⟩
    let b : TwoRunsPSquaredQ.affineSeven := ⟨⟨fun x => 2 * x, fun x => 4 * x,
      by unfold Function.LeftInverse; decide,
      by unfold Function.RightInverse Function.LeftInverse; decide⟩, 2, 0, by decide,
      fun x => by simp⟩
    have := congrArg (fun s : TwoRunsPSquaredQ.affineSeven => s.1 0) (h a b)
    revert this
    change ¬ ((2 : ZMod 7) * 0 + 1 = 2 * (0 + 1))
    decide

end Arche.Drills.Items.TwentyEightGroups
