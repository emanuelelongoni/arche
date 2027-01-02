import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # Groups of order `2 q`, `q` an odd prime: an involution can only invert -/

namespace Arche.Lessons.Catalogue.Sylow.OrderTwicePrime

open Subgroup

variable {G : Type*} [Group G] {q : ℕ}

/-- The only residues with `t ^ 2 = 1` modulo a prime are `1` and `-1`. If `b` of order `2`
normalises `⟨a⟩`, with `a` of order `q`, then `b` commutes with `a` or inverts it. -/
lemma commutes_or_inverts (hq : q.Prime) {a b : G} (ha : orderOf a = q) (hb : orderOf b = 2)
    (hn : (zpowers a).Normal) : b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a⁻¹ := by
  have := Fact.mk hq
  obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (hn.conj_mem a (mem_zpowers a) b)
  have b2 : b * b = 1 := by rw [← pow_two, ← hb, pow_orderOf_eq_one]
  -- conjugating twice gives `a ^ (t ^ 2) = a`
  have twice : a ^ (t * t) = a ^ (1 : ℤ) := by
    rw [zpow_mul, ht, conj_zpow, ht, zpow_one]
    calc b * (b * a * b⁻¹) * b⁻¹ = (b * b) * a * (b * b)⁻¹ := by group
      _ = a := by rw [b2]; group
  rw [zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff] at twice
  push_cast at twice
  rcases mul_self_eq_one_iff.mp twice with h | h
  · left
    rw [← ht]
    conv_rhs => rw [← zpow_one a]
    rw [zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff]
    push_cast; exact h
  · right
    rw [← ht, ← zpow_neg_one, zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff]
    push_cast; exact h

/-- Von Dyck's theorem for the relations `a ^ q = b ^ 2 = 1`, `b a b⁻¹ = a⁻¹`: the map with
`r ↦ a` and `s ↦ b` from the dihedral group. -/
lemma dihedralMap [NeZero q] {a b : G} (ha : a ^ q = 1) (hb : b * b = 1)
    (hab : b * a * b⁻¹ = a⁻¹) :
    ∃ φ : DihedralGroup q →* G, φ (.r 1) = a ∧ φ (.sr 0) = b := by
  let A : ZMod q → G := fun i => a ^ i.val
  have cast (n : ℤ) : A n = a ^ n := by
    change a ^ ((n : ZMod q)).val = a ^ n
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq]
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one ha)) ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have add (i j : ZMod q) : A (i + j) = A i * A j := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective j
    rw [← Int.cast_add, cast, cast, cast, zpow_add]
  have sub (i j : ZMod q) : A (j - i) = (A i)⁻¹ * A j := by
    rw [eq_inv_mul_iff_mul_eq, ← add, add_sub_cancel]
  have turn (i : ZMod q) : A i * b = b * (A i)⁻¹ := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
    have c : b * a ^ n * b⁻¹ = (a ^ n)⁻¹ := by rw [← conj_zpow, hab, inv_zpow]
    rw [cast, ← c, eq_comm]
    have binv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
    calc b * (b * a ^ n * b⁻¹) = (b * b) * a ^ n * b⁻¹ := by group
      _ = a ^ n * b := by rw [hb, one_mul, binv]
  let φ : DihedralGroup q → G := fun
    | .r i => A i
    | .sr i => b * A i
  refine ⟨MonoidHom.mk' φ ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact add i j
    · change b * A (j - i) = A i * (b * A j)
      rw [sub, ← mul_assoc, ← mul_assoc, turn]
    · change b * A (i + j) = b * A i * A j
      rw [add, mul_assoc]
    · change A (j - i) = b * A i * (b * A j)
      rw [sub, mul_assoc, ← mul_assoc (A i), turn, ← mul_assoc, ← mul_assoc, hb, one_mul]
  · change A 1 = a
    have := cast 1
    rwa [Int.cast_one, zpow_one] at this
  · change b * A 0 = b
    have := cast 0
    rw [Int.cast_zero, zpow_zero] at this
    rw [this, mul_one]

/-- A group of order `2 q` has an element `a` of order `q`, whose powers form a normal subgroup, and
an element `b` of order `2`; any such pair generates. -/
lemma generated [Finite G] (hq : q.Prime) (odd : q ≠ 2) (hG : Nat.card G = 2 * q) {a b : G}
    (ha : orderOf a = q) (hb : orderOf b = 2) {H : Subgroup G} (h1 : a ∈ H) (h2 : b ∈ H) :
    H = ⊤ := by
  have d1 : q ∣ Nat.card H := ha ▸ orderOf_dvd_natCard H h1
  have d2 : 2 ∣ Nat.card H := hb ▸ orderOf_dvd_natCard H h2
  have co : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr odd.symm
  refine H.eq_top_of_card_eq (Nat.dvd_antisymm H.card_subgroup_dvd_card ?_)
  rw [hG]
  exact co.mul_dvd_of_dvd_of_dvd d2 d1

/-- **Groups of order `2 q`.** For an odd prime `q`, every group of order `2 q` is isomorphic to the
cyclic group of order `2 q` or to the dihedral group of order `2 q`, and these two are not
isomorphic. Moreover, if the group is not abelian, each element `b` of order `2` inverts each
element of each subgroup of order `q`.
Atom: `grp.classification.order-2p.proof-only-inversion-has-order-two`. -/
theorem certificate (hq : q.Prime) (odd : q ≠ 2) :
    (∀ (G : Type*) [Group G], Nat.card G = 2 * q →
      (Nonempty (G ≃* Multiplicative (ZMod (2 * q))) ∨ Nonempty (G ≃* DihedralGroup q)) ∧
      ((¬ ∀ x y : G, x * y = y * x) → ∀ b : G, orderOf b = 2 → ∀ Q : Subgroup G,
        Nat.card Q = q → ∀ a ∈ Q, b * a * b⁻¹ = a⁻¹)) ∧
    IsEmpty (Multiplicative (ZMod (2 * q)) ≃* DihedralGroup q) ∧
    Nat.card (Multiplicative (ZMod (2 * q))) = 2 * q ∧ Nat.card (DihedralGroup q) = 2 * q := by
  have := Fact.mk hq
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (2 * q) := ⟨mul_ne_zero two_ne_zero hq.ne_zero⟩
  have cC : Nat.card (Multiplicative (ZMod (2 * q))) = 2 * q := Nat.card_zmod _
  refine ⟨fun G _ hG => ?_, ⟨fun e => ?_⟩, cC, DihedralGroup.nat_card⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ mul_ne_zero two_ne_zero hq.ne_zero)
    have normal (Q : Subgroup G) (hQ : Nat.card Q = q) : Q.Normal := by
      apply normal_of_index_eq_two
      have := Q.card_mul_index
      rw [hQ, hG, mul_comm] at this
      exact Nat.eq_of_mul_eq_mul_right hq.pos this
    -- if `a` and `b` commute, `a b` generates the group
    have cyclic (a b : G) (ha : orderOf a = q) (hb : orderOf b = 2) (h : b * a * b⁻¹ = a) :
        IsCyclic G := by
      have c : Commute a b := (mul_inv_eq_iff_eq_mul.mp h).symm
      refine isCyclic_of_orderOf_eq_card (a * b) ?_
      rw [c.orderOf_mul_eq_mul_orderOf_of_coprime, ha, hb, hG, mul_comm]
      rw [ha, hb]
      exact (Nat.coprime_primes hq Nat.prime_two).mpr odd
    constructor
    · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ dvd_mul_left _ _)
      obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right _ _)
      rcases commutes_or_inverts hq ha hb (normal _ ((Nat.card_zpowers a).trans ha)) with h | h
      · have := cyclic a b ha hb h
        exact Or.inl ⟨mulEquivOfCyclicCardEq (hG.trans cC.symm)⟩
      · obtain ⟨φ, h1, h2⟩ := dihedralMap (ha ▸ pow_orderOf_eq_one a)
          (by rw [← pow_two, ← hb, pow_orderOf_eq_one]) h
        have onto : Function.Surjective φ := MonoidHom.range_eq_top.mp
          (generated hq odd hG ha hb ⟨_, h1⟩ ⟨_, h2⟩)
        have bij : Function.Bijective φ := onto.bijective_of_nat_card_le (by
          rw [DihedralGroup.nat_card, hG])
        exact Or.inr ⟨(MulEquiv.ofBijective φ bij).symm⟩
    · intro nonabelian b hb Q hQ a haQ
      by_cases h1 : a = 1
      · subst h1; group
      have ha : orderOf a = q := ((Nat.dvd_prime hq).mp
        (hQ ▸ orderOf_dvd_natCard Q haQ)).resolve_left (by rwa [orderOf_eq_one_iff])
      refine (commutes_or_inverts hq ha hb
        (normal _ ((Nat.card_zpowers a).trans ha))).resolve_left fun h => nonabelian ?_
      have := cyclic a b ha hb h
      exact fun x y => (IsCyclic.commGroup (α := G)).mul_comm x y
  · -- the cyclic group is abelian and the dihedral group is not
    have h1 : e.symm (.r 1) * e.symm (.sr 0) = e.symm (.sr 0) * e.symm (.r 1) := mul_comm _ _
    rw [← map_mul, ← map_mul] at h1
    have h2 := e.symm.injective h1
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h2
    have h3 : (2 : ZMod q) = 0 := by linear_combination -h2
    have h4 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h3)
    exact odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h4)

end Arche.Lessons.Catalogue.Sylow.OrderTwicePrime
