import Mathlib
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Orders
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Normal

/-!
Certificates for worked solutions on dihedral groups (zoo cluster).
-/

namespace Arche.Lessons.Sol.L8.B19

open DihedralGroup
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2

/-! ### Maps out of a dihedral group -/

lemma dihedral_hom {G : Type*} [Group G] (n : ℕ) [NeZero n] (a s : G) (ha : a ^ n = 1)
    (hs : s * s = 1) (h : s * a * s = a⁻¹) :
    ∃ f : DihedralGroup n →* G, f (r 1) = a ∧ f (sr 0) = s ∧
      (orderOf a = n → s ∉ Subgroup.zpowers a → Function.Injective f) := by
  let A : ZMod n → G := fun i => a ^ i.val
  have Aadd (i j : ZMod n) : A (i + j) = A i * A j := by
    simp only [A, ZMod.val_add]
    rw [← pow_eq_pow_mod _ ha, pow_add]
  have A0 : A 0 = 1 := by simp [A]
  have Aneg (i : ZMod n) : A (-i) = (A i)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Aadd, neg_add_cancel, A0]
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  have key (i : ZMod n) : s * A i * s = (A i)⁻¹ := by
    have c : s * a * s⁻¹ = a⁻¹ := by rw [si]; exact h
    have := conj_pow (i := i.val) (a := s) (b := a)
    rw [c, si, inv_pow] at this
    exact this.symm
  have swap (i : ZMod n) : s * A i = (A i)⁻¹ * s := by
    rw [← key i, mul_assoc (s * A i), hs, mul_one]
  let F : DihedralGroup n → G
    | r i => A i
    | sr i => s * A i
  have Fm : ∀ x y, F (x * y) = F x * F y := by
    rintro (i | i) (j | j)
    · exact Aadd i j
    · change s * A (j - i) = A i * (s * A j)
      rw [sub_eq_neg_add, Aadd, ← mul_assoc, swap (-i), Aneg, inv_inv, mul_assoc]
    · change s * A (i + j) = s * A i * A j
      rw [Aadd, mul_assoc]
    · change A (j - i) = s * A i * (s * A j)
      rw [← mul_assoc, key, sub_eq_neg_add, Aadd, Aneg]
  let f : DihedralGroup n →* G := MonoidHom.mk' F Fm
  have A1 : A 1 = a := by
    change a ^ (1 : ZMod n).val = a
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ha, pow_one]
  refine ⟨f, A1, ?_, ?_⟩
  · change s * A 0 = s
    rw [A0, mul_one]
  · intro ho hn
    rw [injective_iff_map_eq_one]
    rintro (i | i) hx
    · change a ^ i.val = 1 at hx
      have d := orderOf_dvd_of_pow_eq_one hx
      rw [ho] at d
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt i)
      rw [(ZMod.val_eq_zero i).mp this, r_zero]
    · change s * a ^ i.val = 1 at hx
      refine absurd ?_ hn
      rw [eq_inv_of_mul_eq_one_left hx]
      exact inv_mem (Subgroup.npow_mem_zpowers _ _)

/-! ### `D_15` in `S_8` but not in `S_7` -/

set_option maxRecDepth 10000 in
/-- `x.grp.zoo.dihedral-groups.14.solution` -/
theorem d15_in_s8_not_s7 :
    (∃ a s : Equiv.Perm (Fin 8),
      a = c[0, 1, 2] * c[3, 4, 5, 6, 7] ∧ s = c[1, 2] * c[4, 7] * c[5, 6] ∧
      orderOf a = 15 ∧ orderOf s = 2 ∧ s * a * s = a⁻¹ ∧
      Nat.card (Subgroup.closure {a, s}) = 30 ∧
      Nonempty (DihedralGroup 15 ≃* Subgroup.closure {a, s})) ∧
    (∀ g : Equiv.Perm (Fin 7), orderOf g ≠ 15) ∧
    (¬ ∃ H : Subgroup (Equiv.Perm (Fin 7)), Nonempty (DihedralGroup 15 ≃* H)) := by
  have no : ∀ g : Equiv.Perm (Fin 7), orderOf g ≠ 15 := by
    intro g hg
    have hl : g.cycleType.lcm = 15 := by rw [Equiv.Perm.lcm_cycleType, hg]
    have hs : g.cycleType.sum ≤ 7 := by
      rw [Equiv.Perm.sum_cycleType]
      exact (Finset.card_le_univ _).trans (by simp)
    have pick : ∀ p : ℕ, p.Prime → ∀ m : Multiset ℕ, p ∣ m.lcm → ∃ a ∈ m, p ∣ a := by
      intro p hp m
      induction m using Multiset.induction with
      | empty =>
        intro h
        rw [Multiset.lcm_zero] at h
        exact absurd (Nat.dvd_one.mp h) hp.ne_one
      | cons b m ih =>
        intro h
        rw [Multiset.lcm_cons] at h
        have h' : p ∣ b * m.lcm := h.trans (Nat.lcm_dvd_mul _ _)
        rcases hp.dvd_mul.mp h' with h1 | h1
        · exact ⟨b, Multiset.mem_cons_self _ _, h1⟩
        · obtain ⟨a, ha, d⟩ := ih h1
          exact ⟨a, Multiset.mem_cons_of_mem ha, d⟩
    obtain ⟨a, ha, da⟩ := pick 3 Nat.prime_three g.cycleType (by rw [hl]; decide)
    obtain ⟨b, hb, db⟩ := pick 5 Nat.prime_five g.cycleType (by rw [hl]; decide)
    have a15 : a ∣ 15 := by rw [← hl]; exact Multiset.dvd_lcm ha
    have b15 : b ∣ 15 := by rw [← hl]; exact Multiset.dvd_lcm hb
    have a7 : a ≤ 7 := (Multiset.le_sum_of_mem ha).trans hs
    have b7 : b ≤ 7 := (Multiset.le_sum_of_mem hb).trans hs
    have a3 : a = 3 := by
      interval_cases a <;> omega
    have b5 : b = 5 := by
      interval_cases b <;> omega
    subst a3 b5
    obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem ha
    rw [hm] at hb hs
    have : 5 ∈ m := by simpa using hb
    have := Multiset.le_sum_of_mem this
    rw [Multiset.sum_cons] at hs
    omega
  refine ⟨?_, no, ?_⟩
  · refine ⟨c[0, 1, 2] * c[3, 4, 5, 6, 7], c[1, 2] * c[4, 7] * c[5, 6], rfl, rfl, ?_⟩
    set a : Equiv.Perm (Fin 8) := c[0, 1, 2] * c[3, 4, 5, 6, 7] with ea
    set s : Equiv.Perm (Fin 8) := c[1, 2] * c[4, 7] * c[5, 6] with es
    clear_value a s
    have a15 : a ^ 15 = 1 := by rw [ea]; decide
    have a5 : a ^ 5 ≠ 1 := by rw [ea]; decide
    have a3 : a ^ 3 ≠ 1 := by rw [ea]; decide
    have oa : orderOf a = 15 := by
      refine orderOf_eq_of_pow_and_pow_div_prime a15 (fun p hp d => ?_)
      have h35 : p ∣ 3 * 5 := by norm_num; exact d
      rcases hp.dvd_mul.mp h35 with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h,
          show 15 / 3 = 5 by norm_num]
        exact a5
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h,
          show 15 / 5 = 3 by norm_num]
        exact a3
    have ss : s * s = 1 := by rw [es]; decide
    have os : orderOf s = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by rw [sq, ss]) (by rw [es]; decide)
    have rel : s * a * s = a⁻¹ := by rw [ea, es]; decide
    have nc : ¬ s * a = a * s := by rw [ea, es]; decide
    have out : s ∉ Subgroup.zpowers a := by
      rintro ⟨k, hk⟩
      exact nc (by rw [← hk]; exact ((Commute.refl a).zpow_left k).eq)
    obtain ⟨f, fr, fs, inj⟩ := dihedral_hom 15 a s a15 ss rel
    have fi := inj oa out
    have top : Subgroup.closure {r (1 : ZMod 15), sr 0} = ⊤ := by
      have := Subgroups.H_top (n := 15)
      simpa [Subgroups.H] using this
    have rg : f.range = Subgroup.closure {a, s} := by
      rw [MonoidHom.range_eq_map, ← top, MonoidHom.map_closure, Set.image_pair, fr, fs]
    have e : DihedralGroup 15 ≃* Subgroup.closure {a, s} :=
      (MonoidHom.ofInjective fi).trans (MulEquiv.subgroupCongr rg)
    refine ⟨oa, os, rel, ?_, ⟨e⟩⟩
    rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  · rintro ⟨H, ⟨e⟩⟩
    apply no (e (r 1))
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, orderOf_r_one]

/-! ### Groups of order `2p` -/

/-- `x.grp.zoo.dihedral-groups.15.solution` -/
theorem order_two_p_dihedral :
    (∀ (p : ℕ), p.Prime → Odd p → ∀ (G : Type*) [Group G], Nat.card G = 2 * p →
      ¬ IsCyclic G → Nonempty (G ≃* DihedralGroup p)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → ¬ IsCyclic G →
      Nonempty (G ≃* DihedralGroup 2)) := by
  constructor
  · intro p hp odd G _ hG nc
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; have := hp.pos; omega)
    obtain ⟨a, oa⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_left _ _)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨s, os⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right _ _)
    have ix : (Subgroup.zpowers a).index = 2 := by
      have e := (Subgroup.zpowers a).index_mul_card
      rw [Nat.card_zpowers, oa, hG] at e
      exact Nat.eq_of_mul_eq_mul_right hp.pos e
    have nrm := Subgroup.normal_of_index_eq_two ix
    have ss : s * s = 1 := by rw [← sq, ← os, pow_orderOf_eq_one]
    have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
    have p2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr odd
    have out : s ∉ Subgroup.zpowers a := by
      intro h
      have d := Subgroup.orderOf_dvd_natCard _ h
      rw [Nat.card_zpowers, oa, os] at d
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)
    have mem : s * a * s⁻¹ ∈ Subgroup.zpowers a :=
      nrm.conj_mem _ (Subgroup.mem_zpowers a) s
    obtain ⟨j, hj⟩ := mem
    simp only at hj
    rw [si] at hj
    have aj : a = a ^ (j * j) := by
      have c : (s * a * s⁻¹) ^ j = s * a ^ j * s⁻¹ := conj_zpow
      rw [si, ← hj] at c
      rw [zpow_mul, c, hj]
      simp only [mul_assoc, ss, mul_one]
      rw [← mul_assoc, ss, one_mul]
    have dv : (p : ℤ) ∣ (j - 1) * (j + 1) := by
      rw [← oa, orderOf_dvd_iff_zpow_eq_one, show (j - 1) * (j + 1) = j * j - 1 by ring,
        zpow_sub, zpow_one, ← aj, mul_inv_cancel]
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv with h | h
    · rw [← oa, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_one, mul_inv_eq_one] at h
      rw [h] at hj
      have com : Commute a s := by
        have : s * a = a * s⁻¹ := by
          calc s * a = (s * a * s) * s⁻¹ := by group
            _ = a * s⁻¹ := by rw [← hj]
        rw [si] at this
        exact this.symm
      have o := com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, os]; exact p2)
      rw [oa, os] at o
      exact absurd (isCyclic_of_orderOf_eq_card (a * s) (by rw [o, hG, mul_comm])) nc
    · rw [← oa, orderOf_dvd_iff_zpow_eq_one, zpow_add, zpow_one] at h
      rw [eq_inv_of_mul_eq_one_left h] at hj
      obtain ⟨f, -, -, inj⟩ := dihedral_hom p a s (oa ▸ pow_orderOf_eq_one a) ss hj.symm
      have fi := inj oa out
      have bij := (Nat.bijective_iff_injective_and_card f).mpr
        ⟨fi, by rw [DihedralGroup.nat_card, hG]⟩
      exact ⟨(MulEquiv.ofBijective f bij).symm⟩
  · intro G _ hG nc
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; omega)
    have sq1 : ∀ x : G, x * x = 1 := by
      intro x
      have d : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x
        rwa [hG] at this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      have : orderOf x ∣ 2 := by
        interval_cases k
        · rw [e]; norm_num
        · rw [e]; norm_num
        · exact absurd (isCyclic_of_orderOf_eq_card x (by rw [e, hG]; norm_num)) nc
      rw [← sq]
      exact orderOf_dvd_iff_pow_eq_one.mp this
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    have : ∃ s : G, s ∉ Subgroup.zpowers a := by
      by_contra h
      push Not at h
      exact nc ⟨a, h⟩
    obtain ⟨s, hs⟩ := this
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have oa : orderOf a = 2 := orderOf_eq_prime (by rw [sq, sq1]) ha
    have inv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (sq1 x)
    have rel : s * a * s = a⁻¹ := by
      have c : s * a = a * s := by
        have := inv (s * a)
        rw [mul_inv_rev, inv, inv] at this
        exact this.symm
      rw [c, mul_assoc, sq1, mul_one, inv]
    obtain ⟨f, -, -, inj⟩ := dihedral_hom 2 a s (by rw [sq, sq1]) (sq1 s) rel
    have bij := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj oa hs, by rw [DihedralGroup.nat_card, hG]⟩
    exact ⟨(MulEquiv.ofBijective f bij).symm⟩

/-! ### Two involutions -/

lemma two_inv_aux (G : Type*) [Group G] (x y : G) (hx : orderOf x = 2) (hy : orderOf y = 2) :
      (∀ m, orderOf (x * y) = m → Odd m →
        (x * y) ^ ((m - 1) / 2) * x * ((x * y) ^ ((m - 1) / 2))⁻¹ = y ∧ IsConj x y) ∧
      (∀ m, orderOf (x * y) = m → 0 < m → Even m →
        ∃ z : G, z = (x * y) ^ (m / 2) ∧ orderOf z = 2 ∧ z ≠ x ∧ z ≠ y ∧
          Commute x z ∧ Commute y z) := by
  have xx : x * x = 1 := by rw [← sq, ← hx, pow_orderOf_eq_one]
  have yy : y * y = 1 := by rw [← sq, ← hy, pow_orderOf_eq_one]
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_left yy
  have cx : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
    rw [mul_inv_rev, xi, yi, ← mul_assoc x x y, xx, one_mul]
  have cy : y * (x * y) * y⁻¹ = (x * y)⁻¹ := by
    rw [mul_inv_rev, xi, yi, mul_assoc, mul_assoc x y y, yy, mul_one]
  have px (k : ℕ) : x * (x * y) ^ k * x⁻¹ = ((x * y) ^ k)⁻¹ := by
    rw [← conj_pow, cx, inv_pow]
  have py (k : ℕ) : y * (x * y) ^ k * y⁻¹ = ((x * y) ^ k)⁻¹ := by
    rw [← conj_pow, cy, inv_pow]
  constructor
  · rintro m hm ⟨k, hk⟩
    have hk2 : (m - 1) / 2 = k := by omega
    rw [hk2]
    have one : (x * y) ^ (2 * k + 1) = 1 := by rw [← hk, ← hm, pow_orderOf_eq_one]
    have ginv : ((x * y) ^ k)⁻¹ = x * (x * y) ^ k * x⁻¹ := (px k).symm
    have e : (x * y) ^ k * x * ((x * y) ^ k)⁻¹ = y := by
      have swap : (x * y) ^ k * x = x * ((x * y) ^ k)⁻¹ := by
        rw [ginv, xi]
        simp only [← mul_assoc]
        rw [xx, one_mul]
      have inv2 : ((x * y) ^ k)⁻¹ * ((x * y) ^ k)⁻¹ = x * y := by
        rw [← mul_inv_rev, ← pow_add]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ, ← two_mul]
        exact one
      rw [swap, mul_assoc, inv2, ← mul_assoc, xx, one_mul]
    exact ⟨e, isConj_iff.mpr ⟨_, e⟩⟩
  · rintro m hm m0 ⟨k, hk⟩
    have hk2 : m / 2 = k := by omega
    have k0 : 0 < k := by omega
    refine ⟨(x * y) ^ (m / 2), rfl, ?_⟩
    rw [hk2]
    set z := (x * y) ^ k with hz
    have zz : z * z = 1 := by rw [hz, ← pow_add, ← hk, ← hm, pow_orderOf_eq_one]
    have z1 : z ≠ 1 := by
      intro h
      have := orderOf_le_of_pow_eq_one k0 (hz ▸ h)
      omega
    have zi : z⁻¹ = z := inv_eq_of_mul_eq_one_left zz
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have oz : orderOf z = 2 := orderOf_eq_prime (by rw [sq, zz]) z1
    have comx : Commute x z := by
      have := px k
      rw [← hz, zi] at this
      exact mul_inv_eq_iff_eq_mul.mp this
    have comy : Commute y z := by
      have := py k
      rw [← hz, zi] at this
      exact mul_inv_eq_iff_eq_mul.mp this
    have xout : x ∉ Subgroup.zpowers (x * y) := by
      rintro ⟨j, hj⟩
      simp only at hj
      have com : Commute x (x * y) := by
        have := (Commute.refl (x * y)).zpow_left j
        rwa [hj] at this
      have ri : (x * y)⁻¹ = x * y := by
        rw [← cx, com.eq, mul_inv_cancel_right]
      have r2 : (x * y) ^ 2 = 1 := by
        rw [sq]
        nth_rewrite 1 [← ri]
        exact inv_mul_cancel _
      have le := orderOf_le_of_pow_eq_one (by norm_num : 0 < 2) r2
      have m2 : orderOf (x * y) = 2 := by omega
      have fin : x ∈ Subgroup.zpowers (x * y) := ⟨j, hj⟩
      have o2 : IsOfFinOrder (x * y) := orderOf_pos_iff.mp (by omega)
      rw [← o2.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at fin
      obtain ⟨n, hn⟩ := fin
      rw [← pow_mod_orderOf, m2] at hn
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [h, pow_zero] at hn
        rw [← hn, orderOf_one] at hx
        exact absurd hx (by decide)
      · rw [h, pow_one] at hn
        have : y = 1 := by
          have := congrArg (x⁻¹ * ·) hn
          simpa using this
        rw [this, orderOf_one] at hy
        exact absurd hy (by decide)
    have zmem : z ∈ Subgroup.zpowers (x * y) := Subgroup.npow_mem_zpowers _ _
    refine ⟨oz, ?_, ?_, comx, comy⟩
    · intro h
      exact xout (h ▸ zmem)
    · intro h
      apply xout
      have my : y ∈ Subgroup.zpowers (x * y) := by
        have e := zmem
        rw [h] at e
        exact e
      have := mul_mem (Subgroup.mem_zpowers (x * y)) (inv_mem my)
      rwa [mul_inv_cancel_right] at this

/-- `x.grp.zoo.dihedral-groups.16.solution` -/
theorem two_involutions_conjugate_or_central :
    (∀ (G : Type*) [Group G] (x y : G), orderOf x = 2 → orderOf y = 2 →
      (∀ m, orderOf (x * y) = m → Odd m →
        (x * y) ^ ((m - 1) / 2) * x * ((x * y) ^ ((m - 1) / 2))⁻¹ = y ∧ IsConj x y) ∧
      (∀ m, orderOf (x * y) = m → 0 < m → Even m →
        ∃ z : G, z = (x * y) ^ (m / 2) ∧ orderOf z = 2 ∧ z ≠ x ∧ z ≠ y ∧
          Commute x z ∧ Commute y z)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (x y : G), orderOf x = 2 → orderOf y = 2 →
      ¬ IsConj x y → ∃ z : G, orderOf z = 2 ∧ z ≠ x ∧ z ≠ y ∧ Commute x z ∧ Commute y z) := by
  refine ⟨fun G _ x y hx hy => two_inv_aux G x y hx hy, ?_⟩
  intro G _ _ x y hx hy nc
  obtain ⟨hodd, heven⟩ := two_inv_aux G x y hx hy
  have pos : 0 < orderOf (x * y) := orderOf_pos _
  rcases Nat.even_or_odd (orderOf (x * y)) with e | o
  · obtain ⟨z, -, h⟩ := heven _ rfl pos e
    exact ⟨z, h⟩
  · exact absurd (hodd _ rfl o).2 nc

/-! ### Orders in `D_12` -/

/-- `x.grp.zoo.dihedral-subgroups-and-centre.01.solution` -/
theorem orders_in_d12 :
    (∀ m : ℕ, Nat.card {g : DihedralGroup 12 // orderOf g = m} =
      if m = 1 then 1 else if m = 2 then 13 else if m = 3 then 2 else if m = 4 then 2
      else if m = 6 then 2 else if m = 12 then 4 else 0) ∧
    (∀ g : DihedralGroup 12, orderOf g = 2 ↔ (∃ k, g = sr k) ∨ g = r 6) ∧
    (∀ g : DihedralGroup 12,
      (orderOf g = 1 ↔ g = 1) ∧
      (orderOf g = 3 ↔ g = r 4 ∨ g = r 8) ∧
      (orderOf g = 4 ↔ g = r 3 ∨ g = r 9) ∧
      (orderOf g = 6 ↔ g = r 2 ∨ g = r 10) ∧
      (orderOf g = 12 ↔ g = r 1 ∨ g = r 5 ∨ g = r 7 ∨ g = r 11)) ∧
    Nat.card (DihedralGroup 12) = 24 := by
  let o : DihedralGroup 12 → ℕ
    | r i => 12 / Nat.gcd 12 i.val
    | sr _ => 2
  have ho (g : DihedralGroup 12) : orderOf g = o g := by
    cases g with
    | r i => exact ((Orders.certificate 12).2.1 i).2
    | sr i => exact orderOf_sr i
  refine ⟨fun m => ?_, fun g => ?_, fun g => ?_, DihedralGroup.nat_card⟩
  · simp only [ho]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have bound : ∀ g : DihedralGroup 12, o g ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by decide
    by_cases hm : m ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have e : Finset.univ.filter (fun g => o g = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _ h
        exact hm (h ▸ bound g)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      obtain ⟨h1, h2, h3, h4, h6, h12⟩ := hm
      rw [e]
      simp [h1, h2, h3, h4, h6, h12]
  · rw [ho]
    revert g
    decide
  · simp only [ho]
    revert g
    decide

/-! ### Central involutions in `D_6` and `D_5` -/

/-- `x.grp.zoo.dihedral-subgroups-and-centre.02.solution` -/
theorem central_involutions_d6_d5 :
    (orderOf (sr 0 : DihedralGroup 6) = 2 ∧ orderOf (r 3 : DihedralGroup 6) = 2 ∧
      (sr 0 : DihedralGroup 6) ≠ r 3 ∧ (∀ g : DihedralGroup 6, Commute (r 3) g)) ∧
    (¬ ∃ z : DihedralGroup 5, orderOf z = 2 ∧ ∀ g, Commute z g) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨orderOf_sr 0, orderOf_eq_prime (by decide) (by decide), by decide, ?_⟩, ?_⟩
  · have h : ∀ g : DihedralGroup 6, r 3 * g = g * r 3 := by decide
    exact h
  · rintro ⟨z, hz, hc⟩
    have h : ∀ z : DihedralGroup 5, z ^ 2 = 1 → z ≠ 1 → ¬ ∀ g, z * g = g * z := by decide
    exact h z (hz ▸ pow_orderOf_eq_one z) (by rintro rfl; rw [orderOf_one] at hz; omega)
      (fun g => (hc g).eq)

/-! ### Conjugacy classes of `D_8` -/

def cls8 : Fin 7 → Finset (DihedralGroup 8) :=
  ![{1}, {r 4}, {r 1, r 7}, {r 2, r 6}, {r 3, r 5},
    {sr 0, sr 2, sr 4, sr 6}, {sr 1, sr 3, sr 5, sr 7}]

def rep8 : Fin 7 → DihedralGroup 8 := ![1, r 4, r 1, r 2, r 3, sr 0, sr 1]

/-- `x.grp.zoo.dihedral-subgroups-and-centre.03.solution` -/
theorem classes_of_d8 :
    (∀ i : Fin 7, ∀ g : DihedralGroup 8, IsConj (rep8 i) g ↔ g ∈ cls8 i) ∧
    (∀ g : DihedralGroup 8, ∃! i : Fin 7, g ∈ cls8 i) ∧
    Nat.card (ConjClasses (DihedralGroup 8)) = 7 ∧
    (List.ofFn fun i => (cls8 i).card) = [1, 1, 2, 2, 2, 4, 4] ∧
    Nat.card (DihedralGroup 8) = 1 + 1 + 2 + 2 + 2 + 4 + 4 := by
  have h1 : ∀ i : Fin 7, ∀ g : DihedralGroup 8,
      (∃ c : DihedralGroup 8, c * rep8 i * c⁻¹ = g) ↔ g ∈ cls8 i := by decide
  have h1' : ∀ i : Fin 7, ∀ g : DihedralGroup 8, IsConj (rep8 i) g ↔ g ∈ cls8 i :=
    fun i g => isConj_iff.trans (h1 i g)
  have h2 : ∀ g : DihedralGroup 8, ∃! i : Fin 7, g ∈ cls8 i := by
    unfold ExistsUnique
    decide
  refine ⟨h1', h2, ?_, by decide, by rw [DihedralGroup.nat_card]⟩
  let F : Fin 7 → ConjClasses (DihedralGroup 8) := fun i => ConjClasses.mk (rep8 i)
  have self : ∀ i : Fin 7, rep8 i ∈ cls8 i := by decide
  have bij : Function.Bijective F := by
    constructor
    · intro i j h
      have c : IsConj (rep8 i) (rep8 j) := ConjClasses.mk_eq_mk_iff_isConj.mp h
      exact (h2 (rep8 j)).unique ((h1' _ _).mp c) (self j)
    · intro c
      induction c using Quotient.inductionOn with
      | h g =>
        obtain ⟨i, hi, -⟩ := h2 g
        exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr ((h1' i g).mpr hi)⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_fin]

/-! ### Subgroups of `D_12` -/

/-- `x.grp.zoo.dihedral-subgroups-and-centre.04.solution` -/
theorem subgroups_of_d12 :
    Nat.card (Subgroup (DihedralGroup 12)) = 34 ∧
    Nat.card {A : Subgroup (DihedralGroup 12) // Nat.card A = 4} = 7 ∧
    Nat.card {A : Subgroup (DihedralGroup 12) // Nat.card A = 4 ∧ IsCyclic A} = 1 ∧
    (∀ A : Subgroup (DihedralGroup 12), Nat.card A = 4 →
      (IsCyclic A ↔ A = Subgroup.zpowers (r 3)) ∧
      (A.Normal ↔ A = Subgroup.zpowers (r 3))) ∧
    Nat.card (Subgroup.zpowers (r 3 : DihedralGroup 12)) = 4 ∧
    Nat.card {A : Subgroup (DihedralGroup 12) // A.Normal} = 9 ∧
    (∀ A : Subgroup (DihedralGroup 12), A ≤ Subgroup.zpowers (r 1) → A.Normal) ∧
    (∀ k : ℕ, k < 6 → ∃ A : Subgroup (DihedralGroup 12),
      (A : Set (DihedralGroup 12)) = {1, r 6, sr (k : ZMod 12), sr ((k : ZMod 12) + 6)} ∧
      Nat.card A = 4 ∧ orderOf (r 6 : DihedralGroup 12) = 2 ∧
      orderOf (sr (k : ZMod 12)) = 2 ∧ orderOf (sr ((k : ZMod 12) + 6)) = 2) ∧
    (∀ A : Subgroup (DihedralGroup 12), Nat.card A = 4 → A = Subgroup.zpowers (r 3) ∨
      ∃ k : ℕ, k < 6 ∧
        (A : Set (DihedralGroup 12)) = {1, r 6, sr (k : ZMod 12), sr ((k : ZMod 12) + 6)}) := by
  classical
  have d3 : (3 : ℕ) ∣ 12 := by norm_num
  have d6 : (6 : ℕ) ∣ 12 := by norm_num
  have R3 : Subgroups.R 12 3 = Subgroup.zpowers (r 3 : DihedralGroup 12) := rfl
  have cR : Nat.card (Subgroup.zpowers (r 3 : DihedralGroup 12)) = 4 := by
    rw [← R3, Subgroups.card_R d3]
  have cyc : IsCyclic (Subgroup.zpowers (r 3 : DihedralGroup 12)) := inferInstance
  have key : ∀ A : Subgroup (DihedralGroup 12), Nat.card A = 4 →
      A = Subgroup.zpowers (r 3) ∨
      (Count.refl A ∧ ¬ IsCyclic A ∧ ¬ A.Normal) := by
    intro A hA
    obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := Subgroups.classify A
    · rw [Subgroups.card_R hd] at hA
      have : d = 3 := by
        have := Nat.div_div_self hd (by norm_num : (12 : ℕ) ≠ 0)
        rw [hA] at this
        omega
      subst this
      exact Or.inl R3
    · right
      rw [Subgroups.card_H hd] at hA
      have : d = 6 := by
        have h2 : 12 / d = 2 := by omega
        have := Nat.div_div_self hd (by norm_num : (12 : ℕ) ≠ 0)
        rw [h2] at this
        omega
      subst this
      refine ⟨⟨_, Subgroups.sr_self _ _ _⟩, ?_, ?_⟩
      · intro hc
        have two : ∀ g ∈ Subgroups.H 12 6 (k : ZMod 12), g * g = 1 := by
          intro g hg
          cases g with
          | r i =>
            rw [Subgroups.r_mem_H d6] at hg
            have t : ∀ i : ZMod 12,
                ZMod.castHom (by norm_num : 6 ∣ 12) (ZMod 6) i = 0 → i + i = 0 := by decide
            rw [r_mul_r, t i hg, r_zero]
          | sr i => exact sr_mul_self i
        obtain ⟨g, hg⟩ := hc.exists_generator
        have o := orderOf_eq_card_of_forall_mem_zpowers hg
        rw [Subgroups.card_H d6] at o
        have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by
          rw [sq]
          exact Subtype.ext (two g.1 g.2))
        rw [o] at this
        norm_num at this
      · intro hn
        have l := ((Normal.generators 12).1 _).mp hn
        rcases l with ⟨e, he, h⟩ | h | ⟨-, h | h⟩
        · exact Subgroups.no_sr 12 e k (h ▸ Subgroups.sr_self _ _ _)
        · have := congrArg (fun T : Subgroup (DihedralGroup 12) => Nat.card T) h
          beta_reduce at this
          rw [Subgroups.card_H d6, Subgroup.card_top, DihedralGroup.nat_card] at this
          norm_num at this
        · have := congrArg (fun T : Subgroup (DihedralGroup 12) => Nat.card T) h
          beta_reduce at this
          rw [Subgroups.card_H d6, Subgroups.card_H (by norm_num : 2 ∣ 12)] at this
          norm_num at this
        · have := congrArg (fun T : Subgroup (DihedralGroup 12) => Nat.card T) h
          beta_reduce at this
          rw [Subgroups.card_H d6, Subgroups.card_H (by norm_num : 2 ∣ 12)] at this
          norm_num at this
  have iff : ∀ A : Subgroup (DihedralGroup 12), Nat.card A = 4 →
      (IsCyclic A ↔ A = Subgroup.zpowers (r 3)) ∧
      (A.Normal ↔ A = Subgroup.zpowers (r 3)) := by
    intro A hA
    constructor
    · constructor
      · intro h
        rcases key A hA with e | ⟨-, nc, -⟩
        · exact e
        · exact absurd h nc
      · rintro rfl; exact cyc
    · constructor
      · intro h
        rcases key A hA with e | ⟨-, -, nn⟩
        · exact e
        · exact absurd h nn
      · rintro rfl; exact R3 ▸ Normal.testR 3
  have total : Nat.card (Subgroup (DihedralGroup 12)) = 34 := by
    rw [(Count.certificate 12).1]
    decide
  have six6 : ∀ k : ℕ, (Subgroups.H 12 6 (k : ZMod 12) : Set (DihedralGroup 12)) =
      {1, r 6, sr (k : ZMod 12), sr ((k : ZMod 12) + 6)} := by
    intro k
    have tr : ∀ i : ZMod 12, ZMod.castHom (by norm_num : 6 ∣ 12) (ZMod 6) i = 0 ↔
        i = 0 ∨ i = 6 := by decide
    have ts : ∀ i j : ZMod 12, ZMod.castHom (by norm_num : 6 ∣ 12) (ZMod 6) i =
        ZMod.castHom (by norm_num : 6 ∣ 12) (ZMod 6) j ↔ i = j ∨ i = j + 6 := by decide
    ext g
    cases g with
    | r i =>
      rw [SetLike.mem_coe, Subgroups.r_mem_H d6, tr]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← r_zero, r.injEq, reduceCtorEq,
        or_false]
    | sr i =>
      rw [SetLike.mem_coe, Subgroups.sr_mem_H d6, ts]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← r_zero, sr.injEq, reduceCtorEq,
        false_or]
  refine ⟨total, ?_, ?_, iff, cR, ?_, ?_, ?_, ?_⟩
  · have six := (Count.certificate 12).2.2.2 6 d6
    have nr : ¬ Count.refl (Subgroup.zpowers (r 3 : DihedralGroup 12)) := by
      rintro ⟨i, hi⟩
      exact Subgroups.no_sr 12 3 i hi
    have e : {A : Subgroup (DihedralGroup 12) | Nat.card A = 4} =
        insert (Subgroup.zpowers (r 3))
          {A : Subgroup (DihedralGroup 12) | Count.refl A ∧ Nat.card A = 2 * (12 / 6)} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, show 2 * (12 / 6) = 4 by norm_num]
      constructor
      · intro h
        rcases key A h with e | ⟨hr, -, -⟩
        · exact Or.inl e
        · exact Or.inr ⟨hr, h⟩
      · rintro (rfl | ⟨-, h⟩)
        · exact cR
        · exact h
    change Nat.card ↥{A : Subgroup (DihedralGroup 12) | Nat.card A = 4} = 7
    rw [Nat.card_coe_set_eq, e, Set.ncard_insert_of_notMem (by exact fun h => nr (And.left h)) (Set.toFinite _),
      ← Nat.card_coe_set_eq {A : Subgroup (DihedralGroup 12) | Count.refl A ∧
        Nat.card A = 2 * (12 / 6)}]
    exact congrArg (· + 1) six
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨_, cR, cyc⟩, ?_⟩
    rintro ⟨A, hA, hc⟩
    exact Subtype.ext ((iff A hA).1.mp hc)
  · rw [(Normal.generators 12).2.1]
    decide
  · intro A hA
    obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := Subgroups.classify A
    · exact Normal.testR d
    · have := hA (Subgroups.sr_self 12 d (k : ZMod 12))
      exact absurd this (Subgroups.no_sr 12 1 _ ∘ fun h => by
        simpa [Subgroups.R] using h)
  · intro k _
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨_, six6 k, ?_, orderOf_eq_prime (by decide) (by decide), orderOf_sr _,
      orderOf_sr _⟩
    rw [Subgroups.card_H d6]
  · intro A hA
    rcases key A hA with e | ⟨⟨i, hi⟩, -, -⟩
    · exact Or.inl e
    · right
      obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := Subgroups.classify A
      · exact absurd hi (Subgroups.no_sr 12 d i)
      · rw [Subgroups.card_H hd] at hA
        have : d = 6 := by
          have h2 : 12 / d = 2 := by omega
          have := Nat.div_div_self hd (by norm_num : (12 : ℕ) ≠ 0)
          rw [h2] at this
          omega
        subst this
        exact ⟨k, hk, six6 k⟩

/-! ### Self-normalising reflections, and subgroups of order four -/

/-- `x.grp.zoo.dihedral-subgroups-and-centre.05.solution` -/
theorem normalisers_and_order_four :
    (∀ n : ℕ, Odd n → ∀ A : Subgroup (DihedralGroup n), Nat.card A = 2 →
      Subgroup.normalizer (A : Set (DihedralGroup n)) = A) ∧
    (∀ q : ℕ, q ≠ 0 → ∃ A B : Subgroup (DihedralGroup (4 * q)),
      A = Subgroup.zpowers (r (q : ZMod (4 * q))) ∧
      (B : Set (DihedralGroup (4 * q))) =
        {1, r ((2 * q : ℕ) : ZMod (4 * q)), sr 0, sr ((2 * q : ℕ) : ZMod (4 * q))} ∧
      Nat.card A = 4 ∧ Nat.card B = 4 ∧ IsCyclic A ∧ ¬ IsCyclic B ∧
      (∀ g ∈ B, g * g = 1) ∧
      ¬ ∃ g : DihedralGroup (4 * q), A.map (MulAut.conj g).toMonoidHom = B) ∧
    ¬ (∀ n : ℕ, n ≠ 0 → 4 ∣ n → ∀ A B : Subgroup (DihedralGroup n),
      Nat.card A = 4 → Nat.card B = 4 →
      ∃ g : DihedralGroup n, A.map (MulAut.conj g).toMonoidHom = B) := by
  have part2 : ∀ q : ℕ, q ≠ 0 → ∃ A B : Subgroup (DihedralGroup (4 * q)),
      A = Subgroup.zpowers (r (q : ZMod (4 * q))) ∧
      (B : Set (DihedralGroup (4 * q))) =
        {1, r ((2 * q : ℕ) : ZMod (4 * q)), sr 0, sr ((2 * q : ℕ) : ZMod (4 * q))} ∧
      Nat.card A = 4 ∧ Nat.card B = 4 ∧ IsCyclic A ∧ ¬ IsCyclic B ∧
      (∀ g ∈ B, g * g = 1) ∧
      ¬ ∃ g : DihedralGroup (4 * q), A.map (MulAut.conj g).toMonoidHom = B := by
    intro q hq
    have : NeZero (4 * q) := ⟨by omega⟩
    have q0 : 0 < q := by omega
    have dq : q ∣ 4 * q := dvd_mul_left _ _
    have dh : 2 * q ∣ 4 * q := ⟨2, by ring⟩
    have e4 : 4 * q / q = 4 := Nat.mul_div_cancel _ q0
    have e2 : 4 * q / (2 * q) = 2 := Nat.div_eq_of_eq_mul_left (by omega) (by ring)
    have cA : Nat.card (Subgroups.R (4 * q) q) = 4 := by
      rw [Subgroups.card_R dq, e4]
    have cB : Nat.card (Subgroups.H (4 * q) (2 * q) 0) = 4 := by
      rw [Subgroups.card_H dh, e2]
    have cyc : IsCyclic (Subgroups.R (4 * q) q) := by
      unfold Subgroups.R; infer_instance
    have two : ∀ g ∈ Subgroups.H (4 * q) (2 * q) 0, g * g = 1 := by
      intro g hg
      cases g with
      | r i =>
        rw [Subgroups.r_mem_H dh] at hg
        have d : 2 * q ∣ i.val := by
          rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (Subgroups.red dh), ZMod.natCast_zmod_val]
          exact hg
        obtain ⟨m, hm⟩ := d
        have : i + i = 0 := by
          have c : ((4 * q : ℕ) : ZMod (4 * q)) = 0 := ZMod.natCast_self _
          rw [← ZMod.natCast_zmod_val i, hm, ← Nat.cast_add,
            show 2 * q * m + 2 * q * m = (4 * q) * m by ring, Nat.cast_mul, c, zero_mul]
        rw [r_mul_r, this, r_zero]
      | sr i => exact sr_mul_self i
    have nc : ¬ IsCyclic (Subgroups.H (4 * q) (2 * q) 0) := by
      intro hc
      obtain ⟨g, hg⟩ := hc.exists_generator
      have o := orderOf_eq_card_of_forall_mem_zpowers hg
      rw [cB] at o
      have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by
        rw [sq]
        exact Subtype.ext (two g.1 g.2))
      rw [o] at this
      norm_num at this
    have c4 : ((4 * q : ℕ) : ZMod (4 * q)) = 0 := ZMod.natCast_self _
    have dbl : ((2 * q : ℕ) : ZMod (4 * q)) + (2 * q : ℕ) = 0 := by
      rw [← Nat.cast_add, show 2 * q + 2 * q = 4 * q by ring, c4]
    have set4 : (Subgroups.H (4 * q) (2 * q) 0 : Set (DihedralGroup (4 * q))) =
        {1, r ((2 * q : ℕ) : ZMod (4 * q)), sr 0, sr ((2 * q : ℕ) : ZMod (4 * q))} := by
      let c : ZMod (4 * q) := (2 * q : ℕ)
      let T : Subgroup (DihedralGroup (4 * q)) := Subgroups.H (4 * q) (2 * q) 0
      have rc : r c ∈ T := Subgroup.subset_closure (Set.mem_insert _ _)
      have s0 : sr (0 : ZMod (4 * q)) ∈ T := Subgroups.sr_self _ _ _
      have sc : sr c ∈ T := by
        have := mul_mem s0 rc
        rwa [sr_mul_r, zero_add] at this
      have sub : ({1, r c, sr 0, sr c} : Set (DihedralGroup (4 * q))) ⊆ T := by
        rintro g (rfl | rfl | rfl | rfl)
        exacts [one_mem _, rc, s0, sc]
      have c0 : c ≠ 0 := by
        intro h
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
        omega
      have four : ({1, r c, sr 0, sr c} : Set (DihedralGroup (4 * q))).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
        · simpa using c0.symm
        · simp
        · simp [← r_zero, c0.symm]
      symm
      refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
      rw [four, ← Nat.card_coe_set_eq]
      exact cB.le
    refine ⟨_, _, rfl, set4, cA, cB, cyc, nc, two, ?_⟩
    rintro ⟨g, h⟩
    apply nc
    rw [← h]
    exact isCyclic_of_surjective _
      ((MulAut.conj g).subgroupMap (Subgroups.R (4 * q) q)).surjective
  refine ⟨?_, part2, ?_⟩
  · intro n odd A hA
    have n0 : n ≠ 0 := by rintro rfl; simp at odd
    have : NeZero n := ⟨n0⟩
    have two (i : ZMod n) (h : i + i = 0) : i = 0 := by
      rcases (ZMod.neg_eq_self_iff i).mp (neg_eq_of_add_eq_zero_left h) with h | h
      · exact h
      · exact absurd (h ▸ even_two_mul i.val) (Nat.not_even_iff_odd.mpr odd)
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨⟨x, hx⟩, x1, uniq⟩ :=
      (Nat.card_eq_two_iff' (1 : A)).mp hA
    have x1' : x ≠ 1 := fun h => x1 (Subtype.ext h)
    have mem : ∀ y, y ∈ A ↔ y = 1 ∨ y = x := by
      intro y
      constructor
      · intro hy
        by_cases h : y = 1
        · exact Or.inl h
        · exact Or.inr (congrArg Subtype.val
            (uniq ⟨y, hy⟩ (fun e => h (congrArg Subtype.val e))))
      · rintro (rfl | rfl)
        exacts [one_mem _, hx]
    have xx : x * x = 1 := by
      rcases (mem _).mp (mul_mem hx hx) with h | h
      · exact h
      · exact absurd (mul_left_cancel (a := x) (b := x) (c := 1) (by rw [mul_one, h])) x1'
    have refl : ∃ k, x = sr k := by
      cases x with
      | r i =>
        rw [r_mul_r, one_def] at xx
        have := two i (by injection xx)
        exact absurd (by rw [this, r_zero]) x1'
      | sr k => exact ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := refl
    apply le_antisymm
    · intro g hg
      have c := (Subgroup.mem_normalizer_iff.mp hg (sr k)).mp hx
      have com : g * sr k = sr k * g := by
        rcases (mem _).mp c with h | h
        · exact absurd (conj_eq_one_iff.mp h) x1'
        · exact mul_inv_eq_iff_eq_mul.mp h
      rw [mem]
      cases g with
      | r j =>
        rw [r_mul_sr, sr_mul_r] at com
        injection com with com
        have : j = 0 := two j (by linear_combination -com)
        exact Or.inl (by rw [this, r_zero])
      | sr j =>
        rw [sr_mul_sr, sr_mul_sr] at com
        injection com with com
        have : k - j = 0 := two _ (by linear_combination com)
        exact Or.inr (by rw [sub_eq_zero.mp this])
    · exact Subgroup.le_normalizer
  · intro h
    obtain ⟨A, B, -, -, cA, cB, -, -, -, no⟩ := part2 1 one_ne_zero
    exact no (h 4 (by norm_num) (dvd_refl 4) A B cA cB)

end Arche.Lessons.Sol.L8.B19
