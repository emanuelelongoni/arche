import Mathlib

/-!
Certificates for one witness and thirteen worked solutions of exercises on orders of elements
and orders of powers (lessons of the foundations cluster).
-/

namespace Arche.Lessons.Sol.L1.B25

open Equiv

/-! ### The Latin square that is not a group table -/

/-- The table of the witness, with `e, a, b, c, d` numbered `0, ..., 4`. -/
def latinTable : Fin 5 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4], ![1,0,3,4,2], ![2,4,0,1,3], ![3,2,4,0,1], ![4,3,1,2,0]]

/-- A second loop, used only for the remark that left and right inverses may differ. -/
def loopTable : Fin 5 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4], ![1,0,3,4,2], ![2,3,4,0,1], ![3,4,1,2,0], ![4,2,0,1,3]]

/-- grp.foundations.false-latin-square-is-a-group-table.witness -/
theorem latin_square_not_group :
    ((∀ x, Function.Bijective (latinTable x)) ∧
      (∀ y, Function.Bijective (fun x => latinTable x y))) ∧
    (∀ x, latinTable 0 x = x ∧ latinTable x 0 = x) ∧
    (∀ x, latinTable x x = 0) ∧
    (latinTable (latinTable 1 1) 2 = 2 ∧ latinTable 1 (latinTable 1 2) = 4) ∧
    (¬ ∀ x y z, latinTable (latinTable x y) z = latinTable x (latinTable y z)) ∧
    (¬ ∃ G : Group (Fin 5), ∀ x y, G.mul x y = latinTable x y) ∧
    (∀ (α : Type*) (op : α → α → α),
      ((∀ a, Function.Bijective (op a)) ∧ (∀ a, Function.Bijective (fun y => op y a))) ↔
        ∀ a b, (∃! x, op a x = b) ∧ (∃! y, op y a = b)) ∧
    (((∀ x, Function.Bijective (loopTable x)) ∧
        (∀ y, Function.Bijective (fun x => loopTable x y))) ∧
      (∀ x, loopTable 0 x = x ∧ loopTable x 0 = x) ∧
      loopTable 2 3 = 0 ∧ loopTable 3 2 ≠ 0) := by
  have hna : ¬ ∀ x y z, latinTable (latinTable x y) z = latinTable x (latinTable y z) := by
    intro h
    exact absurd (h 1 1 2) (by decide)
  refine ⟨by unfold Function.Bijective Function.Injective Function.Surjective; decide,
    by decide, by decide, by decide, hna, ?_, ?_,
    by unfold Function.Bijective Function.Injective Function.Surjective; decide⟩
  · rintro ⟨G, hG⟩
    apply hna
    intro x y z
    have : G.mul (G.mul x y) z = G.mul x (G.mul y z) := G.mul_assoc x y z
    rwa [hG, hG, hG, hG] at this
  · intro α op
    constructor
    · rintro ⟨h1, h2⟩ a b
      exact ⟨(h1 a).existsUnique b, (h2 a).existsUnique b⟩
    · intro h
      exact ⟨fun a => Function.bijective_iff_existsUnique _ |>.2 fun b => (h a b).1,
        fun a => Function.bijective_iff_existsUnique _ |>.2 fun b => (h a b).2⟩

/-! ### Orders of the units modulo a prime -/

lemma orderOf_eq_iff' {M : Type*} [Monoid M] (x : M) (d : ℕ) (hd : 0 < d) :
    orderOf x = d ↔ x ^ d = 1 ∧ ∀ m : Fin d, 0 < m.val → x ^ m.val ≠ 1 := by
  rw [orderOf_eq_iff hd]
  exact and_congr_right fun _ => ⟨fun h m hm => h m.val m.isLt hm,
    fun h m hm hm0 => h ⟨m, hm⟩ hm0⟩

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- x.grp.foundations.order-of-element.15.solution -/
theorem units_mod_prime_orders :
    (∀ x : ZMod 5, x ≠ 0 → orderOf x ∈ ({1,2,4} : Finset ℕ) ∧
      (orderOf x = 1 ↔ x = 1) ∧ (orderOf x = 2 ↔ x = 4) ∧
      (orderOf x = 4 ↔ x ∈ ({2,3} : Finset (ZMod 5)))) ∧
    (∀ x : ZMod 7, x ≠ 0 → orderOf x ∈ ({1,2,3,6} : Finset ℕ) ∧
      (orderOf x = 1 ↔ x = 1) ∧ (orderOf x = 2 ↔ x = 6) ∧
      (orderOf x = 3 ↔ x ∈ ({2,4} : Finset (ZMod 7))) ∧
      (orderOf x = 6 ↔ x ∈ ({3,5} : Finset (ZMod 7)))) ∧
    (∀ x : ZMod 11, x ≠ 0 → orderOf x ∈ ({1,2,5,10} : Finset ℕ) ∧
      (orderOf x = 1 ↔ x = 1) ∧ (orderOf x = 2 ↔ x = 10) ∧
      (orderOf x = 5 ↔ x ∈ ({3,4,5,9} : Finset (ZMod 11))) ∧
      (orderOf x = 10 ↔ x ∈ ({2,6,7,8} : Finset (ZMod 11)))) ∧
    (∀ x : ZMod 13, x ≠ 0 → orderOf x ∈ ({1,2,3,4,6,12} : Finset ℕ) ∧
      (orderOf x = 1 ↔ x = 1) ∧ (orderOf x = 2 ↔ x = 12) ∧
      (orderOf x = 3 ↔ x ∈ ({3,9} : Finset (ZMod 13))) ∧
      (orderOf x = 4 ↔ x ∈ ({5,8} : Finset (ZMod 13))) ∧
      (orderOf x = 6 ↔ x ∈ ({4,10} : Finset (ZMod 13))) ∧
      (orderOf x = 12 ↔ x ∈ ({2,6,7,11} : Finset (ZMod 13)))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ x : (ZMod p)ˣ, orderOf x ∣ p - 1) ∧
      (∀ d : ℕ, d ∣ p - 1 →
        (Finset.univ.filter (fun x : (ZMod p)ˣ => orderOf x = d)).card = d.totient) ∧
      (∀ d : ℕ,
        (Finset.univ.filter (fun x : (ZMod p)ˣ => orderOf x = d)).card = 0 ∨
        (Finset.univ.filter (fun x : (ZMod p)ˣ => orderOf x = d)).card = d.totient) ∧
      (∃ g : (ZMod p)ˣ, orderOf g = p - 1) ∧ IsCyclic (ZMod p)ˣ ∧
      (p ≠ 2 → ∀ x : (ZMod p)ˣ, orderOf x = 2 ↔ x = -1)) ∧
    (IsLeast {n : ℕ | orderOf (n : ZMod 5) = 4} 2 ∧ IsLeast {n : ℕ | orderOf (n : ZMod 7) = 6} 3 ∧
      IsLeast {n : ℕ | orderOf (n : ZMod 11) = 10} 2 ∧
      IsLeast {n : ℕ | orderOf (n : ZMod 13) = 12} 2) ∧
    ((∀ x : ZMod 15, (orderOf x = 2 ↔ x ∈ ({4,11,14} : Finset (ZMod 15)))) ∧
      ({4,11,14} : Finset (ZMod 15)).card = 3 ∧ Nat.totient 2 = 1 ∧
      Nat.card (ZMod 15)ˣ = 8 ∧ (∀ x : (ZMod 15)ˣ, orderOf x ≠ 8) ∧
      (∀ x : ZMod 15, x ^ 2 - 1 = 0 ↔ x ∈ ({1,4,11,14} : Finset (ZMod 15)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton,
      orderOf_eq_iff' x _ (by norm_num : 0 < 1), orderOf_eq_iff' x _ (by norm_num : 0 < 2),
      orderOf_eq_iff' x _ (by norm_num : 0 < 4)]
    revert x; decide
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton,
      orderOf_eq_iff' x _ (by norm_num : 0 < 1), orderOf_eq_iff' x _ (by norm_num : 0 < 2),
      orderOf_eq_iff' x _ (by norm_num : 0 < 3), orderOf_eq_iff' x _ (by norm_num : 0 < 6)]
    revert x; decide
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton,
      orderOf_eq_iff' x _ (by norm_num : 0 < 1), orderOf_eq_iff' x _ (by norm_num : 0 < 2),
      orderOf_eq_iff' x _ (by norm_num : 0 < 5), orderOf_eq_iff' x _ (by norm_num : 0 < 10)]
    revert x; decide
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton,
      orderOf_eq_iff' x _ (by norm_num : 0 < 1), orderOf_eq_iff' x _ (by norm_num : 0 < 2),
      orderOf_eq_iff' x _ (by norm_num : 0 < 3), orderOf_eq_iff' x _ (by norm_num : 0 < 4),
      orderOf_eq_iff' x _ (by norm_num : 0 < 6), orderOf_eq_iff' x _ (by norm_num : 0 < 12)]
    revert x; decide
  · intro p _
    have hp : p.Prime := Fact.out
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have h2 : ∀ d : ℕ, d ∣ p - 1 →
        (Finset.univ.filter (fun x : (ZMod p)ˣ => orderOf x = d)).card = d.totient :=
      fun d hd => IsCyclic.card_orderOf_eq_totient (hcard ▸ hd)
    have h1 : ∀ x : (ZMod p)ˣ, orderOf x ∣ p - 1 := fun x => hcard ▸ orderOf_dvd_card
    refine ⟨h1, h2, ?_, ?_, inferInstance, ?_⟩
    · intro d
      by_cases hd : d ∣ p - 1
      · exact Or.inr (h2 d hd)
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hd (hx ▸ h1 x)
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      refine ⟨g, ?_⟩
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    · intro hp2 x
      have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
        intro h
        have h' : (-1 : ZMod p) = 1 := by simpa using congrArg Units.val h
        have : ((2 : ℕ) : ZMod p) = 0 := by
          push_cast; linear_combination -h'
        rw [ZMod.natCast_eq_zero_iff] at this
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      constructor
      · intro hx
        have hx2 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
        have hv : (x : ZMod p) ^ 2 = 1 := by
          have := congrArg Units.val hx2; simpa using this
        rcases sq_eq_one_iff.1 hv with h | h
        · have : x = 1 := Units.ext (by simpa using h)
          rw [this, orderOf_one] at hx
          exact absurd hx (by norm_num)
        · exact Units.ext (by simpa using h)
      · rintro rfl
        exact orderOf_eq_prime (by simp) hne
  · have key : ∀ (q d g : ℕ), 0 < d → ((g : ZMod q) ^ d = 1 ∧
        ∀ m : Fin d, 0 < m.val → (g : ZMod q) ^ m.val ≠ 1) →
        (∀ n < g, ¬ ((n : ZMod q) ^ d = 1 ∧ ∀ m : Fin d, 0 < m.val → (n : ZMod q) ^ m.val ≠ 1)) →
        IsLeast {n : ℕ | orderOf (n : ZMod q) = d} g := by
      intro q d g hd h1 h2
      refine ⟨(orderOf_eq_iff' _ _ hd).2 h1, fun n hn => ?_⟩
      by_contra h
      exact h2 n (not_le.1 h) ((orderOf_eq_iff' _ _ hd).1 hn)
    exact ⟨key 5 4 2 (by norm_num) (by decide) (by decide),
      key 7 6 3 (by norm_num) (by decide) (by decide),
      key 11 10 2 (by norm_num) (by decide) (by decide),
      key 13 12 2 (by norm_num) (by decide) (by decide)⟩
  · refine ⟨?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro x
      rw [orderOf_eq_iff' x _ (by norm_num : 0 < 2)]
      revert x; decide
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
    · intro x h
      have h8 := ((orderOf_eq_iff' x 8 (by norm_num)).1 h).2 ⟨4, by norm_num⟩ (by norm_num)
      have : ∀ y : (ZMod 15)ˣ, y ^ 4 = 1 := by decide
      exact h8 (this x)

/-! ### A group of order 2m, m odd -/

lemma a4_squares :
    ∀ x : alternatingGroup (Fin 4), ∃ a b : alternatingGroup (Fin 4), x = a ^ 2 * b ^ 2 := by
  decide

lemma a4_no_six (K : Subgroup (alternatingGroup (Fin 4))) : Nat.card K ≠ 6 := by
  intro h
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hi : K.index = 2 := by
    have := K.card_mul_index
    rw [h, h12] at this; omega
  have : K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, rfl⟩ := a4_squares x
    exact K.mul_mem (Subgroup.sq_mem_of_index_two hi a) (Subgroup.sq_mem_of_index_two hi b)
  rw [this, Subgroup.card_top, h12] at h
  omega

/-- x.grp.foundations.order-of-element.16.solution -/
theorem subgroup_of_half_order :
    (∀ (G : Type*) [Group G] [Finite G] (m : ℕ), Odd m → Nat.card G = 2 * m →
      ∃ K : Subgroup G, Nat.card K = m) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 2 * 6 ∧
      (∀ K : Subgroup (alternatingGroup (Fin 4)), Nat.card K ≠ 6) ∧
      (∀ t : alternatingGroup (Fin 4), orderOf t = 2 →
        Perm.sign (Equiv.mulLeft t) = 1)) := by
  refine ⟨?_, ?_, a4_no_six, ?_⟩
  · intro G _ _ m hm hG
    classical
    have := Fintype.ofFinite G
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 m)
    have ht2 : t * t = 1 := by rw [← sq, ← ht]; exact pow_orderOf_eq_one t
    have ht1 : t ≠ 1 := by
      intro h; rw [h, orderOf_one] at ht; omega
    let ε : G →* ℤˣ := Perm.sign.comp (MulAction.toPermHom G G)
    have hsq : (MulAction.toPermHom G G t) ^ 2 = 1 := by
      rw [← map_pow, sq, ht2, map_one]
    have hsupp : (MulAction.toPermHom G G t).supportFinset = Finset.univ := by
      ext x
      simp only [Perm.mem_supportFinset_iff, Finset.mem_univ, iff_true]
      intro h
      apply ht1
      have h' : t * x = x := h
      simpa using h'
    have hεt : ε t = -1 := by
      have hct : (MulAction.toPermHom G G t).cycleType = Multiset.replicate m 2 := by
        have h2 : ∀ n ∈ (MulAction.toPermHom G G t).cycleType, n = 2 := by
          intro n hn
          have hdvd : n ∣ orderOf (MulAction.toPermHom G G t) :=
            Perm.dvd_of_mem_cycleType hn
          have h2 : n ∣ 2 := hdvd.trans (orderOf_dvd_of_pow_eq_one hsq)
          have hn2 := Perm.two_le_of_mem_cycleType hn
          have := Nat.le_of_dvd two_pos h2
          omega
        rw [Multiset.eq_replicate]
        refine ⟨?_, h2⟩
        have hs := Perm.sum_cycleType (MulAction.toPermHom G G t)
        rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, hG,
          Multiset.eq_replicate_card.2 h2, Multiset.sum_replicate, smul_eq_mul] at hs
        omega
      change Perm.sign (MulAction.toPermHom G G t) = -1
      rw [Perm.sign_of_cycleType, hct]
      simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
      have : m * 2 + m = 2 * m + m := by ring
      rw [this, pow_add, pow_mul]
      simp [hm.neg_one_pow]
    refine ⟨ε.ker, ?_⟩
    have hsurj : Function.Surjective ε := by
      intro u
      rcases Int.units_eq_one_or u with h | h
      · exact ⟨1, by rw [map_one, h]⟩
      · exact ⟨t, by rw [hεt, h]⟩
    have hi : ε.ker.index = 2 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
        Nat.card_eq_fintype_card, Fintype.card_units_int]
    have := ε.ker.card_mul_index
    rw [hi, hG] at this
    omega
  · rw [Nat.card_eq_fintype_card]; decide
  · intro t ht
    let f : alternatingGroup (Fin 4) →* ℤˣ :=
      Perm.sign.comp (MulAction.toPermHom (alternatingGroup (Fin 4)) (alternatingGroup (Fin 4)))
    change f t = 1
    obtain ⟨a, b, h⟩ := a4_squares t
    rw [h, map_mul, map_pow, map_pow, Int.units_sq, Int.units_sq, one_mul]

/-! ### Orders of powers -/

lemma zpowers_of_mod {G : Type*} [Group G] (g : G) (hg : orderOf g = 60) (a b m : ℕ)
    (h : (a * m) % 60 = b % 60) : g ^ b ∈ Subgroup.zpowers (g ^ a) := by
  have : (g ^ a) ^ m = g ^ b := by
    rw [← pow_mul, ← pow_mod_orderOf g (a * m), ← pow_mod_orderOf g b, hg, h]
  rw [← this]
  exact Subgroup.npow_mem_zpowers _ _

/-- x.grp.foundations.order-of-power.01.solution -/
theorem orders_of_powers_of_sixty {G : Type*} [Group G] (g : G) (hg : orderOf g = 60) :
    (orderOf (g ^ (14 : ℤ)) = 30 ∧ orderOf (g ^ (-25 : ℤ)) = 12 ∧
      orderOf (g ^ (45 : ℤ)) = 4 ∧ orderOf (g ^ (59 : ℤ)) = 60 ∧ orderOf (g ^ (0 : ℤ)) = 1) ∧
    (∀ k : ℕ, k < 60 → (Subgroup.zpowers (g ^ k) = Subgroup.zpowers (g ^ 25) ↔
      k ∈ ({5, 25, 35, 55} : Finset ℕ))) ∧
    g ^ (-25 : ℤ) = g ^ 35 := by
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  have hpow : ∀ k : ℕ, orderOf (g ^ k) = 60 / Nat.gcd 60 k := fun k => by
    rw [hfin.orderOf_pow, hg]
  have h60 : g ^ 60 = 1 := hg ▸ pow_orderOf_eq_one g
  refine ⟨⟨?_, ?_, ?_, ?_, by simp⟩, ?_, ?_⟩
  · rw [show (14 : ℤ) = ((14 : ℕ) : ℤ) from rfl, zpow_natCast, hpow]; decide
  · rw [zpow_neg, orderOf_inv, show (25 : ℤ) = ((25 : ℕ) : ℤ) from rfl, zpow_natCast, hpow]
    decide
  · rw [show (45 : ℤ) = ((45 : ℕ) : ℤ) from rfl, zpow_natCast, hpow]; decide
  · rw [show (59 : ℤ) = ((59 : ℕ) : ℤ) from rfl, zpow_natCast, hpow]; decide
  · intro k hk
    constructor
    · intro h
      have h1 : orderOf (g ^ k) = orderOf (g ^ 25) := by
        rw [← Nat.card_zpowers, h, Nat.card_zpowers]
      rw [hpow, hpow] at h1
      have key : ∀ j < 60, 60 / Nat.gcd 60 j = 60 / Nat.gcd 60 25 →
          j ∈ ({5, 25, 35, 55} : Finset ℕ) := by decide
      exact key k hk h1
    · intro h
      have both : ∀ a b : ℕ, (∃ m, (a * m) % 60 = b % 60) → (∃ m, (b * m) % 60 = a % 60) →
          Subgroup.zpowers (g ^ a) = Subgroup.zpowers (g ^ b) := by
        rintro a b ⟨m, hm⟩ ⟨n, hn⟩
        exact le_antisymm (Subgroup.zpowers_le.2 (zpowers_of_mod g hg b a n hn))
          (Subgroup.zpowers_le.2 (zpowers_of_mod g hg a b m hm))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact both 5 25 ⟨5, by norm_num⟩ ⟨5, by norm_num⟩
      · rfl
      · exact both 35 25 ⟨11, by norm_num⟩ ⟨11, by norm_num⟩
      · exact both 55 25 ⟨7, by norm_num⟩ ⟨7, by norm_num⟩
  · rw [zpow_neg, inv_eq_iff_mul_eq_one, show (25 : ℤ) = ((25 : ℕ) : ℤ) from rfl, zpow_natCast,
      ← pow_add]
    exact h60

lemma mem_zpowers_pow_iff {G : Type*} [Group G] (g : G) (k : ℤ) (hg : orderOf g ≠ 0) :
    g ∈ Subgroup.zpowers (g ^ k) ↔ Int.gcd (orderOf g) k = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    have h1 : g ^ (k * m - 1) = 1 := by
      have hm' : (g ^ k) ^ m = g := hm
      rw [zpow_sub, zpow_mul, hm', zpow_one, mul_inv_cancel]
    obtain ⟨c, hc⟩ := orderOf_dvd_iff_zpow_eq_one.2 h1
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨-c, m, by linear_combination hc⟩
  · intro h
    rw [← Int.isCoprime_iff_gcd_eq_one] at h
    obtain ⟨u, v, huv⟩ := h
    refine ⟨v, ?_⟩
    change (g ^ k) ^ v = g
    have : k * v = 1 - (orderOf g : ℤ) * u := by linear_combination huv
    rw [← zpow_mul, this, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, inv_one, mul_one]

/-- x.grp.foundations.order-of-power.02.solution -/
theorem count_powers_that_recover {G : Type*} [Group G] (g : G) :
    (∀ n : ℕ, orderOf g = n → n ≠ 0 → ∀ k : ℕ,
      (g ∈ Subgroup.zpowers (g ^ k) ↔ Nat.Coprime n k)) ∧
    (orderOf g = 12 → {k : ℕ | k < 12 ∧ g ∈ Subgroup.zpowers (g ^ k)} = {1, 5, 7, 11} ∧
      {k : ℕ | k < 12 ∧ g ∈ Subgroup.zpowers (g ^ k)}.ncard = 4) ∧
    (orderOf g = 18 → {k : ℕ | k < 18 ∧ g ∈ Subgroup.zpowers (g ^ k)} = {1, 5, 7, 11, 13, 17} ∧
      {k : ℕ | k < 18 ∧ g ∈ Subgroup.zpowers (g ^ k)}.ncard = 6) ∧
    (orderOf g = 30 → {k : ℕ | k < 30 ∧ g ∈ Subgroup.zpowers (g ^ k)} =
        {1, 7, 11, 13, 17, 19, 23, 29} ∧
      {k : ℕ | k < 30 ∧ g ∈ Subgroup.zpowers (g ^ k)}.ncard = 8) ∧
    (orderOf g = 100 → {k : ℕ | k < 100 ∧ g ∈ Subgroup.zpowers (g ^ k)}.ncard = 40) := by
  have main : ∀ n : ℕ, orderOf g = n → n ≠ 0 → ∀ k : ℕ,
      (g ∈ Subgroup.zpowers (g ^ k) ↔ Nat.Coprime n k) := by
    intro n hn h0 k
    have := mem_zpowers_pow_iff g (k : ℤ) (hn ▸ h0)
    rw [zpow_natCast, hn, Int.gcd_natCast_natCast] at this
    exact this
  have set_eq : ∀ n : ℕ, orderOf g = n → n ≠ 0 →
      {k : ℕ | k < n ∧ g ∈ Subgroup.zpowers (g ^ k)} =
        ((Finset.range n).filter (Nat.Coprime n) : Set ℕ) := by
    intro n hn h0
    ext k
    simp [main n hn h0 k]
  refine ⟨main, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [set_eq 12 h (by norm_num), Set.ncard_coe_finset]
    have e : (Finset.range 12).filter (Nat.Coprime 12) = {1, 5, 7, 11} := by decide
    rw [e]
    exact ⟨by simp, by decide⟩
  · rw [set_eq 18 h (by norm_num), Set.ncard_coe_finset]
    have e : (Finset.range 18).filter (Nat.Coprime 18) = {1, 5, 7, 11, 13, 17} := by decide
    rw [e]
    exact ⟨by simp, by decide⟩
  · rw [set_eq 30 h (by norm_num), Set.ncard_coe_finset]
    have e : (Finset.range 30).filter (Nat.Coprime 30) = {1, 7, 11, 13, 17, 19, 23, 29} := by
      decide
    rw [e]
    exact ⟨by simp, by decide⟩
  · rw [set_eq 100 h (by norm_num), Set.ncard_coe_finset]; decide

lemma zmod_orderOf_ofAdd_one (n : ℕ) : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma order_ten {G : Type*} [Group G] (g : G) (hg : orderOf g = 10) :
    g ^ 4 ≠ g ^ 2 ∧ g ^ 4 ≠ (g ^ 2)⁻¹ := by
  constructor
  · intro h
    have : g ^ 2 = 1 := by
      rw [show 4 = 2 + 2 from rfl, pow_add] at h
      exact mul_left_cancel (h.trans (mul_one _).symm)
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg] at this; omega
  · intro h
    have : g ^ 6 = 1 := by
      rw [show 6 = 4 + 2 from rfl, pow_add, h, inv_mul_cancel]
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg] at this; omega

/-- x.grp.foundations.order-of-power.04.solution -/
theorem order_of_power_true_false :
    (∀ (G : Type*) [Group G] (g : G), orderOf g ≠ 0 → ∀ k : ℤ, orderOf (g ^ k) ∣ orderOf g) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf (g ^ 6) = 5 →
      orderOf g ∈ ({5, 10, 15, 30} : Finset ℕ)) ∧
    (∀ n ∈ ({5, 10, 15, 30} : Finset ℕ),
      orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod n) ^ 6) = 5) ∧
    ((orderOf (Multiplicative.ofAdd (1 : ℤ) ^ 2) = orderOf (Multiplicative.ofAdd (1 : ℤ)) ∧
        ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ))) ∧
      ¬ (∀ (G : Type) [Group G] (g : G), orderOf (g ^ 2) = orderOf g →
        IsOfFinOrder g ∧ Odd (orderOf g)) ∧
      (∀ (G : Type*) [Group G] (g : G), IsOfFinOrder g → orderOf (g ^ 2) = orderOf g →
        Odd (orderOf g))) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 12 →
      Subgroup.zpowers (g ^ 4) = Subgroup.zpowers (g ^ 8)) ∧
    ((let h : Multiplicative (ZMod 10) := Multiplicative.ofAdd 1;
        orderOf h = 10 ∧ orderOf (h ^ 2) = 5 ∧ orderOf (h ^ 4) = 5 ∧
        h ^ 4 ≠ h ^ 2 ∧ h ^ 4 ≠ (h ^ 2)⁻¹) ∧
      (∀ (G : Type*) [Group G] (g : G), orderOf g = 10 →
        g ^ 4 ≠ g ^ 2 ∧ g ^ 4 ≠ (g ^ 2)⁻¹)) := by
  have hinf : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h⟩
    simp at h; omega
  have heq : orderOf (Multiplicative.ofAdd (1 : ℤ) ^ 2) = orderOf (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [orderOf_eq_zero hinf, orderOf_eq_zero]
    exact fun h => hinf (h.of_pow two_ne_zero)
  refine ⟨?_, ?_, ?_, ⟨⟨heq, hinf⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ g _ k
    apply orderOf_dvd_of_pow_eq_one
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  · intro G _ g h
    have h30 : g ^ 30 = 1 := by
      have := pow_orderOf_eq_one (g ^ 6)
      rwa [h, ← pow_mul] at this
    have hd : orderOf g ∣ 30 := orderOf_dvd_of_pow_eq_one h30
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.2 ⟨30, by norm_num, h30⟩
    rw [hfin.orderOf_pow] at h
    have hle := Nat.le_of_dvd (by norm_num) hd
    have key : ∀ n < 31, n ∣ 30 → n / Nat.gcd n 6 = 5 → n ∈ ({5, 10, 15, 30} : Finset ℕ) := by
      decide
    exact key _ (by omega) hd h
  · intro n hn
    have h0 : n ≠ 0 := by
      rintro rfl; simp at hn
    have h1 := zmod_orderOf_ofAdd_one n
    refine ⟨h1, ?_⟩
    have hfin : IsOfFinOrder (Multiplicative.ofAdd (1 : ZMod n)) :=
      orderOf_pos_iff.1 (by rw [h1]; omega)
    rw [hfin.orderOf_pow, h1]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  · intro h
    exact hinf (h _ _ heq).1
  · intro G _ g hfin h
    rw [hfin.orderOf_pow] at h
    have h0 := hfin.orderOf_pos
    have hg1 : Nat.gcd (orderOf g) 2 = 1 := by
      have hd : Nat.gcd (orderOf g) 2 ∣ 2 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h' | h'
      · exact h'
      · rw [h'] at h; omega
    exact Nat.coprime_two_right.1 hg1
  · intro G _ g hg
    have h12 : g ^ 12 = 1 := hg ▸ pow_orderOf_eq_one g
    have a : g ^ 8 = (g ^ 4) ^ 2 := by rw [← pow_mul]
    have b : g ^ 4 = (g ^ 8) ^ 2 := by
      rw [← pow_mul, show 8 * 2 = 12 + 4 from rfl, pow_add, h12, one_mul]
    apply le_antisymm
    · rw [Subgroup.zpowers_le, b]; exact Subgroup.npow_mem_zpowers _ _
    · rw [Subgroup.zpowers_le, a]; exact Subgroup.npow_mem_zpowers _ _
  · have h1 := zmod_orderOf_ofAdd_one 10
    have hfin : IsOfFinOrder (Multiplicative.ofAdd (1 : ZMod 10)) :=
      orderOf_pos_iff.1 (by rw [h1]; omega)
    refine ⟨h1, ?_, ?_, (order_ten _ h1).1, (order_ten _ h1).2⟩
    · rw [hfin.orderOf_pow, h1]; decide
    · rw [hfin.orderOf_pow, h1]; decide
  · intro G _ g hg
    exact order_ten g hg

/-- x.grp.foundations.order-of-power.05.solution -/
theorem infinite_order_recover {G : Type*} [Group G] (g : G) (hg : ¬ IsOfFinOrder g) (k : ℤ) :
    (g ∈ Subgroup.zpowers (g ^ k) ↔ k = 1 ∨ k = -1) ∧
    (k ≠ 0 → ¬ IsOfFinOrder (g ^ k)) ∧
    -- line E, from line C
    (∀ m : ℤ, g = (g ^ k) ^ m → g ^ (k * m) = g ∧ g ^ (k * m - 1) = 1) ∧
    -- line D, from line E and the infinite order of g
    (∀ m : ℤ, g ^ (k * m - 1) = 1 → k * m - 1 = 0) ∧
    -- line A, from line D
    (∀ m : ℤ, k * m - 1 = 0 → k * m = 1 ∧ (k = 1 ∨ k = -1)) ∧
    -- line G, which uses none of the lines above
    ((k = 1 → g = (g ^ k) ^ (1 : ℤ)) ∧ (k = -1 → g = (g ^ k) ^ (-1 : ℤ))) := by
  have inj := injective_zpow_iff_not_isOfFinOrder.2 hg
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro m hm
    have h1 : g ^ (k * m) = g := by rw [zpow_mul]; exact hm.symm
    exact ⟨h1, by rw [zpow_sub, h1, zpow_one, mul_inv_cancel]⟩
  · intro m hm
    exact inj (by simpa using hm)
  · intro m hm
    have h1 : k * m = 1 := by omega
    exact ⟨h1, Int.eq_one_or_neg_one_of_mul_eq_one h1⟩
  · rintro rfl; simp
  · rintro rfl; simp
  · rintro ⟨m, hm⟩
    have h1 : g ^ (k * m) = g ^ (1 : ℤ) := by
      rw [zpow_mul, zpow_one]; exact hm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (inj h1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · rw [zpow_one]; exact Subgroup.mem_zpowers g
    · exact ⟨-1, by simp⟩
  · intro hk h
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h2 : g ^ (k * n) = g ^ (0 : ℤ) := by
      rw [zpow_mul, zpow_natCast, h1, zpow_zero]
    rcases mul_eq_zero.1 (inj h2) with h | h
    · exact hk h
    · omega

/-! ### Units modulo 17 -/

lemma powers17 (x : ZMod 17) (hx : x ^ 16 = 1) (y : ZMod 17) :
    y ∈ Submonoid.powers x ↔ ∃ n : Fin 16, x ^ n.val = y := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % 16, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    change x ^ (n % 16) = x ^ n
    conv_rhs => rw [← Nat.div_add_mod n 16, pow_add, pow_mul, hx, one_pow, one_mul]
  · rintro ⟨n, rfl⟩
    exact ⟨n.val, rfl⟩

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- x.grp.foundations.order-of-power.07.solution -/
theorem units_mod_seventeen :
    (orderOf (3 : ZMod 17) = 16 ∧ ∀ x : ZMod 17, x ≠ 0 → x ∈ Submonoid.powers (3 : ZMod 17)) ∧
    ((List.range 16).map (fun k => (3 : ZMod 17) ^ k) =
      [1, 3, 9, 10, 13, 5, 15, 11, 16, 14, 8, 7, 4, 12, 2, 6]) ∧
    (∀ x : ZMod 17, x ≠ 0 →
      (orderOf x = 16 ↔ x ∈ ({3, 10, 5, 11, 14, 7, 12, 6} : Finset (ZMod 17))) ∧
      (orderOf x = 8 ↔ x ∈ ({9, 15, 8, 2} : Finset (ZMod 17))) ∧
      (orderOf x = 4 ↔ x ∈ ({13, 4} : Finset (ZMod 17))) ∧
      (orderOf x = 2 ↔ x = 16) ∧ (orderOf x = 1 ↔ x = 1)) ∧
    (∀ x : ZMod 17, x ^ 12 = 1 ↔ x ∈ ({1, 13, 16, 4} : Finset (ZMod 17))) ∧
    (∀ x : ZMod 17, x ≠ 0 → (Submonoid.powers x = Submonoid.powers (9 : ZMod 17) ↔
      x ∈ ({2, 8, 9, 15} : Finset (ZMod 17)))) := by
  have flt : ∀ x : ZMod 17, x ≠ 0 → x ^ 16 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, by decide, ?_, by decide, ?_⟩
  · rw [orderOf_eq_iff' _ _ (by norm_num : 0 < 16)]; decide
  · intro x hx
    rw [powers17 3 (by decide)]
    revert x; decide
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton,
      orderOf_eq_iff' x _ (by norm_num : 0 < 16), orderOf_eq_iff' x _ (by norm_num : 0 < 8),
      orderOf_eq_iff' x _ (by norm_num : 0 < 4), orderOf_eq_iff' x _ (by norm_num : 0 < 2),
      orderOf_eq_iff' x _ (by norm_num : 0 < 1)]
    revert x; decide +kernel
  · intro x hx
    have h9 : (9 : ZMod 17) ^ 16 = 1 := by decide
    have : Submonoid.powers x = Submonoid.powers (9 : ZMod 17) ↔
        (∃ n : Fin 16, x ^ n.val = 9) ∧ (∃ n : Fin 16, (9 : ZMod 17) ^ n.val = x) := by
      rw [← powers17 x (flt x hx), ← powers17 9 h9]
      constructor
      · intro h
        exact ⟨h ▸ Submonoid.mem_powers _, h ▸ Submonoid.mem_powers _⟩
      · rintro ⟨h1, h2⟩
        exact le_antisymm (Submonoid.powers_le.2 h2) (Submonoid.powers_le.2 h1)
    rw [this]
    clear this
    revert x; decide +kernel

/-! ### Roots of unity -/

open Complex in
lemma exp_eq_zeta (n : ℕ) (k : ℤ) :
    exp (2 * Real.pi * I * k / n) = exp (2 * Real.pi * I / n) ^ k := by
  rw [← exp_intCast_mul]; congr 1; ring

open Complex in
lemma order_root (n : ℕ) (hn : n ≠ 0) (k : ℤ) :
    orderOf (exp (2 * Real.pi * I * k / n)) = n / Int.gcd n k := by
  have hz := isPrimitiveRoot_exp n hn
  have ho : orderOf (exp (2 * Real.pi * I / n)) = n := hz.eq_orderOf.symm
  have hfin : IsOfFinOrder (exp (2 * Real.pi * I / n)) :=
    orderOf_pos_iff.1 (by rw [ho]; omega)
  have key : ∀ m : ℕ, orderOf (exp (2 * Real.pi * I / n) ^ m) = n / Nat.gcd n m := fun m => by
    rw [hfin.orderOf_pow, ho]
  rw [exp_eq_zeta, Int.gcd_def, Int.natAbs_natCast]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, key, Int.natAbs_natCast]
  · have inv : ∀ w : ℂ, orderOf w⁻¹ = orderOf w := fun w =>
      orderOf_eq_orderOf_iff.2 fun n => by rw [inv_pow, inv_eq_one]
    rw [zpow_neg, inv, zpow_natCast, key, Int.natAbs_neg, Int.natAbs_natCast]

open Complex in
/-- x.grp.foundations.order-of-power.08.solution -/
theorem orders_of_roots_of_unity :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℤ,
      orderOf (exp (2 * Real.pi * I * k / n)) = n / Int.gcd n k) ∧
    (∀ k : ℕ, k < 12 → (orderOf (exp (2 * Real.pi * I * (k : ℤ) / (12 : ℕ))) = 12 ↔
      k ∈ ({1, 5, 7, 11} : Finset ℕ))) ∧
    (orderOf (exp (2 * Real.pi * I * 14 / 35)) = 5 ∧
      orderOf (exp (-(2 * Real.pi * I * 6 / 8))) = 4) ∧
    ({z : ℂ | z ^ 18 = 1 ∧ z ^ 12 = 1}.ncard = 6) ∧
    ({z : ℂ | z ^ 18 = 1} = {z : ℂ | ∃ j < 18, z = exp (2 * Real.pi * I / 18) ^ j} ∧
      exp (2 * Real.pi * I / 18) ^ 3 = exp (2 * Real.pi * I / 6) ∧
      {z : ℂ | z ^ 18 = 1 ∧ z ^ 12 = 1} = {z : ℂ | ∃ j : ℕ, z = exp (2 * Real.pi * I / 6) ^ j} ∧
      {z : ℂ | z ^ 18 = 1 ∧ z ^ 12 = 1} = {z : ℂ | z ^ 6 = 1}) := by
  have h6 : {z : ℂ | z ^ 18 = 1 ∧ z ^ 12 = 1} = {z : ℂ | z ^ 6 = 1} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      change z ^ 6 = 1
      rwa [show 18 = 12 + 6 from rfl, pow_add, h2, one_mul] at h1
    · intro h
      change z ^ 6 = 1 at h
      exact ⟨by rw [show 18 = 6 * 3 from rfl, pow_mul, h, one_pow],
        by rw [show 12 = 6 * 2 from rfl, pow_mul, h, one_pow]⟩
  have roots : ∀ n : ℕ, n ≠ 0 → ∀ z : ℂ,
      z ^ n = 1 ↔ ∃ j < n, z = exp (2 * Real.pi * I / n) ^ j := by
    intro n hn z
    have hz := isPrimitiveRoot_exp n hn
    have : NeZero n := ⟨hn⟩
    constructor
    · intro h
      obtain ⟨j, hj, e⟩ := hz.eq_pow_of_pow_eq_one h
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, -, e⟩
      rw [e, pow_right_comm, hz.pow_eq_one, one_pow]
  refine ⟨fun n hn k => order_root n (by omega) k, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, h6⟩
  · intro k hk
    rw [order_root 12 (by norm_num) k, Int.gcd_natCast_natCast]
    revert k; decide
  · have := order_root 35 (by norm_num) 14
    norm_num at this ⊢
    exact this
  · have := order_root 8 (by norm_num) (-6)
    have e : -(2 * (Real.pi : ℂ) * I * 6 / 8) = 2 * Real.pi * I * ((-6 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) := by
      push_cast; ring
    rw [e, this]; decide
  · have hset : {z : ℂ | z ^ 18 = 1 ∧ z ^ 12 = 1} =
        (Polynomial.nthRootsFinset 6 (1 : ℂ) : Set ℂ) := by
      ext z
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num)]
      constructor
      · rintro ⟨h1, h2⟩
        rwa [show 18 = 12 + 6 from rfl, pow_add, h2, one_mul] at h1
      · intro h
        exact ⟨by rw [show 18 = 6 * 3 from rfl, pow_mul, h, one_pow],
          by rw [show 12 = 6 * 2 from rfl, pow_mul, h, one_pow]⟩
    rw [hset, Set.ncard_coe_finset]
    exact (isPrimitiveRoot_exp 6 (by norm_num)).card_nthRootsFinset
  · ext z
    exact roots 18 (by norm_num) z
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [h6]
    ext z
    refine (roots 6 (by norm_num) z).trans ⟨fun ⟨j, _, e⟩ => ⟨j, e⟩, fun ⟨j, e⟩ => ?_⟩
    refine (roots 6 (by norm_num) z).1 ?_
    have h1 : exp (2 * Real.pi * I / (6 : ℕ)) ^ 6 = 1 :=
      (isPrimitiveRoot_exp 6 (by norm_num)).pow_eq_one
    push_cast at h1
    rw [e, pow_right_comm, h1, one_pow]

/-! ### The elements of a given order among the powers -/

lemma order_zpow_eq_iff {G : Type*} [Group G] (g : G) (n d : ℕ) (hg : orderOf g = n)
    (hn : n ≠ 0) (hd : d ∣ n) (k : ℤ) :
    orderOf (g ^ k) = d ↔ ∃ r : ℤ, k = r * (n / d : ℕ) ∧ Int.gcd r d = 1 := by
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  have horder : orderOf (g ^ k) = n / Nat.gcd n k.natAbs := by
    rw [← hg, ← hfin.orderOf_pow]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, Int.natAbs_natCast]
    · rw [zpow_neg, orderOf_inv, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
  obtain ⟨c, hc⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; exact hn hc)
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; exact hn hc)
  have hnd : n / d = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
  rw [horder, hnd]
  constructor
  · intro h
    have hg' : Nat.gcd n k.natAbs = c := by
      have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left n k.natAbs)
      rw [h] at h2
      exact Nat.eq_of_mul_eq_mul_left hd0 (h2.trans hc)
    have hck : (c : ℤ) ∣ k := by
      rw [Int.natCast_dvd, ← hg']; exact Nat.gcd_dvd_right _ _
    obtain ⟨r, hr⟩ := hck
    refine ⟨r, by rw [hr, mul_comm], ?_⟩
    have hk : k.natAbs = c * r.natAbs := by rw [hr, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hk, hc, mul_comm d c, Nat.gcd_mul_left] at hg'
    have : Nat.gcd d r.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hc0 (hg'.trans (mul_one c).symm)
    rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]; exact this
  · rintro ⟨r, hr, h⟩
    have hk : k.natAbs = c * r.natAbs := by
      rw [hr, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] at h
    rw [hk, hc, mul_comm d c, Nat.gcd_mul_left, h, mul_one, Nat.mul_div_cancel_left _ hc0]

/-- x.grp.foundations.order-of-power.09.solution -/
theorem powers_of_given_order {G : Type*} [Group G] (g : G) (n : ℕ) (hg : orderOf g = n)
    (hn : n ≠ 0) :
    (∀ d : ℕ, d ∣ n → ∀ k : ℤ,
      (orderOf (g ^ k) = d ↔ ∃ r : ℤ, k = r * (n / d : ℕ) ∧ Int.gcd r d = 1)) ∧
    (∀ d : ℕ, d ∣ n →
      {k : ℕ | k < n ∧ orderOf (g ^ k) = d}.ncard =
        {r : ℕ | r < d ∧ Nat.gcd r d = 1}.ncard) ∧
    (∀ d : ℕ, 0 < d → ¬ d ∣ n →
      {k : ℕ | k < n ∧ orderOf (g ^ k) = d}.ncard = 0 ∧
        {r : ℕ | r < d ∧ Nat.gcd r d = 1}.ncard ≠ 0) ∧
    (n = 36 → {k : ℕ | k < 36 ∧ orderOf (g ^ k) = 9} = {4, 8, 16, 20, 28, 32} ∧
      orderOf (g ^ 12) = 3) := by
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  have key : ∀ d : ℕ, d ∣ n → ∀ k : ℕ,
      (orderOf (g ^ k) = d ↔ ∃ r : ℕ, k = r * (n / d) ∧ Nat.gcd r d = 1) := by
    intro d hd k
    have := order_zpow_eq_iff g n d hg hn hd (k : ℤ)
    rw [zpow_natCast] at this
    rw [this]
    constructor
    · rintro ⟨r, hr, h⟩
      have hc : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd)
        (Nat.pos_of_dvd_of_pos hd (by omega))
      have hr0 : 0 ≤ r := by
        by_contra hneg
        have : r * ((n / d : ℕ) : ℤ) < 0 :=
          mul_neg_of_neg_of_pos (by omega) (by exact_mod_cast hc)
        omega
      obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
      exact ⟨s, by exact_mod_cast hr, by simpa using h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, by exact_mod_cast hr, by simpa using h⟩
  refine ⟨fun d hd k => order_zpow_eq_iff g n d hg hn hd k, ?_, ?_, ?_⟩
  · intro d hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hc : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hd0
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    have himg : {k : ℕ | k < n ∧ orderOf (g ^ k) = d} =
        (fun r => r * (n / d)) '' {r : ℕ | r < d ∧ Nat.gcd r d = 1} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hk, h⟩
        obtain ⟨r, hr, hco⟩ := (key d hd k).1 h
        refine ⟨r, ⟨?_, hco⟩, hr.symm⟩
        rw [hr, ← hmul, Nat.mul_div_cancel_left _ hd0] at hk
        exact Nat.lt_of_mul_lt_mul_right hk
      · rintro ⟨r, ⟨hr, hco⟩, rfl⟩
        refine ⟨?_, (key d hd _).2 ⟨r, rfl, hco⟩⟩
        calc r * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hr hc
          _ = n := hmul
    rw [himg, Set.ncard_image_of_injective]
    intro a b h
    exact Nat.eq_of_mul_eq_mul_right hc h
  · intro d hd0 hd
    constructor
    · have : {k : ℕ | k < n ∧ orderOf (g ^ k) = d} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro k ⟨_, h⟩
        apply hd
        rw [← h, ← hg]
        exact orderOf_pow_dvd k
      rw [this, Set.ncard_empty]
    · have hd1 : d ≠ 1 := by
        rintro rfl; exact hd (one_dvd _)
      have hfinite : {r : ℕ | r < d ∧ Nat.gcd r d = 1}.Finite :=
        (Set.finite_lt_nat d).subset fun r hr => hr.1
      apply Set.ncard_ne_zero_of_mem (a := 1) _ hfinite
      exact ⟨by omega, Nat.gcd_one_left d⟩
  · intro h36
    subst h36
    have hpow : ∀ k : ℕ, orderOf (g ^ k) = 36 / Nat.gcd 36 k := fun k => by
      rw [hfin.orderOf_pow, hg]
    refine ⟨?_, by rw [hpow]; decide⟩
    have : {k : ℕ | k < 36 ∧ orderOf (g ^ k) = 9} =
        ((Finset.range 36).filter (fun k => 36 / Nat.gcd 36 k = 9) : Set ℕ) := by
      ext k; simp [hpow]
    have e : (Finset.range 36).filter (fun k => 36 / Nat.gcd 36 k = 9) =
        {4, 8, 16, 20, 28, 32} := by decide
    rw [this, e]; simp

/-! ### Commuting with a power -/

lemma comm_of_coprime_power {G : Type*} [Group G] (a b : G) (k : ℤ) (h0 : orderOf a ≠ 0)
    (h1 : Int.gcd (orderOf a) k = 1) (h : a ^ k * b = b * a ^ k) : a * b = b * a := by
  obtain ⟨m, hm⟩ := (mem_zpowers_pow_iff a k h0).2 h1
  have hc : Commute (a ^ k) b := h
  have := hc.zpow_left m
  change (a ^ k) ^ m = a at hm
  rw [hm] at this
  exact this

/-- x.grp.foundations.order-of-power.10.solution -/
theorem commute_of_commute_coprime_power :
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 5 → a ^ 3 * b = b * a ^ 3 → a * b = b * a) ∧
    (∀ (G : Type*) [Group G] (a b : G) (k : ℤ), orderOf a ≠ 0 → Int.gcd (orderOf a) k = 1 →
      a ^ k * b = b * a ^ k → a * b = b * a) ∧
    (let a : Perm (Fin 4) := finRotate 4;
     let b : Perm (Fin 4) := swap 1 3;
     orderOf a = 4 ∧ a ^ 2 * b = b * a ^ 2 ∧ a * b ≠ b * a ∧
     a ^ 2 = swap 0 2 * swap 1 3 ∧ a ^ 2 * b = swap 0 2 ∧ a * b = swap 0 1 * swap 2 3 ∧
     b * a = swap 0 3 * swap 1 2 ∧ Nat.gcd 4 2 = 2 ∧ a ∉ Subgroup.zpowers (a ^ 2)) := by
  refine ⟨?_, fun G _ a b k => comm_of_coprime_power a b k, ?_⟩
  · intro G _ a b ha h
    refine comm_of_coprime_power a b 3 (by omega) (by rw [ha]; decide) ?_
    exact_mod_cast h
  · intro a b
    have ha : orderOf a = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    refine ⟨ha, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro h
    have := (mem_zpowers_pow_iff a 2 (by omega)).1 (by exact_mod_cast h)
    rw [ha] at this
    exact absurd this (by decide)

/-! ### Elements of prime order -/

lemma exists_prime_order {G : Type*} [Group G] (g : G) (hg1 : g ≠ 1) (hfin : IsOfFinOrder g) :
    ∃ x : G, (orderOf x).Prime := by
  have h1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.1 h)
  have h0 := hfin.orderOf_pos
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd h1
  refine ⟨g ^ (orderOf g / q), ?_⟩
  rw [orderOf_pow_orderOf_div (by omega) hdvd]; exact hq

/-- x.grp.foundations.order-of-power.12.solution -/
theorem prime_order_elements (p : ℕ) (hp : p.Prime) :
    (∀ (G : Type*) [Group G] (g : G), orderOf g ≠ 0 →
      (¬ p ∣ orderOf g → orderOf (g ^ p) = orderOf g) ∧
      (p ∣ orderOf g → orderOf (g ^ p) = orderOf g / p)) ∧
    (∀ (G : Type*) [Group G] (g : G), 1 < orderOf g → p ∣ orderOf g →
      orderOf (g ^ (orderOf g / p)) = p) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Nontrivial G], ∃ x : G, (orderOf x).Prime) ∧
    (∀ (G : Type*) [Group G] (g : G), g ≠ 1 → IsOfFinOrder g → ∃ x : G, (orderOf x).Prime) ∧
    (Nontrivial (Multiplicative ℤ) ∧
      (∀ x : Multiplicative ℤ, x ≠ 1 → ¬ IsOfFinOrder x ∧ orderOf x = 0) ∧
      ∀ x : Multiplicative ℤ, ¬ (orderOf x).Prime) := by
  refine ⟨?_, ?_, ?_, fun G _ g => exists_prime_order g, inferInstance, ?_⟩
  · intro G _ g h0
    have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
    rw [hfin.orderOf_pow]
    constructor
    · intro h
      have : Nat.gcd (orderOf g) p = 1 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
      rw [this, Nat.div_one]
    · intro h
      rw [Nat.gcd_eq_right h]
  · intro G _ g h1 hdvd
    exact orderOf_pow_orderOf_div (by omega) hdvd
  · intro G _ _ _
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact exists_prime_order g hg (isOfFinOrder_of_finite g)
  · have inf : ∀ x : Multiplicative ℤ, x ≠ 1 → ¬ IsOfFinOrder x := by
      intro x hx hfin
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      have h' : (n : ℤ) * Multiplicative.toAdd x = 0 := by
        have := congrArg Multiplicative.toAdd h
        simpa using this
      apply hx
      rcases mul_eq_zero.1 h' with h | h
      · omega
      · exact Multiplicative.toAdd.injective (by simpa using h)
    refine ⟨fun x hx => ⟨inf x hx, orderOf_eq_zero (inf x hx)⟩, fun x hx => ?_⟩
    by_cases h : x = 1
    · rw [h, orderOf_one] at hx
      exact Nat.not_prime_one hx
    · exact inf x h (orderOf_pos_iff.1 hx.pos)

/-! ### The missing step in the proof that the order divides the order of the group -/

/-- x.grp.foundations.order-of-power.13.solution -/
theorem missing_step {G : Type*} [Group G] [Finite G] (g : G) :
    let C : G → Set G := fun x => Set.range (fun i : ℤ => g ^ i * x);
    (∀ x y : G, (C x ∩ C y).Nonempty → C x = C y) ∧
    (∀ x : G, x ∈ C x ∧ (C x).ncard = orderOf g) ∧
    orderOf g ∣ Nat.card G := by
  intro C
  have sub : ∀ x y : G, ∀ j : ℤ, y = g ^ j * x → C y ⊆ C x := by
    rintro x y j rfl z ⟨l, rfl⟩
    exact ⟨l + j, by simp only [zpow_add, mul_assoc]⟩
  refine ⟨?_, ?_, orderOf_dvd_natCard g⟩
  · rintro x y ⟨z, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have h : g ^ i * x = g ^ j * y := hi.trans hj.symm
    have hy : y = g ^ (-j + i) * x := by
      rw [zpow_add, mul_assoc, h, zpow_neg, inv_mul_cancel_left]
    have hx : x = g ^ (-i + j) * y := by
      rw [zpow_add, mul_assoc, ← h, zpow_neg, inv_mul_cancel_left]
    exact le_antisymm (sub y x _ hx) (sub x y _ hy)
  · intro x
    refine ⟨⟨0, by simp⟩, ?_⟩
    have : C x = (fun h => h * x) '' (Subgroup.zpowers g : Set G) := by
      ext z
      simp only [C, Set.mem_range, Set.mem_image, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨g ^ i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨h, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [this, Set.ncard_image_of_injective _ (mul_left_injective x), ← Nat.card_zpowers]
    rfl

/-! ### The wrong step about the order of a product -/

/-- x.grp.foundations.order-of-power.14.solution -/
theorem wrong_step_order_of_product :
    (let a : Perm (Fin 3) := swap 0 1;
     let b : Perm (Fin 3) := finRotate 3;
     orderOf a = 2 ∧ orderOf b = 3 ∧ Nat.Coprime 2 3 ∧ a * b = swap 1 2 ∧
     orderOf (a * b) = 2 ∧ IsOfFinOrder (a * b) ∧ ¬ 2 * 3 ∣ orderOf (a * b) ∧
     (a * b) ^ 2 = 1 ∧ a ^ 2 * b ^ 2 = b ^ 2 ∧ b ^ 2 = b⁻¹ ∧ a ^ 2 * b ^ 2 ≠ 1) ∧
    (∀ (G : Type*) [Group G] (a b z : G) (k : ℕ), z = a ^ k → z = (b⁻¹) ^ k →
      orderOf z ∣ orderOf a ∧ orderOf z ∣ orderOf b) ∧
    (∀ (G : Type*) [Group G] (a b : G), orderOf a ≠ 0 → orderOf b ≠ 0 →
      Nat.Coprime (orderOf a) (orderOf b) → Commute a b →
      orderOf (a * b) = orderOf a * orderOf b) ∧
    (∀ (G : Type*) [Group G] (a b : G) (k : ℕ), Commute a b → (a * b) ^ k = 1 →
      a ^ k * b ^ k = 1) ∧
    (∀ (G : Type*) [Group G] (a b : G) (k : ℕ), a ^ k * b ^ k = 1 →
      a ^ k = (b⁻¹) ^ k ∧ a ^ k ∈ Subgroup.zpowers a ∧ a ^ k ∈ Subgroup.zpowers b) ∧
    (∀ (G : Type*) [Group G] (b : G), orderOf b⁻¹ = orderOf b) ∧
    (∀ (G : Type*) [Group G] (a b z : G) (k : ℕ), Nat.Coprime (orderOf a) (orderOf b) →
      orderOf z ∣ orderOf a → orderOf z ∣ orderOf b → z = a ^ k → z = (b⁻¹) ^ k →
      orderOf z = 1 ∧ z = 1 ∧ a ^ k = 1 ∧ b ^ k = 1) ∧
    (∀ (G : Type*) [Group G] (a b : G) (k : ℕ), Nat.Coprime (orderOf a) (orderOf b) →
      a ^ k = 1 → b ^ k = 1 →
      orderOf a ∣ k ∧ orderOf b ∣ k ∧ orderOf a * orderOf b ∣ k) ∧
    (∀ m n q : ℕ, Nat.Coprime m n → n ∣ m * q → n ∣ q) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b →
      (a * b) ^ (orderOf a * orderOf b) =
        a ^ (orderOf a * orderOf b) * b ^ (orderOf a * orderOf b) ∧
      (a * b) ^ (orderOf a * orderOf b) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
    have hb : orderOf b = 3 := orderOf_eq_prime (by decide) (by decide)
    have hab : orderOf (a * b) = 2 := orderOf_eq_prime (by decide) (by decide)
    refine ⟨ha, hb, by decide, by decide, hab, isOfFinOrder_of_finite _, by rw [hab]; decide,
      by decide, by decide, by decide, by decide⟩
  · intro G _ a b z k h1 h2
    constructor
    · rw [h1]; exact orderOf_pow_dvd k
    · rw [h2, ← orderOf_inv b]; exact orderOf_pow_dvd k
  · intro G _ a b _ _ h hc
    exact hc.orderOf_mul_eq_mul_orderOf_of_coprime h
  · intro G _ a b k hc h
    rwa [← hc.mul_pow]
  · intro G _ a b k h
    have e : a ^ k = (b⁻¹) ^ k := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h
    refine ⟨e, Subgroup.npow_mem_zpowers a k, ?_⟩
    rw [e, inv_pow]
    exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers b k)
  · intro G _ b
    exact orderOf_inv b
  · intro G _ a b z k hco h1 h2 ha hb
    have o : orderOf z = 1 := Nat.eq_one_of_dvd_coprimes hco h1 h2
    have z1 : z = 1 := orderOf_eq_one_iff.1 o
    refine ⟨o, z1, ha ▸ z1, ?_⟩
    have := hb ▸ z1
    rwa [inv_pow, inv_eq_one] at this
  · intro G _ a b k hco ha hb
    have h1 := orderOf_dvd_of_pow_eq_one ha
    have h2 := orderOf_dvd_of_pow_eq_one hb
    exact ⟨h1, h2, hco.mul_dvd_of_dvd_of_dvd h1 h2⟩
  · intro m n q h hd
    exact h.symm.dvd_of_dvd_mul_left hd
  · intro G _ a b hc
    refine ⟨hc.mul_pow _, ?_⟩
    rw [hc.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]

end Arche.Lessons.Sol.L1.B25
