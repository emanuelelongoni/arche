import Mathlib
import Arche.Lessons.Sol.L1.B30
import Arche.Lessons.Sol.L1.B24
import Arche.Lessons.CertFour.AbFinite.ConverseLagrange

/-! Certificates for worked solutions of exercises on cosets and normal subgroups
(lane 1, batch 42). -/

namespace Arche.Lessons.Sol.L1.B42

open Subgroup Equiv
open scoped Pointwise

universe u

/-! ### Helpers -/

/-- A finite set closed under the operations, as a subgroup. -/
def mk {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (h : (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S)) : Subgroup G where
  carrier := S
  one_mem' := h.1
  mul_mem' ha hb := h.2.1 _ ha _ hb
  inv_mem' ha := h.2.2 _ ha

lemma coe_mk {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (h) :
    (mk S h : Set G) = S := rfl

lemma card_of_coe {G : Type*} [Group G] (K : Subgroup G) (S : Finset G)
    (h : (K : Set G) = S) : Nat.card K = S.card := by
  have : Nat.card K = Nat.card ((K : Set G)) := rfl
  rw [this, h, Nat.card_coe_set_eq, Set.ncard_coe_finset]

lemma zpowers_coe {G : Type*} [Group G] [DecidableEq G] (g : G) (S : Finset G) (n : ℕ)
    (h : (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S))
    (hg : g ∈ S) (hs : ∀ x ∈ S, ∃ k ∈ Finset.range n, g ^ k = x) :
    (zpowers g : Set G) = S := by
  have : zpowers g = mk S h := by
    refine le_antisymm (zpowers_le.mpr hg) (fun x hx => ?_)
    obtain ⟨k, _, rfl⟩ := hs x hx
    exact pow_mem (mem_zpowers g) k
  rw [this, coe_mk]

lemma closure_coe {G : Type*} [Group G] [DecidableEq G] (T : Set G) (S : Finset G)
    (h : (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S))
    (hT : ∀ t ∈ T, t ∈ S) (hs : ∀ x ∈ S, x ∈ closure T) :
    (closure T : Set G) = S := by
  have : closure T = mk S h := le_antisymm ((closure_le _).mpr hT) (fun x hx => hs x hx)
  rw [this, coe_mk]

/-- The product of two permuting subgroups is the join. -/
lemma coe_sup_of_permute {G : Type*} [Group G] (X Y : Subgroup G)
    (h : (X : Set G) * Y = Y * X) : ((X ⊔ Y : Subgroup G) : Set G) = X * Y := by
  let Z : Subgroup G :=
    { carrier := (X : Set G) * Y
      one_mem' := ⟨1, X.one_mem, 1, Y.one_mem, one_mul 1⟩
      mul_mem' := by
        intro a b ha hb
        have : (X : Set G) * Y * ((X : Set G) * Y) = X * Y := by
          rw [mul_assoc, ← mul_assoc (Y : Set G), ← h, mul_assoc (X : Set G), coe_mul_coe,
            ← mul_assoc, coe_mul_coe]
        rw [← this]
        exact Set.mul_mem_mul ha hb
      inv_mem' := by
        intro a ha
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp ha
        rw [h, mul_inv_rev]
        exact Set.mul_mem_mul (Y.inv_mem hy) (X.inv_mem hx) }
  have hZ : X ⊔ Y = Z := by
    refine le_antisymm (sup_le (fun x hx => ?_) (fun y hy => ?_)) (fun z hz => ?_)
    · exact ⟨x, hx, 1, Y.one_mem, mul_one x⟩
    · exact ⟨1, X.one_mem, y, hy, one_mul y⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp (show z ∈ (X : Set G) * Y from hz)
      exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)
  rw [hZ]; rfl

/-- The product formula for permuting subgroups. -/
lemma card_sup_of_permute {G : Type*} [Group G] (X Y : Subgroup G)
    (h : (X : Set G) * Y = Y * X) :
    Nat.card (X ⊔ Y : Subgroup G) * Nat.card (X ⊓ Y : Subgroup G) = Nat.card X * Nat.card Y := by
  have key : Y.relIndex (X ⊔ Y) = Y.relIndex X := by
    let f : X ⧸ Y.subgroupOf X → (X ⊔ Y : Subgroup G) ⧸ Y.subgroupOf (X ⊔ Y) :=
      Quotient.map' (inclusion le_sup_left) (fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact hab)
    have bij : Function.Bijective f := by
      constructor
      · intro a b
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        intro e
        have e' : (QuotientGroup.mk (inclusion le_sup_left a) :
            (X ⊔ Y : Subgroup G) ⧸ Y.subgroupOf (X ⊔ Y)) =
            QuotientGroup.mk (inclusion le_sup_left b) := e
        have m := QuotientGroup.eq.mp e'
        exact QuotientGroup.eq.mpr m
      · intro q
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
        have : (z : G) ∈ (X : Set G) * Y := by
          rw [← coe_sup_of_permute X Y h]; exact z.2
        obtain ⟨x, hx, y, hy, e⟩ := Set.mem_mul.mp this
        refine ⟨QuotientGroup.mk ⟨x, hx⟩, QuotientGroup.eq.mpr ?_⟩
        change x⁻¹ * (z : G) ∈ Y
        rw [← e, inv_mul_cancel_left]; exact hy
    exact (Nat.card_congr (Equiv.ofBijective f bij)).symm
  have a := relIndex_mul_relIndex ⊥ Y (X ⊔ Y) bot_le le_sup_right
  have b := relIndex_mul_relIndex ⊥ (X ⊓ Y) X bot_le inf_le_left
  rw [relIndex_bot_left, relIndex_bot_left, key] at a
  rw [relIndex_bot_left, relIndex_bot_left, inf_relIndex_left] at b
  rw [← a, ← b]; ring

lemma permute_normal {G : Type*} [Group G] (X N : Subgroup G) [N.Normal] :
    (X : Set G) * N = N * X := set_mul_normal_comm _ _

/-! ### lagrange.16 -/

/-- x.grp.cosets.lagrange.16.solution -/
theorem lagrange_16 (G : Type u) [Group G] [Finite G] :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) →
      ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ Nat.card G / p) ∧
    (Odd (Nat.card G) → ∀ H K : Subgroup G, H ≠ ⊤ → K ≠ ⊤ →
      (H : Set G) ∪ K ≠ Set.univ) := by
  have main : ∀ p : ℕ, p.Prime → (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) →
      ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H * p ≤ Nat.card G := by
    intro p _ hmin H hH
    have h1 : H.index ≠ 1 := fun e => hH (index_eq_one.mp e)
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
    have h2 : p ≤ H.index :=
      (hmin q hq (hqd.trans H.index_dvd_card)).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hqd)
    rw [← H.card_mul_index]
    exact Nat.mul_le_mul_left _ h2
  refine ⟨fun p hp _ hmin H hH => (Nat.le_div_iff_mul_le hp.pos).mpr (main p hp hmin H hH), ?_⟩
  intro hodd H K hH hK hu
  have h3 : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → 3 ≤ q := by
    intro q hq hd
    have h2 := hq.two_le
    have : q ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
    omega
  have a := main 3 Nat.prime_three h3 H hH
  have b := main 3 Nat.prime_three h3 K hK
  have c := Set.ncard_union_add_ncard_inter (H : Set G) K
  have d : 0 < ((H : Set G) ∩ K).ncard :=
    (Set.ncard_pos).mpr ⟨1, H.one_mem, K.one_mem⟩
  have e : (H : Set G).ncard = Nat.card H := Nat.card_coe_set_eq _
  have f : (K : Set G).ncard = Nat.card K := Nat.card_coe_set_eq _
  rw [hu, Set.ncard_univ] at c
  have : 0 < Nat.card G := Nat.card_pos
  omega

/-! ### lagrange.17 -/

/-- x.grp.cosets.lagrange.17.solution -/
theorem lagrange_17 :
    (∀ (G : Type u) [Group G] [Infinite G] (H : Subgroup G), Finite (G ⧸ H) → Infinite H) ∧
    (Infinite (Multiplicative ℚ) ∧
      Infinite (zpowers (Multiplicative.ofAdd (1 : ℚ))) ∧
      Function.Injective (fun j : ℕ => (QuotientGroup.mk (Multiplicative.ofAdd ((1 / 2 : ℚ) ^ (j + 1)))
        : Multiplicative ℚ ⧸ zpowers (Multiplicative.ofAdd (1 : ℚ)))) ∧
      Infinite (Multiplicative ℚ ⧸ zpowers (Multiplicative.ofAdd (1 : ℚ)))) ∧
    (Infinite ℝˣ ∧ ((zpowers (-1 : ℝˣ) : Subgroup ℝˣ) : Set ℝˣ) = {1, -1} ∧
      Nat.card (zpowers (-1 : ℝˣ)) = 2 ∧ zpowers (-1 : ℝˣ) ≠ ⊥) ∧
    ¬ (∀ (G : Type) [Group G] [Infinite G] (H : Subgroup G), Infinite H → Finite (G ⧸ H)) ∧
    ¬ (∀ (G : Type) [Group G] [Infinite G] (H : Subgroup G), H ≠ ⊥ → Infinite H) := by
  have a : ∀ (G : Type u) [Group G] [Infinite G] (H : Subgroup G), Finite (G ⧸ H) → Infinite H := by
    intro G _ _ H hq
    by_contra h
    rw [not_infinite_iff_finite] at h
    have : Finite G := Finite.of_equiv _ (groupEquivQuotientProdSubgroup (s := H)).symm
    exact not_finite G
  have hQ : Infinite (Multiplicative ℚ) := inferInstanceAs (Infinite ℚ)
  have hZ : Infinite (zpowers (Multiplicative.ofAdd (1 : ℚ))) := by
    refine Infinite.of_injective (fun n : ℤ =>
      (⟨Multiplicative.ofAdd (1 : ℚ) ^ n, n, rfl⟩ : zpowers (Multiplicative.ofAdd (1 : ℚ)))) ?_
    intro m n h
    have := congrArg (fun x => Multiplicative.toAdd x.1) h
    simpa using this
  have inj : Function.Injective (fun j : ℕ =>
      (QuotientGroup.mk (Multiplicative.ofAdd ((1 / 2 : ℚ) ^ (j + 1)))
        : Multiplicative ℚ ⧸ zpowers (Multiplicative.ofAdd (1 : ℚ)))) := by
    have key : ∀ i j : ℕ, i < j →
        (QuotientGroup.mk (Multiplicative.ofAdd ((1 / 2 : ℚ) ^ (j + 1)))
          : Multiplicative ℚ ⧸ zpowers (Multiplicative.ofAdd (1 : ℚ))) ≠
        QuotientGroup.mk (Multiplicative.ofAdd ((1 / 2 : ℚ) ^ (i + 1))) := by
      intro i j hij e
      rw [QuotientGroup.eq] at e
      obtain ⟨n, hn⟩ := mem_zpowers_iff.mp e
      have h := congrArg Multiplicative.toAdd hn
      simp only [toAdd_zpow, toAdd_mul, toAdd_inv, toAdd_ofAdd, zsmul_eq_mul, mul_one] at h
      have h1 : (1 / 2 : ℚ) ^ (j + 1) < (1 / 2) ^ (i + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have h2 : (0 : ℚ) < (1 / 2) ^ (j + 1) := by positivity
      have h3 : (1 / 2 : ℚ) ^ (i + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have h4 : (0 : ℚ) < n := by rw [h]; linarith
      have h5 : (n : ℚ) < 1 := by rw [h]; linarith
      have h4' : 0 < n := by exact_mod_cast h4
      have h5' : n < 1 := by exact_mod_cast h5
      omega
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.symm (key i j h)
    · exact h
    · exact absurd e (key j i h)
  have hR : Infinite ℝˣ := by
    refine Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℝ) + 1) (by positivity)) ?_
    intro m n h
    have := congrArg Units.val h
    simpa using this
  have hne : (-1 : ℝˣ) ≠ 1 := by
    intro h
    have := congrArg Units.val h
    norm_num at this
  have hset : ((zpowers (-1 : ℝˣ) : Subgroup ℝˣ) : Set ℝˣ) = {1, -1} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with h | h
      · left; exact h.neg_one_zpow
      · right
        obtain ⟨k, rfl⟩ := h
        show (-1 : ℝˣ) ^ (2 * k + 1) = -1
        rw [zpow_add, zpow_mul]; simp
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have hc : Nat.card (zpowers (-1 : ℝˣ)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by simp) hne
  have hbot : zpowers (-1 : ℝˣ) ≠ ⊥ := fun h => hne (zpowers_eq_bot.mp h)
  have hinf : Infinite (Multiplicative ℚ ⧸ zpowers (Multiplicative.ofAdd (1 : ℚ))) :=
    Infinite.of_injective _ inj
  refine ⟨a, ⟨hQ, hZ, inj, hinf⟩, ⟨hR, hset, hc, hbot⟩, ?_, ?_⟩
  · intro h
    have := h (Multiplicative ℚ) _ hZ
    exact not_finite (Multiplicative ℚ ⧸ zpowers (Multiplicative.ofAdd (1 : ℚ)))
  · intro h
    have := h ℝˣ _ hbot
    have : Finite (zpowers (-1 : ℝˣ)) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    exact not_finite (zpowers (-1 : ℝˣ))

/-! ### lagrange.18 -/

/-- Every group of order `n` (in this universe) has a subgroup of every order dividing `n`. -/
def Converse (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], Nat.card G = n → ∀ d, d ∣ n → ∃ H : Subgroup G, Nat.card H = d

lemma converse_of_primepowers (n : ℕ) (hn : n ≠ 0)
    (h : ∀ d, d ∣ n → d = n ∨ ∃ p k : ℕ, p.Prime ∧ d = p ^ k) : Converse.{u} n := by
  intro G _ hG d hd
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hn)
  rcases h d hd with rfl | ⟨p, k, hp, rfl⟩
  · exact ⟨⊤, by rw [card_top, hG]⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p (hG.symm ▸ hd)

lemma converse_primepow (p k : ℕ) (hp : p.Prime) : Converse.{u} (p ^ k) := by
  refine converse_of_primepowers _ (pow_ne_zero _ hp.ne_zero) (fun d hd => Or.inr ?_)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨p, j, hp, rfl⟩

lemma converse_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : Converse.{u} (p * q) := by
  refine converse_of_primepowers _ (mul_ne_zero hp.ne_zero hq.ne_zero) (fun d hd => ?_)
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime hp).mp ha with h1 | h1 <;>
    rcases (Nat.dvd_prime hq).mp hb with h2 | h2 <;> subst a b
  · exact Or.inr ⟨p, 0, hp, by simp⟩
  · exact Or.inr ⟨q, 1, hq, by simp⟩
  · exact Or.inr ⟨p, 1, hp, by simp⟩
  · exact Or.inl rfl

lemma s4_all : ∀ d, d ∣ 24 → ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = d := by
  intro d hd
  have hc : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have pp : ∀ p k : ℕ, p.Prime → p ^ k ∣ 24 → ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = p ^ k := by
    intro p k hp h
    have : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p (hc.symm ▸ h)
  have six : ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = 6 := by
    refine ⟨MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4), ?_⟩
    rw [Nat.card_eq_fintype_card]; decide
  have twelve : ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = 12 := by
    refine ⟨alternatingGroup (Fin 4), ?_⟩
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have mem : d ∈ Nat.divisors 24 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have e : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
  rw [e] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⊥, card_bot⟩
  · exact pp 2 1 Nat.prime_two (by norm_num)
  · simpa using pp 3 1 Nat.prime_three (by norm_num)
  · exact pp 2 2 Nat.prime_two (by norm_num)
  · exact six
  · exact pp 2 3 Nat.prime_two (by norm_num)
  · exact twelve
  · exact ⟨⊤, by rw [card_top, hc]⟩

abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

lemma sl_facts :
    Fintype.card SL23 = 24 ∧
    (Finset.univ.filter fun x : SL23 => x = 1).card = 1 ∧
    (Finset.univ.filter fun x : SL23 => x ^ 2 = 1 ∧ x ≠ 1) = {-1} ∧
    (Finset.univ.filter fun x : SL23 => x ^ 3 = 1 ∧ x ≠ 1).card = 8 ∧
    (Finset.univ.filter fun x : SL23 => x ^ 4 = 1 ∧ x ^ 2 ≠ 1).card = 6 ∧
    (Finset.univ.filter fun x : SL23 => x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1).card = 8 ∧
    (∀ x : SL23, x ^ 4 = 1 → x ^ 2 ≠ 1 → x ^ 2 = -1) ∧
    (∀ x : SL23, x ^ 3 = 1 → x ≠ 1 → (-x) ^ 6 = 1 ∧ (-x) ^ 2 ≠ 1 ∧ (-x) ^ 3 ≠ 1) ∧
    (({1, -1} : Finset SL23) ∪ (Finset.univ.filter fun x : SL23 => x ^ 3 = 1 ∧ x ≠ 1) ∪
      (Finset.univ.filter fun x : SL23 => x ^ 3 = 1 ∧ x ≠ 1).image (fun x => -x)).card = 18 := by
  decide +kernel

lemma sl_no12 (H : Subgroup SL23) : Nat.card H ≠ 12 := by
  intro h12
  obtain ⟨c24, _, _, _, c4, _, sq4, _, c18⟩ := sl_facts
  have hidx : H.index = 2 := by
    have := H.card_mul_index
    rw [h12, Nat.card_eq_fintype_card (α := SL23), c24] at this
    omega
  have sq : ∀ g : SL23, g ^ 2 ∈ H := fun g => by
    rw [pow_two]; exact (mul_mem_iff_of_index_two hidx).mpr Iff.rfl
  have neg : (-1 : SL23) ∈ H := by
    have : (Finset.univ.filter fun x : SL23 => x ^ 4 = 1 ∧ x ^ 2 ≠ 1).Nonempty :=
      Finset.card_pos.mp (by rw [c4]; norm_num)
    obtain ⟨x, hx⟩ := this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← sq4 x hx.1 hx.2]; exact sq x
  have three : ∀ x : SL23, x ^ 3 = 1 → x ∈ H := by
    intro x hx
    have : (x ^ 2) ^ 2 = x := by
      rw [← pow_mul, pow_succ, hx, one_mul]
    rw [← this]; exact sq _
  have sub : (({1, -1} : Finset SL23) ∪ (Finset.univ.filter fun x : SL23 => x ^ 3 = 1 ∧ x ≠ 1) ∪
      (Finset.univ.filter fun x : SL23 => x ^ 3 = 1 ∧ x ≠ 1).image (fun x => -x)) ⊆
      (H : Set SL23).toFinite.toFinset := by
    intro y hy
    rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image] at hy
    rcases hy with ((rfl | rfl) | hy) | ⟨x, hx, rfl⟩
    · exact H.one_mem
    · exact neg
    · exact three y hy.1
    · have := H.mul_mem neg (three x hx.1)
      rwa [neg_one_mul] at this
  have le := Finset.card_le_card sub
  rw [c18, ← Set.ncard_eq_toFinset_card _ (H : Set SL23).toFinite, ← Nat.card_coe_set_eq] at le
  change 18 ≤ Nat.card H at le
  omega

lemma small_orders : ∀ n ∈ List.range' 1 15, n ≠ 12 → Converse.{u} n := by
    intro n hn h12
    have dec : ∀ n ∈ List.range' 1 15, n ≠ 12 → ∀ d ∈ Nat.divisors n, d = n ∨
        d ∈ ([2 ^ 0, 2 ^ 1, 2 ^ 2, 2 ^ 3, 3 ^ 1, 3 ^ 2, 5 ^ 1, 7 ^ 1] : List ℕ) := by decide
    have h0 : n ≠ 0 := by
      rintro rfl; simp at hn
    refine converse_of_primepowers n h0 (fun d hd => ?_)
    rcases dec n hn h12 d (Nat.mem_divisors.mpr ⟨hd, h0⟩) with h | h
    · exact Or.inl h
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, 0, Nat.prime_two, rfl⟩
      · exact ⟨2, 1, Nat.prime_two, rfl⟩
      · exact ⟨2, 2, Nat.prime_two, rfl⟩
      · exact ⟨2, 3, Nat.prime_two, rfl⟩
      · exact ⟨3, 1, Nat.prime_three, rfl⟩
      · exact ⟨3, 2, Nat.prime_three, rfl⟩
      · exact ⟨5, 1, Nat.prime_five, rfl⟩
      · exact ⟨7, 1, by norm_num, rfl⟩
/-- x.grp.cosets.lagrange.18.solution -/
theorem lagrange_18 :
    -- (a) every n from 1 to 15 except 12 is a converse order, and 12 is not
    (∀ n ∈ List.range' 1 15, n ≠ 12 → Converse.{u} n) ∧
    ¬ Converse.{0} 12 ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ∀ K : Subgroup (alternatingGroup (Fin 4)), Nat.card K ≠ 6) ∧
    -- n = 15: every group is cyclic; the splits of 14 left open by counting
    (∀ (G : Type u) [Group G], Nat.card G = 15 → IsCyclic G) ∧
    (∀ a b : ℕ, a + b = 14 → 2 ∣ a → 4 ∣ b →
      (a = 2 ∧ b = 12) ∨ (a = 6 ∧ b = 8) ∨ (a = 10 ∧ b = 4) ∨ (a = 14 ∧ b = 0)) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 15 →
      (∃ x : G, orderOf x = 3) ∧ ∃ y : G, orderOf y = 5) ∧
    -- (b) the general arguments
    Converse.{u} 1 ∧
    (∀ p : ℕ, p.Prime → Converse.{u} p) ∧
    (∀ p : ℕ, p.Prime → Converse.{u} (p ^ 2)) ∧
    Converse.{u} 8 ∧
    (∀ p : ℕ, p.Prime → Odd p → Converse.{u} (2 * p)) ∧
    (∀ p k : ℕ, p.Prime → Converse.{u} (p ^ k)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Converse.{u} (p * q)) ∧
    (∀ (G : Type u) [CommGroup G] [Finite G] (d : ℕ), d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d) ∧
    (∀ n : ℕ, 0 < n → n < 12 → Converse.{0} n) ∧
    -- order 24
    (∀ (G : Type) [Group G] [IsCyclic G], Nat.card G = 24 → ∀ d, d ∣ 24 →
      ∃ H : Subgroup G, Nat.card H = d) ∧
    (∀ d, d ∣ 24 → ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = d) ∧
    ¬ Converse.{0} 24 ∧
    (Nat.card SL23 = 24 ∧ (∀ H : Subgroup SL23, Nat.card H ≠ 12) ∧
      (Finset.univ.filter fun x : SL23 => x = 1).card = 1 ∧
      (Finset.univ.filter fun x : SL23 => x ^ 2 = 1 ∧ x ≠ 1) = {-1} ∧
      (Finset.univ.filter fun x : SL23 => x ^ 3 = 1 ∧ x ≠ 1).card = 8 ∧
      (Finset.univ.filter fun x : SL23 => x ^ 4 = 1 ∧ x ^ 2 ≠ 1).card = 6 ∧
      (Finset.univ.filter fun x : SL23 => x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1).card = 8 ∧
      (∀ x : SL23, x ^ 4 = 1 → x ^ 2 ≠ 1 → x ^ 2 = -1)) := by
  have A4 := Arche.Lessons.Sol.L1.B30.converse_of_lagrange
  have not12 : ¬ Converse.{0} 12 := by
    intro h
    obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) A4.1 6 A4.2.1
    exact A4.2.2.1 H hH
  have cyc : ∀ (G : Type u) [Group G], Nat.card G = 15 → IsCyclic G := fun G _ h =>
    Arche.Lessons.Sol.L1.B24.mixed_sheet_24.1 15 (by simp) G h
  have c24 : Nat.card SL23 = 24 := by rw [Nat.card_eq_fintype_card]; exact sl_facts.1
  have small := small_orders.{u}
  refine ⟨small, not12, ⟨A4.1, A4.2.2.1⟩, cyc, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun p k hp => converse_primepow p k hp, fun p q hp hq _ => converse_semiprime p q hp hq,
    fun G _ _ d hd => Arche.Lessons.CertFour.AbFinite.ConverseLagrange.by_primes G d hd,
    ?_, ?_, s4_all, ?_, c24, sl_no12, ?_⟩
  · intro a b h ha hb; omega
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact ⟨exists_prime_orderOf_dvd_card' 3 (h ▸ by norm_num),
      exists_prime_orderOf_dvd_card' 5 (h ▸ by norm_num)⟩
  · exact small 1 (by simp) (by norm_num)
  · intro p hp
    have := converse_primepow.{u} p 1 hp
    rwa [pow_one] at this
  · exact fun p hp => converse_primepow p 2 hp
  · exact small 8 (by simp) (by norm_num)
  · exact fun p hp _ => converse_semiprime 2 p Nat.prime_two hp
  · intro n h0 h
    exact small_orders.{0} n (by rw [List.mem_range'_1]; omega) (by omega)
  · intro G _ _ h d hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have ho : orderOf g = 24 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, h]
    refine ⟨zpowers (g ^ (24 / d)), ?_⟩
    rw [Nat.card_zpowers, orderOf_pow_of_dvd, ho, Nat.div_div_self hd (by norm_num)]
    · exact (Nat.div_pos (Nat.le_of_dvd (by norm_num) hd)
        (Nat.pos_of_dvd_of_pos hd (by norm_num))).ne'
    · rw [ho]; exact Nat.div_dvd_of_dvd hd
  · intro h
    obtain ⟨H, hH⟩ := h SL23 c24 12 (by norm_num)
    exact sl_no12 H hH
  · obtain ⟨_, a, b, c, d, e, f, _⟩ := sl_facts
    exact ⟨a, b, c, d, e, f⟩

/-! ### normal-calculus: small groups -/

abbrev S4 := Perm (Fin 4)

def k1 : S4 := swap 0 1 * swap 2 3
def k2 : S4 := swap 0 2 * swap 1 3
def k3 : S4 := swap 0 3 * swap 1 2
def Vs : Finset S4 := {1, k1, k2, k3}
def V4 : Subgroup S4 := mk Vs (by decide)

lemma V4_coe : (V4 : Set S4) = Vs := rfl

instance V4_normal : V4.Normal := by
  have h : ∀ v ∈ Vs, ∀ g : S4, g * v * g⁻¹ ∈ Vs := by decide
  exact ⟨fun v hv g => h v hv g⟩

lemma A4_coe : (alternatingGroup (Fin 4) : Set S4) =
    (Finset.univ.filter fun σ : S4 => Perm.sign σ = 1 : Finset S4) := by
  ext σ; simp [Perm.mem_alternatingGroup]

lemma products {G : Type*} [Group G] [DecidableEq G] (H N : Subgroup G) [N.Normal]
    (S T U : Finset G) (i : ℕ) (hH : (H : Set G) = S) (hN : (N : Set G) = T)
    (hI : (S ∩ T).card = i) (hU : S * T = U) :
    Nat.card (H ⊓ N : Subgroup G) = i ∧ Nat.card (H ⊔ N : Subgroup G) = U.card ∧
      (H : Set G) * (N : Set G) = U := by
  have e : (H : Set G) * (N : Set G) = U := by rw [hH, hN, ← hU, Finset.coe_mul]
  refine ⟨?_, card_of_coe _ _ (by rw [mul_normal]; exact e), e⟩
  rw [card_of_coe (H ⊓ N) (S ∩ T) (by rw [coe_inf, hH, hN, Finset.coe_inter]), hI]

lemma V4_le_A4 : V4 ≤ alternatingGroup (Fin 4) := by
  have h : ∀ v ∈ Vs, Perm.sign v = 1 := by decide
  intro v hv
  exact Perm.mem_alternatingGroup.mpr (h v hv)

/-- x.grp.cosets.normal-calculus.01.solution -/
theorem normal_calculus_01 :
    (let H : Subgroup S4 := zpowers (swap 0 1 * swap 1 2)
     V4.Normal ∧ H ≤ alternatingGroup (Fin 4) ∧ V4 ≤ alternatingGroup (Fin 4) ∧
     Nat.card (H ⊓ V4 : Subgroup S4) = 1 ∧ Nat.card (H ⊔ V4 : Subgroup S4) = 12 ∧
     (H : Set S4) * (V4 : Set S4) = alternatingGroup (Fin 4)) ∧
    (let N : Subgroup (DihedralGroup 6) := zpowers (DihedralGroup.r 2)
     N.Normal ∧ ∃ H : Subgroup (DihedralGroup 6),
       (H : Set (DihedralGroup 6)) = {1, .r 3, .sr 0, .sr 3} ∧
       Nat.card (H ⊓ N : Subgroup _) = 1 ∧ Nat.card (H ⊔ N : Subgroup _) = 12 ∧
       (H : Set (DihedralGroup 6)) * (N : Set _) = Set.univ) ∧
    (let H : Subgroup S4 := zpowers (finRotate 4)
     (alternatingGroup (Fin 4)).Normal ∧
     Nat.card (H ⊓ alternatingGroup (Fin 4) : Subgroup S4) = 2 ∧
     Nat.card (H ⊔ alternatingGroup (Fin 4) : Subgroup S4) = 24 ∧
     (H : Set S4) * (alternatingGroup (Fin 4) : Set S4) = Set.univ) ∧
    (let H : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)
     Nat.card H = 6 ∧ Nat.card (H ⊓ V4 : Subgroup S4) = 1 ∧
     Nat.card (H ⊔ V4 : Subgroup S4) = 24 ∧ (H : Set S4) * (V4 : Set S4) = Set.univ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    have hH : (H : Set S4) = ({1, swap 0 1 * swap 1 2, (swap 0 1 * swap 1 2) ^ 2} : Finset S4) :=
      zpowers_coe _ _ 3 (by decide) (by decide) (by decide)
    obtain ⟨a, b, c⟩ := products H V4 _ Vs
      (Finset.univ.filter fun σ : S4 => Perm.sign σ = 1) 1 hH V4_coe (by decide)
      (by decide +kernel)
    have hle : H ≤ alternatingGroup (Fin 4) :=
      zpowers_le.mpr (Perm.mem_alternatingGroup.mpr (by decide))
    exact ⟨inferInstance, hle, V4_le_A4, a, b.trans (by decide), c.trans A4_coe.symm⟩
  · intro N
    have hN : (N : Set (DihedralGroup 6)) = ({1, .r 2, .r 4} : Finset (DihedralGroup 6)) :=
      zpowers_coe _ _ 3 (by decide) (by decide) (by decide)
    have nor : N.Normal := by
      have h : ∀ v ∈ ({1, .r 2, .r 4} : Finset (DihedralGroup 6)), ∀ g : DihedralGroup 6,
          g * v * g⁻¹ ∈ ({1, .r 2, .r 4} : Finset (DihedralGroup 6)) := by decide
      refine ⟨fun v hv g => ?_⟩
      have := h v (show v ∈ (({1, .r 2, .r 4} : Finset (DihedralGroup 6)) : Set _) from hN ▸ hv) g
      show g * v * g⁻¹ ∈ (N : Set (DihedralGroup 6))
      rw [hN]; exact this
    refine ⟨nor, mk {1, .r 3, .sr 0, .sr 3} (by decide), by rw [coe_mk]; simp, ?_⟩
    obtain ⟨a, b, c⟩ := products (mk ({1, .r 3, .sr 0, .sr 3} : Finset (DihedralGroup 6))
      (by decide)) N _ {1, .r 2, .r 4} Finset.univ 1 (coe_mk _ _) hN (by decide) (by decide)
    exact ⟨a, b.trans (by decide), c.trans (by simp)⟩
  · intro H
    have hH : (H : Set S4) = ({1, finRotate 4, finRotate 4 ^ 2, finRotate 4 ^ 3} : Finset S4) :=
      zpowers_coe _ _ 4 (by decide) (by decide) (by decide)
    obtain ⟨a, b, c⟩ := products H (alternatingGroup (Fin 4)) _ _ Finset.univ 2 hH A4_coe
      (by decide) (by decide +kernel)
    exact ⟨inferInstance, a, b.trans (by decide), c.trans (by simp)⟩
  · intro H
    have hH : (H : Set S4) = (Finset.univ.filter fun σ : S4 => σ 3 = 3 : Finset S4) := by
      rw [Finset.coe_filter_univ]; rfl
    obtain ⟨a, b, c⟩ := products H V4 _ Vs Finset.univ 1 hH V4_coe (by decide) (by decide +kernel)
    exact ⟨(card_of_coe _ _ hH).trans (by decide), a, b.trans (by decide), c.trans (by simp)⟩

/-! ### normal-calculus.02 -/

abbrev D4 := DihedralGroup 4

def Ks : Finset D4 := {1, .sr 0}
def Ls : Finset D4 := {1, .sr 2}
def Ns : Finset D4 := {1, .r 2, .sr 0, .sr 2}

/-- x.grp.cosets.normal-calculus.02.solution -/
theorem normal_calculus_02 :
    -- (a) false
    ¬ (∀ (G : Type) [Group G] (K N : Subgroup G), N.Normal → K ≤ N → (K.subgroupOf N).Normal →
        K.Normal) ∧
    -- (b) true
    (∀ (G : Type u) [Group G] (H N : Subgroup G), N.Normal → N ≤ H → (N.subgroupOf H).Normal) ∧
    -- (c) false
    ¬ (∀ (G : Type) [Group G] (H N : Subgroup G), N.Normal → (H ⊓ N).Normal) ∧
    -- (d) true
    (∀ (G : Type u) [Group G] (H N : Subgroup G), N.Normal → ((H ⊓ N).subgroupOf H).Normal) ∧
    -- (e) false
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G),
        (∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) ∧ L.Normal) →
        H.Normal ∨ K.Normal) ∧
    -- (f) false
    ¬ (∀ (G : Type) [Group G] (H N : Subgroup G), N.Normal → (H.subgroupOf (H ⊔ N)).Normal) ∧
    -- the witness for (a): ⟨s⟩ in {e, r², s, r²s} in D₄
    (∃ N : Subgroup (DihedralGroup 4),
      (N : Set (DihedralGroup 4)) = {1, .r 2, .sr 0, .sr 2} ∧ N.Normal ∧
      zpowers (.sr 0 : DihedralGroup 4) ≤ N ∧
      ((zpowers (.sr 0 : DihedralGroup 4)).subgroupOf N).Normal ∧
      ¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal) ∧
    -- the witness for (c): N = G = S₃, H = ⟨(12)⟩
    ((⊤ : Subgroup (Perm (Fin 3))).Normal ∧
      ¬ (zpowers (swap (0 : Fin 3) 1) ⊓ ⊤ : Subgroup (Perm (Fin 3))).Normal) ∧
    -- the witness for (e): ⟨s⟩⟨r²s⟩ in D₄
    (∃ L : Subgroup (DihedralGroup 4),
      (L : Set (DihedralGroup 4)) = {1, .r 2, .sr 0, .sr 2} ∧
      (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) *
        (zpowers (.sr 2 : DihedralGroup 4) : Set (DihedralGroup 4)) = L ∧ L.Normal ∧
      ¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal ∧
      ¬ (zpowers (.sr 2 : DihedralGroup 4)).Normal) ∧
    -- the witness for (f): H = ⟨(12)⟩, N = V₄ in S₄, ρ = (1324)
    (∃ V : Subgroup (Perm (Fin 4)),
      (V : Set (Perm (Fin 4))) =
        {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧ V.Normal ∧
      List.formPerm [(0 : Fin 4), 2, 1, 3] ∈ zpowers (swap (0 : Fin 4) 1) ⊔ V ∧
      List.formPerm [(0 : Fin 4), 2, 1, 3] * swap 0 1 *
        (List.formPerm [(0 : Fin 4), 2, 1, 3])⁻¹ = swap 2 3 ∧
      swap (2 : Fin 4) 3 ∉ zpowers (swap (0 : Fin 4) 1) ∧
      ¬ ((zpowers (swap (0 : Fin 4) 1)).subgroupOf (zpowers (swap (0 : Fin 4) 1) ⊔ V)).Normal) := by
  have nK : ¬ (mk Ks (by decide)).Normal := by
    intro h
    have : (DihedralGroup.r 1 * .sr 0 * (.r 1)⁻¹ : D4) ∈ Ks := h.conj_mem _ (show (.sr 0 : D4) ∈ Ks by decide) _
    exact absurd this (by decide)
  have nL : ¬ (mk Ls (by decide)).Normal := by
    intro h
    have : (DihedralGroup.r 1 * .sr 2 * (.r 1)⁻¹ : D4) ∈ Ls := h.conj_mem _ (show (.sr 2 : D4) ∈ Ls by decide) _
    exact absurd this (by decide)
  have nN : (mk Ns (by decide)).Normal := by
    have h : ∀ v ∈ Ns, ∀ g : D4, g * v * g⁻¹ ∈ Ns := by decide
    exact ⟨fun v hv g => h v hv g⟩
  have zK : (zpowers (.sr 0 : D4) : Set D4) = Ks :=
    zpowers_coe _ _ 2 (by decide) (by decide) (by decide)
  have zL : (zpowers (.sr 2 : D4) : Set D4) = Ls :=
    zpowers_coe _ _ 2 (by decide) (by decide) (by decide)
  have eK : zpowers (.sr 0 : D4) = mk Ks (by decide) := SetLike.coe_injective zK
  have eL : zpowers (.sr 2 : D4) = mk Ls (by decide) := SetLike.coe_injective zL
  have KN : mk Ks (by decide) ≤ mk Ns (by decide) := by
    intro x hx
    have : ∀ y ∈ Ks, y ∈ Ns := by decide
    exact this x hx
  have KnN : ((mk Ks (by decide)).subgroupOf (mk Ns (by decide))).Normal := by
    have c : ∀ a ∈ Ns, ∀ b ∈ Ns, a * b * a⁻¹ = b := by decide
    refine ⟨fun x hx g => ?_⟩
    rw [mem_subgroupOf] at hx ⊢
    have := c g.1 g.2 x.1 x.2
    change (g.1 * x.1 * g.1⁻¹) ∈ Ks
    rw [this]; exact hx
  have ncc : ¬ (zpowers (swap (0 : Fin 3) 1) ⊓ ⊤ : Subgroup (Perm (Fin 3))).Normal := by
    intro this
    rw [inf_top_eq] at this
    have m := this.conj_mem _ (mem_zpowers (swap (0 : Fin 3) 1)) (swap 1 2)
    have e : (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) =
        ({1, swap 0 1} : Finset (Perm (Fin 3))) :=
      zpowers_coe _ _ 2 (by decide) (by decide) (by decide)
    rw [← SetLike.mem_coe, e, Finset.mem_coe] at m
    exact absurd m (by decide)
  have prodKL : (mk Ks (by decide) : Set D4) * (mk Ls (by decide) : Set D4)
      = (mk Ns (by decide) : Set D4) := by
    rw [coe_mk, coe_mk, coe_mk, ← Finset.coe_mul]
    exact congrArg _ (by decide)
  have e2 : (zpowers (swap (0 : Fin 4) 1) : Set S4) = ({1, swap 0 1} : Finset S4) :=
    zpowers_coe _ _ 2 (by decide) (by decide) (by decide)
  have ρmem : List.formPerm [(0 : Fin 4), 2, 1, 3] ∈ zpowers (swap (0 : Fin 4) 1) ⊔ V4 := by
    rw [← SetLike.mem_coe, mul_normal, e2, V4_coe, ← Finset.coe_mul, Finset.mem_coe]
    decide
  have conj : List.formPerm [(0 : Fin 4), 2, 1, 3] * swap 0 1 *
      (List.formPerm [(0 : Fin 4), 2, 1, 3])⁻¹ = swap 2 3 := by decide
  have n23 : swap (2 : Fin 4) 3 ∉ zpowers (swap (0 : Fin 4) 1) := by
    rw [← SetLike.mem_coe, e2, Finset.mem_coe]; decide
  have nf : ¬ ((zpowers (swap (0 : Fin 4) 1)).subgroupOf
      (zpowers (swap (0 : Fin 4) 1) ⊔ V4)).Normal := by
    intro nor
    have m := nor.conj_mem ⟨swap 0 1, Subgroup.mem_sup_left (mem_zpowers _)⟩
      (mem_subgroupOf.mpr (mem_zpowers _)) ⟨_, ρmem⟩
    rw [mem_subgroupOf] at m
    change List.formPerm [(0 : Fin 4), 2, 1, 3] * swap 0 1 *
      (List.formPerm [(0 : Fin 4), 2, 1, 3])⁻¹ ∈ zpowers (swap (0 : Fin 4) 1) at m
    rw [conj] at m
    exact n23 m
  have V4set : (V4 : Set S4) =
      {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} := by
    rw [V4_coe]; simp [Vs, k1, k2, k3]
  refine ⟨?_, fun G _ H N _ _ => inferInstance, ?_, fun G _ H N _ => ?_, ?_, ?_,
    ⟨mk Ns (by decide), by rw [coe_mk]; simp [Ns], nN, by rw [eK]; exact KN,
      by rw [eK]; exact KnN, by rw [eK]; exact nK⟩,
    ⟨inferInstance, ncc⟩,
    ⟨mk Ns (by decide), by rw [coe_mk]; simp [Ns], by rw [eK, eL]; exact prodKL, nN,
      by rw [eK]; exact nK, by rw [eL]; exact nL⟩,
    ⟨V4, V4set, inferInstance, ρmem, conj, n23, nf⟩⟩
  · intro h
    exact nK (h D4 (mk Ks (by decide)) (mk Ns (by decide)) nN KN KnN)
  · intro h
    exact ncc (h (Perm (Fin 3)) (zpowers (swap 0 1)) ⊤ inferInstance)
  · rw [inf_subgroupOf_left]; infer_instance
  · intro h
    exact (h D4 (mk Ks (by decide)) (mk Ls (by decide))
      ⟨mk Ns (by decide), prodKL.symm, nN⟩).elim nK nL
  · intro h
    exact nf (h S4 (zpowers (swap 0 1)) V4 inferInstance)

/-! ### normal-calculus.03 -/

abbrev D6 := DihedralGroup 6

def L3 : Fin 7 → Finset D6 :=
  ![{1}, {1, .r 3}, {1, .r 2, .r 4}, {1, .r 1, .r 2, .r 3, .r 4, .r 5},
    {1, .r 2, .r 4, .sr 0, .sr 2, .sr 4}, {1, .r 2, .r 4, .sr 1, .sr 3, .sr 5}, Finset.univ]

def G3 (i : Fin 7) : Subgroup D6 :=
  mk (L3 i) (by revert i; decide)

/-- x.grp.cosets.normal-calculus.03.solution -/
theorem normal_calculus_03 :
    let r : D6 := .r 1
    let s : D6 := .sr 0
    let A := zpowers (r ^ 3)
    let B := zpowers (r ^ 2)
    let R := zpowers r
    let P := closure {r ^ 2, s}
    let P' := closure {r ^ 2, r * s}
    let L : Fin 7 → Subgroup D6 := ![⊥, A, B, R, P, P', ⊤]
    -- (a) orders and all inclusions
    (∀ i, Nat.card (L i) = ![1, 2, 3, 6, 6, 6, 12] i) ∧
    (∀ i j, L i ≤ L j ↔ i = j ∨ i = 0 ∨ j = 6 ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ (j = 3 ∨ j = 4 ∨ j = 5))) ∧
    (∀ i, (L i).Normal) ∧
    -- (b)
    (A ⊓ P = ⊥ ∧ (B : Set D6) * ((A ⊓ P : Subgroup D6) : Set D6) = B ∧
      (B : Set D6) * (A : Set D6) = R ∧ R ⊓ P = B ∧
      (((B : Set D6) * (A : Set D6)) ∩ (P : Set D6)) = B) ∧
    -- (c) with X = R, Y = P, W = P'
    ((P : Set D6) * (P' : Set D6) = Set.univ ∧ R ⊓ (P ⊔ P') = R ∧ R ⊓ P = B ∧ R ⊓ P' = B ∧
      (R ⊓ P) ⊔ (R ⊓ P') = B ∧ B ≠ R ∧ R ⊓ (P ⊔ P') ≠ (R ⊓ P) ⊔ (R ⊓ P')) ∧
    -- the lattice of normal subgroups is modular
    (∀ N M K : Subgroup D6, N.Normal → M.Normal → N ≤ K → N ⊔ (M ⊓ K) = (N ⊔ M) ⊓ K) := by
  intro r s A B R P P' L
  have eL : ∀ i, L i = G3 i := by
    have e0 : (⊥ : Subgroup D6) = G3 0 := by
      apply SetLike.coe_injective; rw [coe_bot]; exact (Finset.coe_singleton _).symm
    have e1 : A = G3 1 := SetLike.coe_injective
      (zpowers_coe _ _ 2 (by decide) (by decide) (by decide))
    have e2 : B = G3 2 := SetLike.coe_injective
      (zpowers_coe _ _ 3 (by decide) (by decide) (by decide))
    have e3 : R = G3 3 := SetLike.coe_injective
      (zpowers_coe _ _ 6 (by decide) (by decide) (by decide))
    have gen : ∀ (t : D6) (i : Fin 7), r ^ 2 ∈ L3 i → t ∈ L3 i →
        (∀ x ∈ L3 i, ∃ a ∈ Finset.range 3, x = (r ^ 2) ^ a ∨ x = (r ^ 2) ^ a * t) →
        closure {r ^ 2, t} = G3 i := by
      intro t i h1 h2 h3
      apply le_antisymm
      · rw [closure_le]
        rintro x (rfl | rfl)
        · exact h1
        · exact h2
      · intro x hx
        have m1 : r ^ 2 ∈ closure {r ^ 2, t} := subset_closure (Set.mem_insert _ _)
        have m2 : t ∈ closure {r ^ 2, t} := subset_closure (Set.mem_insert_of_mem _ rfl)
        obtain ⟨a, _, rfl | rfl⟩ := h3 x hx
        · exact pow_mem m1 a
        · exact mul_mem (pow_mem m1 a) m2
    have e4 : P = G3 4 := gen s 4 (by decide) (by decide) (by decide)
    have e5 : P' = G3 5 := gen (r * s) 5 (by decide) (by decide) (by decide)
    have e6 : (⊤ : Subgroup D6) = G3 6 := by
      apply SetLike.coe_injective; rw [coe_top]; exact Finset.coe_univ.symm
    intro i
    fin_cases i
    exacts [e0, e1, e2, e3, e4, e5, e6]
  have eA : A = G3 1 := eL 1
  have eB : B = G3 2 := eL 2
  have eR : R = G3 3 := eL 3
  have eP : P = G3 4 := eL 4
  have eP' : P' = G3 5 := eL 5
  have le3 : ∀ i j, G3 i ≤ G3 j ↔ L3 i ⊆ L3 j := fun i j => by
    rw [← SetLike.coe_subset_coe]; exact Finset.coe_subset
  have nor : ∀ i, (G3 i).Normal := fun i => by
    have h : ∀ i, ∀ v ∈ L3 i, ∀ g : D6, g * v * g⁻¹ ∈ L3 i := by decide
    exact ⟨fun v hv g => h i v hv g⟩
  have inf : ∀ i j k, L3 i ∩ L3 j = L3 k → G3 i ⊓ G3 j = G3 k := fun i j k h => by
    apply SetLike.coe_injective
    rw [coe_inf]
    change (L3 i : Set D6) ∩ L3 j = L3 k
    rw [← Finset.coe_inter, h]
  have mul : ∀ i j (U : Finset D6), L3 i * L3 j = U → (G3 i : Set D6) * (G3 j : Set D6) = U :=
    fun i j U h => by
      change (L3 i : Set D6) * L3 j = U
      rw [← Finset.coe_mul, h]
  have AP : A ⊓ P = G3 0 := by rw [eA, eP]; exact inf 1 4 0 (by decide)
  have G0 : G3 0 = ⊥ := (eL 0).symm
  have BA : (B : Set D6) * (A : Set D6) = R := by
    rw [eA, eB, eR]; exact mul 2 1 (L3 3) (by decide)
  have RP : R ⊓ P = B := by rw [eR, eP, eB]; exact inf 3 4 2 (by decide)
  have RP' : R ⊓ P' = B := by rw [eR, eP', eB]; exact inf 3 5 2 (by decide)
  have PP : (P : Set D6) * (P' : Set D6) = Set.univ := by
    rw [eP, eP', mul 4 5 Finset.univ (by decide +kernel), Finset.coe_univ]
  have PPj : P ⊔ P' = ⊤ := by
    have : P.Normal := eP ▸ nor 4
    have : P'.Normal := eP' ▸ nor 5
    apply SetLike.coe_injective
    rw [mul_normal, PP, coe_top]
  have BR : B ≠ R := by
    rw [eB, eR]
    intro h
    have := (le3 3 2).mp h.ge
    exact absurd this (by decide)
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, BA, RP, ?_⟩, ⟨PP, ?_, RP, RP', ?_, BR, ?_⟩, ?_⟩
  · intro i
    rw [eL i, card_of_coe (G3 i) (L3 i) rfl]
    revert i; decide
  · intro i j
    rw [eL i, eL j, le3]
    revert i j; decide
  · intro i; rw [eL i]; exact nor i
  · rw [AP, G0]
  · rw [AP, G0, coe_bot, Set.singleton_one, mul_one]
  · rw [BA, ← coe_inf, RP]
  · rw [PPj, inf_top_eq]
  · rw [RP, RP', sup_idem]
  · rw [PPj, inf_top_eq, RP, RP', sup_idem]; exact BR.symm
  · intro N M K hN _ h
    apply SetLike.coe_injective
    rw [normal_mul N (M ⊓ K), coe_inf (N ⊔ M), normal_mul N M]
    exact mul_inf_assoc N M K h

/-! ### normal-calculus.04: normal subgroups of S4 -/

def As : Finset S4 := Finset.univ.filter fun σ => Perm.sign σ = 1
def conjs (x : S4) : Finset S4 := Finset.univ.image fun g => g * x * g⁻¹
def both (x : S4) : Finset S4 := conjs x ∪ conjs x⁻¹
def gen (C : Finset S4) : Finset S4 := insert 1 (C ∪ C * C)

lemma gen_V : ∀ x ∈ Vs, x ≠ 1 → Vs ⊆ gen (both x) := by decide +kernel
lemma gen_A : ∀ x ∈ As, x ∉ Vs → As ⊆ gen (both x) := by decide +kernel
lemma gen_odd : ∀ x : S4, x ∉ As → As ⊆ gen (both x) := by decide +kernel
lemma odd_mul : ∀ x y : S4, x ∉ As → y ∉ As → y * x⁻¹ ∈ As := by decide +kernel

section
attribute [local irreducible] conjs both gen As Vs

lemma gen_sub (N : Subgroup S4) (x : S4) (h : ∀ g : S4, g * x * g⁻¹ ∈ N) :
    ∀ y ∈ gen (both x), y ∈ N := by
  have c : ∀ y ∈ both x, y ∈ N := by
    intro y hy
    unfold both conjs at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
      exact h g
    · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
      have := N.inv_mem (h g)
      simpa [mul_assoc] using this
  intro y hy
  unfold gen at hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact N.one_mem
  rcases Finset.mem_union.mp hy with hy | hy
  · exact c y hy
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hy
    exact N.mul_mem (c a ha) (c b hb)

lemma normals_S4 (N : Subgroup S4) [hN : N.Normal] :
    N = ⊥ ∨ N = V4 ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤ := by
  have C : ∀ x ∈ N, ∀ y ∈ gen (both x), y ∈ N := fun x hx =>
    gen_sub N x (fun g => hN.conj_mem x hx g)
  have inA : ∀ y, y ∈ alternatingGroup (Fin 4) ↔ y ∈ As := fun y => by
    unfold As; simp [Perm.mem_alternatingGroup]
  by_cases h1 : ∀ x ∈ N, x ∈ As
  · by_cases h2 : ∀ x ∈ N, x ∈ Vs
    · by_cases h3 : ∀ x ∈ N, x = 1
      · exact Or.inl ((eq_bot_iff_forall N).mpr h3)
      · push Not at h3
        obtain ⟨x, hx, ne⟩ := h3
        exact Or.inr (Or.inl (le_antisymm h2 (fun y hy => C x hx y (gen_V x (h2 x hx) ne hy))))
    · push Not at h2
      obtain ⟨x, hx, nv⟩ := h2
      refine Or.inr (Or.inr (Or.inl (le_antisymm (fun y hy => (inA y).mpr (h1 y hy))
        (fun y hy => C x hx y (gen_A x (h1 x hx) nv ((inA y).mp hy))))))
  · push Not at h1
    obtain ⟨x, hx, odd⟩ := h1
    refine Or.inr (Or.inr (Or.inr ((eq_top_iff' N).mpr (fun y => ?_))))
    by_cases hy : y ∈ As
    · exact C x hx y (gen_odd x odd hy)
    · have m := C x hx _ (gen_odd x odd (odd_mul x y odd hy))
      simpa using N.mul_mem m hx

def gen4 (x : S4) : Finset S4 :=
  gen (As.image (fun g => g * x * g⁻¹) ∪ As.image (fun g => g * x⁻¹ * g⁻¹))
lemma gen4_V : ∀ x ∈ Vs, x ≠ 1 → ∀ y ∈ Vs, y = 1 ∨ ∃ g ∈ As, y = g * x * g⁻¹ := by
  unfold Vs As; decide +kernel
lemma gen4_A : ∀ x ∈ As, x ∉ Vs → ∀ y ∈ As, y ∈ gen4 x := by
  unfold gen4 gen As Vs; decide +kernel

attribute [local irreducible] gen4

/-- The normal subgroups of A4, seen inside S4. -/
lemma normals_A4 (K : Subgroup S4) (hK : K ≤ alternatingGroup (Fin 4))
    (hc : ∀ x ∈ K, ∀ g ∈ As, g * x * g⁻¹ ∈ K) :
    K = ⊥ ∨ K = V4 ∨ K = alternatingGroup (Fin 4) := by
  have inA : ∀ y, y ∈ alternatingGroup (Fin 4) ↔ y ∈ As := fun y => by
    unfold As; simp [Perm.mem_alternatingGroup]
  by_cases h2 : ∀ x ∈ K, x ∈ Vs
  · by_cases h3 : ∀ x ∈ K, x = 1
    · exact Or.inl ((eq_bot_iff_forall K).mpr h3)
    · push Not at h3
      obtain ⟨x, hx, ne⟩ := h3
      refine Or.inr (Or.inl (le_antisymm h2 (fun y hy => ?_)))
      rcases gen4_V x (h2 x hx) ne y hy with rfl | ⟨g, hg, rfl⟩
      · exact K.one_mem
      · exact hc x hx g hg
  · push Not at h2
    obtain ⟨x, hx, nv⟩ := h2
    refine Or.inr (Or.inr (le_antisymm hK (fun y hy => ?_)))
    have m := gen4_A x ((inA x).mp (hK hx)) nv y ((inA y).mp hy)
    unfold gen4 gen at m
    have c : ∀ z ∈ As.image (fun g => g * x * g⁻¹) ∪ As.image (fun g => g * x⁻¹ * g⁻¹), z ∈ K := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
        exact hc x hx g hg
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
        have := K.inv_mem (hc x hx g hg)
        simpa [mul_assoc] using this
    rcases Finset.mem_insert.mp m with rfl | m
    · exact K.one_mem
    rcases Finset.mem_union.mp m with m | m
    · exact c y m
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp m
      exact K.mul_mem (c a ha) (c b hb)

end

lemma Z2 (k : S4) (hk : k * k = 1) : (zpowers k : Set S4) = ({1, k} : Finset S4) := by
  refine zpowers_coe k _ 2 ⟨by simp, ?_, ?_⟩ (by simp) ?_
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hk]
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left hk)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp, pow_zero _⟩
    · exact ⟨1, by simp, pow_one _⟩

lemma Z2_facts : ∀ k ∈ Vs, k ≠ 1 → k * k = 1 ∧ (∃ g : S4, g * k * g⁻¹ ∉ ({1, k} : Finset S4)) ∧
    (∀ v ∈ Vs, ∀ a ∈ ({1, k} : Finset S4), v * a * v⁻¹ ∈ ({1, k} : Finset S4)) := by decide +kernel

lemma order_two_in_V (k : S4) (hk : k ∈ Vs) (ne : k ≠ 1) :
    zpowers k ≤ V4 ∧ ((zpowers k).subgroupOf V4).Normal ∧ ¬ (zpowers k).Normal := by
  obtain ⟨sq, ⟨g, hg⟩, nv⟩ := Z2_facts k hk ne
  have e := Z2 k sq
  have mem : ∀ x, x ∈ zpowers k ↔ x ∈ ({1, k} : Finset S4) := fun x => by
    rw [← SetLike.mem_coe, e, Finset.mem_coe]
  refine ⟨zpowers_le.mpr (show k ∈ Vs from hk), ⟨fun x hx v => ?_⟩, fun h => ?_⟩
  · rw [mem_subgroupOf] at hx ⊢
    exact (mem _).mpr (nv v.1 v.2 x.1 ((mem _).mp hx))
  · exact hg ((mem _).mp (h.conj_mem k (mem_zpowers k) g))

/-- x.grp.cosets.normal-calculus.04.solution -/
theorem normal_calculus_04 :
    (Vs = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
      (V4 : Set S4) = Vs) ∧
    -- (a)
    (let K : Subgroup S4 := zpowers (swap 0 1 * swap 2 3)
     (∀ a b : V4, a * b = b * a) ∧ V4.Normal ∧ K ≤ V4 ∧ (K.subgroupOf V4).Normal ∧
     swap 0 2 * (swap 0 1 * swap 2 3) * (swap (0 : Fin 4) 2)⁻¹ = swap 0 3 * swap 1 2 ∧
     (swap 0 3 * swap 1 2 : S4) ∉ K ∧ ¬ K.Normal) ∧
    -- (b)
    (∀ K' : Subgroup S4,
      (∃ N : Subgroup S4, N.Normal ∧ K' ≤ N ∧ (K'.subgroupOf N).Normal ∧ ¬ K'.Normal) ↔
      K' = zpowers (swap 0 1 * swap 2 3) ∨ K' = zpowers (swap 0 2 * swap 1 3) ∨
        K' = zpowers (swap 0 3 * swap 1 2)) := by
  have m1 : k1 ∈ Vs ∧ k1 ≠ 1 := by decide
  have m2 : k2 ∈ Vs ∧ k2 ≠ 1 := by decide
  have m3 : k3 ∈ Vs ∧ k3 ≠ 1 := by decide
  have O := order_two_in_V k1 m1.1 m1.2
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro K
    have comm : ∀ a ∈ Vs, ∀ b ∈ Vs, a * b = b * a := by decide
    refine ⟨fun a b => Subtype.ext (comm a.1 a.2 b.1 b.2), inferInstance, O.1, O.2.1, by decide,
      ?_, O.2.2⟩
    have e : (K : Set S4) = ({1, k1} : Finset S4) := Z2 k1 (by decide)
    rw [← SetLike.mem_coe, e, Finset.mem_coe]
    decide
  · intro K'
    constructor
    · rintro ⟨N, hN, hle, hnK, hnot⟩
      have conj : ∀ x ∈ K', ∀ g ∈ N, g * x * g⁻¹ ∈ K' := fun x hx g hg =>
        mem_subgroupOf.mp (hnK.conj_mem ⟨x, hle hx⟩ (mem_subgroupOf.mpr hx) ⟨g, hg⟩)
      rcases normals_S4 N with rfl | rfl | rfl | rfl
      · rw [le_bot_iff] at hle
        exact absurd (hle ▸ (inferInstance : (⊥ : Subgroup S4).Normal)) hnot
      · have : ∃ x ∈ K', x ≠ 1 := by
          by_contra h
          push Not at h
          have e : K' = ⊥ := (eq_bot_iff_forall K').mpr h
          exact hnot (e ▸ inferInstance)
        obtain ⟨x, hx, ne⟩ := this
        have xV : x ∈ Vs := hle hx
        have e : K' = zpowers x := by
          refine le_antisymm (fun y hy => ?_) (zpowers_le.mpr hx)
          by_contra ny
          have yV : y ∈ Vs := hle hy
          have y1 : y ≠ 1 := fun h => ny (h ▸ one_mem _)
          have yx : y ≠ x := fun h => ny (h ▸ mem_zpowers _)
          have three : ∀ x ∈ Vs, ∀ y ∈ Vs, x ≠ 1 → y ≠ 1 → y ≠ x →
              ∀ z ∈ Vs, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by decide
          have : K' = V4 := by
            refine le_antisymm hle (fun z hz => ?_)
            rcases three x xV y yV ne y1 yx z hz with rfl | rfl | rfl | rfl
            exacts [one_mem _, hx, hy, mul_mem hx hy]
          exact hnot (this ▸ inferInstance)
        have : ∀ x ∈ Vs, x ≠ 1 → x = k1 ∨ x = k2 ∨ x = k3 := by decide
        rcases this x xV ne with rfl | rfl | rfl
        exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e)]
      · have c : ∀ x ∈ K', ∀ g ∈ As, g * x * g⁻¹ ∈ K' := fun x hx g hg =>
          conj x hx g (by unfold As at hg; exact Perm.mem_alternatingGroup.mpr (Finset.mem_filter.mp hg).2)
        rcases normals_A4 K' hle c with rfl | rfl | rfl
        · exact absurd (inferInstance : (⊥ : Subgroup S4).Normal) hnot
        · exact absurd V4_normal hnot
        · exact absurd (inferInstance : (alternatingGroup (Fin 4)).Normal) hnot
      · exact absurd ⟨fun x hx g => conj x hx g (mem_top _)⟩ hnot
    · rintro (rfl | rfl | rfl)
      · exact ⟨V4, inferInstance, O⟩
      · exact ⟨V4, inferInstance, order_two_in_V k2 m2.1 m2.2⟩
      · exact ⟨V4, inferInstance, order_two_in_V k3 m3.1 m3.2⟩

/-! ### normal-calculus.05 -/

/-- x.grp.cosets.normal-calculus.05.solution -/
theorem normal_calculus_05 :
    -- steps (2), (3), (4) hold in every group, and (6) follows from (5)
    (∀ (G : Type u) [Group G] (N K : Subgroup G), N.Normal → K ≤ N → (K.subgroupOf N).Normal →
      ∀ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ N ∧ orderOf (g * k * g⁻¹) = orderOf k ∧
        (∀ y ∈ N, y * k * y⁻¹ ∈ K)) ∧
    -- step (5) fails in D4
    (let s : DihedralGroup 4 := .sr 0
     let r : DihedralGroup 4 := .r 1
     ∃ N K : Subgroup (DihedralGroup 4),
      (N : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} ∧ (K : Set (DihedralGroup 4)) = {1, s} ∧
      N.Normal ∧ K ≤ N ∧ (K.subgroupOf N).Normal ∧ (∀ a b : N, a * b = b * a) ∧
      (∀ y ∈ N, y * s * y⁻¹ = s) ∧ r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∈ N ∧
      (¬ ∃ y ∈ N, y * s * y⁻¹ = r ^ 2 * s) ∧ r * s * r⁻¹ ∉ K) := by
  refine ⟨?_, ?_⟩
  · intro G _ N K hN hle hK g k hk
    refine ⟨hN.conj_mem k (hle hk) g, ?_, fun y hy => ?_⟩
    · rw [← MulAut.conj_apply]; exact MulEquiv.orderOf_eq _ _
    · exact mem_subgroupOf.mp (hK.conj_mem ⟨k, hle hk⟩ (mem_subgroupOf.mpr hk) ⟨y, hy⟩)
  · intro s r
    have c : ∀ a ∈ Ns, ∀ b ∈ Ns, a * b = b * a := by decide
    have cs : ∀ a ∈ Ns, a * s * a⁻¹ = s := by decide
    have le : ∀ y ∈ Ks, y ∈ Ns := by decide
    have nor : ∀ v ∈ Ns, ∀ g : D4, g * v * g⁻¹ ∈ Ns := by decide
    have ct : ∀ a ∈ Ns, ∀ b ∈ Ns, a * b * a⁻¹ = b := by decide
    refine ⟨mk Ns (by decide), mk Ks (by decide), ?_, ?_, ⟨fun v hv g => nor v hv g⟩,
      fun x hx => le x hx, ⟨fun x hx g => ?_⟩, fun a b => Subtype.ext (c a.1 a.2 b.1 b.2),
      fun y hy => cs y hy, by decide, show r ^ 2 * s ∈ Ns by decide, ?_,
      show r * s * r⁻¹ ∉ Ks by decide⟩
    · have : Ns = {1, r ^ 2, s, r ^ 2 * s} := by decide
      rw [coe_mk, this]; simp
    · have : Ks = {1, s} := by decide
      rw [coe_mk, this]; simp
    · rw [mem_subgroupOf] at hx ⊢
      have := ct g.1 g.2 x.1 x.2
      change g.1 * x.1 * g.1⁻¹ ∈ Ks
      rw [this]; exact hx
    · rintro ⟨y, hy, e⟩
      rw [cs y hy] at e
      exact absurd e (by decide)

/-! ### normal-calculus.06 -/

lemma prod_permuting {G : Type*} [Group G] (L : List (Subgroup G))
    (h : ∀ X ∈ L, ∀ Y ∈ L, (X : Set G) * Y = Y * X) :
    ∃ P : Subgroup G, (P : Set G) = (L.map fun X : Subgroup G => (X : Set G)).prod ∧
      Nat.card P ∣ (L.map fun X : Subgroup G => Nat.card X).prod := by
  induction L with
  | nil => exact ⟨⊥, by simp [Set.singleton_one], by simp⟩
  | cons X L ih =>
    obtain ⟨P, hP, hd⟩ := ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb))
    have com : (X : Set G) * P = P * X := by
      rw [hP]
      refine (Commute.list_prod_right _ _ (fun Y hY => ?_)).eq
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
      exact h X List.mem_cons_self Z (List.mem_cons_of_mem _ hZ)
    refine ⟨X ⊔ P, ?_, ?_⟩
    · rw [coe_sup_of_permute X P com, hP]; simp
    · have := card_sup_of_permute X P com
      simp only [List.map_cons, List.prod_cons]
      exact (Dvd.intro _ this).trans (mul_dvd_mul_left _ hd)

lemma dvd_of_permuting {G : Type*} [Group G] {m : ℕ} (N : Fin m → Subgroup G)
    (h : ∀ i j, (N i : Set G) * N j = N j * N i) :
    Nat.card ((List.ofFn fun i => (N i : Set G)).prod : Set G) ∣ ∏ i, Nat.card (N i) := by
  obtain ⟨P, hP, hd⟩ := prod_permuting (List.ofFn N) (fun X hX Y hY => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hY
    exact h i j)
  rw [List.map_ofFn] at hP hd
  rw [List.prod_ofFn] at hd
  have e : Nat.card ((List.ofFn fun i => (N i : Set G)).prod : Set G) = Nat.card P := by
    rw [show (List.ofFn fun i => (N i : Set G)) =
      List.ofFn ((fun X : Subgroup G => (X : Set G)) ∘ N) from rfl, ← hP]
    rfl
  rw [e]; exact hd

def T (a b : Fin 3) : Subgroup (Perm (Fin 3)) := zpowers (swap a b)

lemma T_coe : ∀ a b : Fin 3, a ≠ b →
    (T a b : Set (Perm (Fin 3))) = ({1, swap a b} : Finset (Perm (Fin 3))) := by
  intro a b h
  have : ∀ a b : Fin 3, a ≠ b → swap a b * swap a b = 1 ∧ (swap a b)⁻¹ = swap a b := by decide
  obtain ⟨sq, iv⟩ := this a b h
  refine zpowers_coe _ _ 2 ⟨by simp, ?_, ?_⟩ (by simp) ?_
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [sq]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp [iv]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp, pow_zero _⟩
    · exact ⟨1, by simp, pow_one _⟩

lemma product_formula {G : Type*} [Group G] (X Y : Subgroup G) :
    Nat.card ((X : Set G) * (Y : Set G) : Set G) * Nat.card (X ⊓ Y : Subgroup G) =
      Nat.card X * Nat.card Y := by
  let f : (X ⧸ Y.subgroupOf X) × Y → ((X : Set G) * (Y : Set G) : Set G) := fun p =>
    ⟨(p.1.out : G) * p.2, Set.mul_mem_mul p.1.out.2 p.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨q, y⟩ ⟨q', y'⟩ h
      have h' : (q.out : G) * y = q'.out * y' := congrArg Subtype.val h
      have m : (q.out : G)⁻¹ * q'.out ∈ Y := by
        have : (q.out : G)⁻¹ * q'.out = y * (y' : G)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h', inv_mul_cancel_left]
        rw [this]; exact Y.mul_mem y.2 (Y.inv_mem y'.2)
      have e : q = q' := by
        rw [← q.out_eq', ← q'.out_eq']
        exact QuotientGroup.eq.mpr m
      subst e
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h'))
    · rintro ⟨g, hg⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
      let q : X ⧸ Y.subgroupOf X := QuotientGroup.mk ⟨x, hx⟩
      have m : (q.out : G)⁻¹ * x ∈ Y := by
        have : (QuotientGroup.mk q.out : X ⧸ Y.subgroupOf X) = QuotientGroup.mk ⟨x, hx⟩ :=
          q.out_eq'
        have k := QuotientGroup.eq.mp this
        exact k
      refine ⟨(q, ⟨(q.out : G)⁻¹ * x * y, Y.mul_mem m hy⟩), Subtype.ext ?_⟩
      change (q.out : G) * ((q.out : G)⁻¹ * x * y) = x * y
      group
  have c : Nat.card (X ⧸ Y.subgroupOf X) * Nat.card Y =
      Nat.card ((X : Set G) * (Y : Set G) : Set G) := by
    rw [← Nat.card_prod]; exact Nat.card_congr (Equiv.ofBijective f bij)
  have b := relIndex_mul_relIndex ⊥ (X ⊓ Y) X bot_le inf_le_left
  rw [relIndex_bot_left, relIndex_bot_left, inf_relIndex_left] at b
  have d : Nat.card (X ⧸ Y.subgroupOf X) = Y.relIndex X := rfl
  rw [← c, d, ← b]; ring

/-- x.grp.cosets.normal-calculus.06.solution -/
theorem normal_calculus_06 :
    -- (a)
    (∀ (G : Type u) [Group G] (m : ℕ) (N : Fin m → Subgroup G), (∀ i, (N i).Normal) →
      (∀ i, Finite (N i)) →
      Nat.card ((List.ofFn fun i => (N i : Set G)).prod : Set G) ∣ ∏ i, Nat.card (N i)) ∧
    -- (b)
    (let T1 := T 0 1
     let T2 := T 0 2
     let T3 := T 1 2
     Nat.card T1 = 2 ∧ Nat.card T2 = 2 ∧ Nat.card T3 = 2 ∧
     (T1 : Set (Perm (Fin 3))) * (T2 : Set (Perm (Fin 3))) = {1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} ∧
     Nat.card ((T1 : Set (Perm (Fin 3))) * (T2 : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = 4 ∧
     (¬ ∃ H : Subgroup (Perm (Fin 3)), (H : Set _) = (T1 : Set (Perm (Fin 3))) * (T2 : Set (Perm (Fin 3)))) ∧
     (T1 : Set (Perm (Fin 3))) * (T2 : Set (Perm (Fin 3))) * (T3 : Set (Perm (Fin 3))) = Set.univ ∧ Nat.card (Perm (Fin 3)) = 6 ∧
     ¬ 6 ∣ 2 * 2 * 2) ∧
    -- (c) the product formula for any two subgroups, and finite subgroups permuting in pairs
    (∀ (G : Type u) [Group G] (X Y : Subgroup G),
      Nat.card ((X : Set G) * (Y : Set G) : Set G) * Nat.card (X ⊓ Y : Subgroup G) =
        Nat.card X * Nat.card Y) ∧
    (∀ (G : Type u) [Group G] (m : ℕ) (N : Fin m → Subgroup G), (∀ i, Finite (N i)) →
      (∀ i j, (N i : Set G) * N j = N j * N i) →
      Nat.card ((List.ofFn fun i => (N i : Set G)).prod : Set G) ∣ ∏ i, Nat.card (N i)) := by
  refine ⟨fun G _ m N hn _ => dvd_of_permuting N (fun i j => ?_), ?_,
    fun G _ X Y => product_formula X Y, fun G _ m N _ h => dvd_of_permuting N h⟩
  · have := hn j
    exact permute_normal (N i) (N j)
  · intro T1 T2 T3
    have e1 := T_coe 0 1 (by decide)
    have e2 := T_coe 0 2 (by decide)
    have e3 := T_coe 1 2 (by decide)
    have p12 : (T1 : Set (Perm (Fin 3))) * (T2 : Set (Perm (Fin 3))) =
        ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Finset (Perm (Fin 3))) := by
      change (T 0 1 : Set (Perm (Fin 3))) * (T 0 2 : Set _) = _
      rw [e1, e2, ← Finset.coe_mul]
      exact congrArg _ (by decide)
    have c4 : Nat.card ((T1 : Set (Perm (Fin 3))) * (T2 : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = 4 := by
      rw [p12, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    refine ⟨(card_of_coe _ _ e1).trans (by decide), (card_of_coe _ _ e2).trans (by decide),
      (card_of_coe _ _ e3).trans (by decide), by rw [p12]; simp, c4, ?_, ?_,
      by rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl, by decide⟩
    · rintro ⟨H, hH⟩
      have a := card_of_coe H _ (hH.trans p12)
      have d : Nat.card H ∣ Nat.card (Perm (Fin 3)) := H.card_subgroup_dvd_card
      rw [a, Nat.card_eq_fintype_card, Fintype.card_perm] at d
      exact absurd d (by decide)
    · rw [p12]
      change _ * (T 1 2 : Set (Perm (Fin 3))) = _
      rw [e3, ← Finset.coe_mul, ← Finset.coe_univ]
      exact congrArg _ (by decide)

/-! ### normal-calculus.07 to 09 -/

/-- x.grp.cosets.normal-calculus.07.solution -/
theorem normal_calculus_07 :
    (∀ (G : Type u) [Group G] (N M : Subgroup G), N.Normal → M.Normal → Finite N → Finite M →
      (Nat.card N).Coprime (Nat.card M) →
      (∀ n ∈ N, ∀ m ∈ M, n * m = m * n) ∧
      Nat.card ((N : Set G) * (M : Set G) : Set G) = Nat.card N * Nat.card M) ∧
    (∀ (G : Type u) [Group G] (P Q : Subgroup G), Nat.card G = 15 → P.Normal → Q.Normal →
      Nat.card P = 3 → Nat.card Q = 5 → IsCyclic G) := by
  have main : ∀ (G : Type u) [Group G] (N M : Subgroup G), N.Normal → M.Normal →
      (Nat.card N).Coprime (Nat.card M) →
      (∀ n ∈ N, ∀ m ∈ M, n * m = m * n) ∧
      Nat.card ((N : Set G) * (M : Set G) : Set G) = Nat.card N * Nat.card M := by
    intro G _ N M hN hM hc
    have bot : N ⊓ M = ⊥ :=
      eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes hc (card_dvd_of_le inf_le_left)
        (card_dvd_of_le inf_le_right))
    have dis : Disjoint N M := disjoint_iff.mpr bot
    refine ⟨fun n hn m hm => (commute_of_normal_of_disjoint N M hN hM dis n m hn hm).eq, ?_⟩
    have com := permute_normal N M
    have := card_sup_of_permute N M com
    rw [bot, card_bot, mul_one] at this
    rw [← coe_sup_of_permute N M com]
    exact this
  refine ⟨fun G _ N M hN hM _ _ hc => main G N M hN hM hc, ?_⟩
  intro G _ P Q hG hP hQ h3 h5
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have com := (main G P Q hP hQ (by rw [h3, h5]; decide)).1
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨a, ha⟩, an⟩ := exists_ne (1 : P)
  obtain ⟨⟨b, hb⟩, bn⟩ := exists_ne (1 : Q)
  have a1 : a ≠ 1 := fun h => an (Subtype.ext h)
  have b1 : b ≠ 1 := fun h => bn (Subtype.ext h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have oa : orderOf a = 3 := orderOf_eq_prime (by
    have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨a, ha⟩ : P)))
    simpa [h3] using this) a1
  have ob : orderOf b = 5 := orderOf_eq_prime (by
    have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨b, hb⟩ : Q)))
    simpa [h5] using this) b1
  have o : orderOf (a * b) = 15 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (com a ha b hb) (by rw [oa, ob]; decide),
      oa, ob]
  exact isCyclic_of_orderOf_eq_card (a * b) (o.trans hG.symm)

/-- x.grp.cosets.normal-calculus.08.solution -/
theorem normal_calculus_08 (G : Type u) [Group G] (N M : Subgroup G) (hN : N.Normal) (hM : M.Normal)
    (h1 : N ⊓ M = ⊥) (h2 : (N : Set G) * (M : Set G) = Set.univ) :
    (∀ g : G, ∃! p : N × M, g = p.1 * p.2) ∧
    (∀ n n' : N, ∀ m m' : M, ((n : G) * m) * (n' * m') = (n * n' : G) * (m * m')) ∧
    ∃ f : N × M ≃* G, ∀ p : N × M, f p = p.1 * p.2 := by
  have dis : Disjoint N M := disjoint_iff.mpr h1
  have mulp : ∀ n n' : N, ∀ m m' : M, ((n : G) * m) * (n' * m') = (n * n' : G) * (m * m') := by
    intro n n' m m'
    have c : (n' : G) * m = m * n' :=
      (commute_of_normal_of_disjoint N M hN hM dis n' m n'.2 m.2).eq
    calc ((n : G) * m) * (n' * m') = n * (m * n') * m' := by group
      _ = n * (n' * m) * m' := by rw [c]
      _ = _ := by group
  have inj : Function.Injective (fun p : N × M => (p.1 : G) * p.2) :=
    mul_injective_of_disjoint dis
  have surj : Function.Surjective (fun p : N × M => (p.1 : G) * p.2) := by
    intro g
    have : g ∈ (N : Set G) * (M : Set G) := h2 ▸ Set.mem_univ g
    obtain ⟨n, hn, m, hm, e⟩ := Set.mem_mul.mp this
    exact ⟨(⟨n, hn⟩, ⟨m, hm⟩), e⟩
  refine ⟨fun g => ?_, mulp, ?_⟩
  · obtain ⟨p, hp⟩ := surj g
    exact ⟨p, hp.symm, fun q hq => inj (show (q.1 : G) * q.2 = p.1 * p.2 from hq.symm.trans hp.symm)⟩
  · let f : N × M ≃ G := Equiv.ofBijective _ ⟨inj, surj⟩
    refine ⟨{ f with map_mul' := fun p q => ?_ }, fun _ => rfl⟩
    exact (mulp p.1 q.1 p.2 q.2).symm

/-- x.grp.cosets.normal-calculus.09.solution -/
theorem normal_calculus_09 (G : Type u) [Group G] (H N : Subgroup G) [N.Normal] :
    -- (a) as a bijection of coset spaces, and as an equality of indices
    (Nonempty ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) ≃ H ⧸ (H ⊓ N).subgroupOf H) ∧
      N.relIndex (H ⊔ N) = (H ⊓ N).relIndex H) ∧
    -- (b)
    (Finite H → N.index ≠ 0 → (Nat.card H).Coprime N.index → H ≤ N) := by
  have e : (H ⊓ N).subgroupOf H = N.subgroupOf H := inf_subgroupOf_left _ _
  have a : N.relIndex (H ⊔ N) = (H ⊓ N).relIndex H := by
    rw [relIndex_sup_right, inf_relIndex_left]
  refine ⟨⟨?_, a⟩, fun _ _ hc => ?_⟩
  · rw [e]
    exact ⟨(QuotientGroup.quotientInfEquivProdNormalQuotient H N).symm.toEquiv⟩
  · have d1 : N.relIndex H ∣ Nat.card H := index_dvd_card _
    have d2 : N.relIndex H ∣ N.index := by
      rw [← relIndex_sup_right H N]
      exact relIndex_dvd_index_of_le le_sup_right
    exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hc d1 d2)

/-! ### normal-calculus.10 -/

/-- x.grp.cosets.normal-calculus.10.solution -/
theorem normal_calculus_10 :
    -- the lines A to D prove the claim, B and C independently of each other
    (∀ (G : Type u) [Group G] (N M : Subgroup G), N.Normal → M.Normal → N ⊓ M = ⊥ →
      ∀ n ∈ N, ∀ m ∈ M,
        n * m * n⁻¹ * m⁻¹ ∈ M ∧ n * m * n⁻¹ * m⁻¹ ∈ N ∧ n * m * n⁻¹ * m⁻¹ = 1 ∧ n * m = m * n) ∧
    -- F: an equality of sets NM = MN does not give nm = mn
    ¬ (∀ (G : Type) [Group G] (N M : Subgroup G), (N : Set G) * (M : Set G) = (M : Set G) * (N : Set G) →
        ∀ n ∈ N, ∀ m ∈ M, n * m = m * n) ∧
    -- E is false in V4
    (let a : S4 := swap 0 1 * swap 2 3
     let b : S4 := swap 0 2 * swap 1 3
     (∀ x y : V4, x * y = y * x) ∧ a ∈ V4 ∧ b ∈ V4 ∧
     ((zpowers a).subgroupOf V4).Normal ∧ ((zpowers b).subgroupOf V4).Normal ∧
     zpowers a ⊓ zpowers b = ⊥ ∧ closure {a, b} = V4 ∧ ¬ IsCyclic V4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ N M hN hM h n hn m hm
    have c1 : n * m * n⁻¹ * m⁻¹ ∈ M := M.mul_mem (hM.conj_mem m hm n) (M.inv_mem hm)
    have c2 : n * m * n⁻¹ * m⁻¹ ∈ N := by
      have := N.mul_mem hn (hN.conj_mem _ (N.inv_mem hn) m)
      simpa [mul_assoc] using this
    have c3 : n * m * n⁻¹ * m⁻¹ = 1 := by
      have : n * m * n⁻¹ * m⁻¹ ∈ N ⊓ M := ⟨c2, c1⟩
      rwa [h, mem_bot] at this
    refine ⟨c1, c2, c3, ?_⟩
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at c3
    exact c3
  · intro h
    have := h (Perm (Fin 3)) ⊤ (zpowers (swap 0 1))
      (by
        refine (set_mul_normal_comm _ _).symm)
      (swap 1 2) (mem_top _) (swap 0 1) (mem_zpowers _)
    exact absurd this (by decide)
  · intro a b
    have ha : a ∈ Vs ∧ a ≠ 1 := by decide
    have hb : b ∈ Vs ∧ b ≠ 1 := by decide
    have comm : ∀ a ∈ Vs, ∀ b ∈ Vs, a * b = b * a := by decide
    have dis : zpowers a ⊓ zpowers b = ⊥ := by
      refine (eq_bot_iff_forall _).mpr (fun x hx => ?_)
      have p : x ∈ zpowers a := hx.1
      have q : x ∈ zpowers b := hx.2
      have e1 : (zpowers a : Set S4) = ({1, a} : Finset S4) := Z2 a (by decide)
      have e2 : (zpowers b : Set S4) = ({1, b} : Finset S4) := Z2 b (by decide)
      rw [← SetLike.mem_coe, e1, Finset.mem_coe] at p
      rw [← SetLike.mem_coe, e2, Finset.mem_coe] at q
      have : ∀ x : S4, x ∈ ({1, a} : Finset S4) → x ∈ ({1, b} : Finset S4) → x = 1 := by
        decide +kernel
      exact this x p q
    refine ⟨fun x y => Subtype.ext (comm x.1 x.2 y.1 y.2), ha.1, hb.1,
      (order_two_in_V a ha.1 ha.2).2.1, (order_two_in_V b hb.1 hb.2).2.1, dis, ?_, ?_⟩
    · apply le_antisymm
      · rw [closure_le]
        rintro x (rfl | rfl)
        exacts [ha.1, hb.1]
      · intro x hx
        have m1 : a ∈ closure {a, b} := subset_closure (Set.mem_insert _ _)
        have m2 : b ∈ closure {a, b} := subset_closure (Set.mem_insert_of_mem _ rfl)
        have : ∀ x ∈ Vs, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by decide
        rcases this x hx with rfl | rfl | rfl | rfl
        exacts [one_mem _, m1, m2, mul_mem m1 m2]
    · intro h
      obtain ⟨g, hg⟩ := h.exists_generator
      have o := orderOf_eq_card_of_forall_mem_zpowers hg
      have c : Nat.card V4 = 4 := (card_of_coe V4 Vs V4_coe).trans (by decide)
      have sq : ∀ v ∈ Vs, v ^ 2 = 1 := by decide
      have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (sq g.1 g.2))
      rw [o, c] at this
      exact absurd this (by decide)

/-! ### normal-calculus.11 -/

lemma normal_of_unique {G : Type*} [Group G] (N K : Subgroup G) [hN : N.Normal] (hK : K ≤ N)
    (h : ∀ K' : Subgroup G, K' ≤ N → Nat.card K' = Nat.card K → K' = K) : K.Normal := by
  refine ⟨fun x hx g => ?_⟩
  have e : K.map (MulAut.conj g).toMonoidHom = K := by
    apply h
    · rintro y ⟨z, hz, rfl⟩
      exact hN.conj_mem z (hK hz) g
    · exact card_map_of_injective (MulAut.conj g).injective
  rw [← e]
  exact ⟨x, hx, rfl⟩

/-- x.grp.cosets.normal-calculus.11.solution -/
theorem normal_calculus_11 :
    -- (a)
    (∀ (G : Type u) [Group G] (N K : Subgroup G), N.Normal → K ≤ N → Finite K →
      (∀ K' : Subgroup G, K' ≤ N → Nat.card K' = Nat.card K → K' = K) → K.Normal) ∧
    -- (b)
    ((∃! K : Subgroup (alternatingGroup (Fin 4)), Nat.card K = 4) ∧
      V4 ≤ alternatingGroup (Fin 4) ∧ Nat.card V4 = 4 ∧ V4.Normal) ∧
    -- (c)
    (let K : Subgroup S4 := zpowers (swap 0 1 * swap 2 3)
     let c : S4 := List.formPerm [0, 1, 2]
     V4.Normal ∧ K ≤ V4 ∧ (K.subgroupOf V4).Normal ∧ ¬ K.Normal ∧
     c * (swap 0 1 * swap 2 3) * c⁻¹ = swap 1 2 * swap 0 3 ∧
     (∃ K' : Subgroup S4, K' ≤ V4 ∧ Nat.card K' = Nat.card K ∧ K' ≠ K)) ∧
    ¬ (∀ (G : Type) [Group G] (N K : Subgroup G), N.Normal → K ≤ N → (K.subgroupOf N).Normal →
        K.Normal) := by
  have c4 : Nat.card V4 = 4 := (card_of_coe V4 Vs V4_coe).trans (by decide)
  have uniq : ∀ K : Subgroup S4, K ≤ alternatingGroup (Fin 4) → Nat.card K = 4 → K = V4 := by
    intro K hK h4
    have : ∀ x : S4, Perm.sign x = 1 → x ∉ Vs → x ^ 3 = 1 := by decide +kernel
    have sub : K ≤ V4 := by
      intro x hx
      by_contra nv
      have h3 := this x (Perm.mem_alternatingGroup.mp (hK hx)) nv
      have h4' : x ^ 4 = 1 := by
        have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
        simpa [h4] using this
      rw [pow_succ, h3, one_mul] at h4'
      exact nv (h4' ▸ V4.one_mem)
    exact eq_of_le_of_card_ge sub (by rw [c4, h4])
  have O := order_two_in_V k1 (by decide) (by decide)
  refine ⟨fun G _ N K hN hK _ h => normal_of_unique N K hK h, ⟨?_, V4_le_A4, c4, ?_⟩, ?_, ?_⟩
  · have card_sub : Nat.card (V4.subgroupOf (alternatingGroup (Fin 4))) = 4 :=
      (Nat.card_congr (subgroupOfEquivOfLe V4_le_A4).toEquiv).trans c4
    refine ⟨_, card_sub, fun K hK => ?_⟩
    have e : K.map (alternatingGroup (Fin 4)).subtype = V4 :=
      uniq _ (map_subtype_le K) ((card_map_of_injective (subtype_injective _)).trans hK)
    apply map_injective (subtype_injective (alternatingGroup (Fin 4)))
    rw [e, map_subgroupOf_eq_of_le V4_le_A4]
  · exact normal_of_unique (alternatingGroup (Fin 4)) V4 V4_le_A4
      (fun K hK h => uniq K hK (h.trans c4))
  · intro K c
    refine ⟨inferInstance, O.1, O.2.1, O.2.2, by decide, zpowers k2,
      (order_two_in_V k2 (by decide) (by decide)).1, ?_, ?_⟩
    · have a : (zpowers k1 : Set S4) = ({1, k1} : Finset S4) := Z2 k1 (by decide)
      have b : (zpowers k2 : Set S4) = ({1, k2} : Finset S4) := Z2 k2 (by decide)
      change Nat.card (zpowers k2) = Nat.card (zpowers k1)
      rw [card_of_coe _ _ a, card_of_coe _ _ b]; decide
    · intro h
      have m : k2 ∈ K := h ▸ mem_zpowers k2
      have a : (K : Set S4) = ({1, k1} : Finset S4) := Z2 k1 (by decide)
      rw [← SetLike.mem_coe, a, Finset.mem_coe] at m
      exact absurd m (by decide)
  · intro h
    exact O.2.2 (h S4 V4 _ inferInstance O.1 O.2.1)

/-! ### normal-calculus.12 -/

/-- x.grp.cosets.normal-calculus.12.solution -/
theorem normal_calculus_12 :
    -- (a) true
    (∀ (G : Type u) [Group G] (H : Subgroup G), H.Normal →
      ∀ K : Subgroup G, (H : Set G) * K = K * H) ∧
    -- (b) false
    (let s : D4 := .sr 0
     let r : D4 := .r 1
     (zpowers s : Set D4) * (zpowers (r * s) : Set D4) = {1, s, r * s, s * (r * s)} ∧
     s * (r * s) = r ^ 3 ∧
     (zpowers (r * s) : Set D4) * (zpowers s : Set D4) = {1, r * s, s, r * s * s} ∧
     r * s * s = r ∧
     (zpowers s : Set D4) * (zpowers (r * s) : Set D4) ≠
       (zpowers (r * s) : Set D4) * (zpowers s : Set D4) ∧
     ¬ ∀ K : Subgroup D4, (zpowers s : Set D4) * K = K * (zpowers s : Set D4)) ∧
    -- (c) true
    (∀ H K : Subgroup (QuaternionGroup 2),
      (H : Set (QuaternionGroup 2)) * K = K * H) ∧
    -- (d) true
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      (∀ K : Subgroup G, (H : Set G) * K = K * H) → H.index.Prime → H.Normal) := by
  have a : ∀ (G : Type u) [Group G] (H : Subgroup G), H.Normal →
      ∀ K : Subgroup G, (H : Set G) * K = K * H := by
    intro G _ H _ K
    exact (permute_normal K H).symm
  refine ⟨a, ?_, ?_, ?_⟩
  · intro s r
    have e1 : (zpowers s : Set D4) = ({1, s} : Finset D4) :=
      zpowers_coe _ _ 2 (by decide) (by decide) (by decide)
    have e2 : (zpowers (r * s) : Set D4) = ({1, r * s} : Finset D4) :=
      zpowers_coe _ _ 2 (by decide) (by decide) (by decide)
    have p : (zpowers s : Set D4) * (zpowers (r * s) : Set D4) =
        ({1, s, r * s, s * (r * s)} : Finset D4) := by
      rw [e1, e2, ← Finset.coe_mul]
      exact congrArg _ (by decide)
    have q : (zpowers (r * s) : Set D4) * (zpowers s : Set D4) =
        ({1, r * s, s, r * s * s} : Finset D4) := by
      rw [e1, e2, ← Finset.coe_mul]
      exact congrArg _ (by decide)
    have ne : (zpowers s : Set D4) * (zpowers (r * s) : Set D4) ≠
        (zpowers (r * s) : Set D4) * (zpowers s : Set D4) := by
      rw [p, q, Ne, Finset.coe_inj]
      decide
    exact ⟨by rw [p]; simp, by decide, by rw [q]; simp, by decide, ne, fun h => ne (h _)⟩
  · intro H K
    have c : ∀ x g : QuaternionGroup 2, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x ^ 3 := by decide
    have : H.Normal := ⟨fun x hx g => by
      rcases c x g with h | h <;> rw [h]
      exacts [hx, H.pow_mem hx 3]⟩
    exact (permute_normal K H).symm
  · intro G _ H perm hp
    refine ⟨fun x hx g => ?_⟩
    let L : Subgroup G := H.map (MulAut.conj g).toMonoidHom
    have com := perm L
    have gx : g * x * g⁻¹ ∈ L := ⟨x, hx, rfl⟩
    have maxi : H ⊔ L = H ∨ H ⊔ L = ⊤ := by
      have m := relIndex_mul_index (le_sup_left : H ≤ H ⊔ L)
      rcases hp.eq_one_or_self_of_dvd _ (Dvd.intro_left _ m) with h | h
      · exact Or.inr (index_eq_one.mp h)
      · rw [h] at m
        have : H.relIndex (H ⊔ L) = 1 :=
          Nat.eq_of_mul_eq_mul_right hp.pos (by rw [one_mul]; exact m)
        exact Or.inl (le_antisymm (relIndex_eq_one.mp this) le_sup_left)
    rcases maxi with h | h
    · exact h ▸ Subgroup.mem_sup_right gx
    · have : g⁻¹ ∈ (H : Set G) * L := by
        rw [← coe_sup_of_permute H L com, h]; exact Set.mem_univ _
      obtain ⟨y, hy, z, ⟨k, hk, rfl⟩, e⟩ := Set.mem_mul.mp this
      change y * (g * k * g⁻¹) = g⁻¹ at e
      have e' : y * g * k = 1 := by
        have := congrArg (· * g) e
        simpa [mul_assoc] using this
      have gH : g ∈ H := by
        have : g = y⁻¹ * k⁻¹ := by
          have h2 : g * k = y⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact e')
          rw [← h2]; group
        rw [this]; exact H.mul_mem (H.inv_mem hy) (H.inv_mem hk)
      exact H.mul_mem (H.mul_mem gH hx) (H.inv_mem gH)

end Arche.Lessons.Sol.L1.B42
