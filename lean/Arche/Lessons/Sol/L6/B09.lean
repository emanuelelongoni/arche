import Mathlib

/-!
# Witnesses of false claims about nilpotent groups (batch B09)
-/

namespace Arche.Lessons.Sol.L6.B09

open Subgroup
open scoped commutatorElement

/-! ## Helpers -/

/-- A subgroup given by a finite set closed under the operations. -/
def ofF {G : Type*} [Group G] (s : Finset G) (h1 : (1 : G) ∈ s)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (hi : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup G where
  carrier := s
  one_mem' := h1
  mul_mem' {a b} ha hb := hm a ha b hb
  inv_mem' {a} ha := hi a ha

lemma card_ofF {G : Type*} [Group G] (s : Finset G) (h1 hm hi) :
    Nat.card (ofF s h1 hm hi) = s.card := by
  change Nat.card (s : Set G) = s.card
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- In a nilpotent group, two elements of orders `m`, `n` coprime commute. -/
lemma not_nil_of {G : Type*} [Group G] (x y : G) {m n : ℕ} (hx : orderOf x = m)
    (hy : orderOf y = n) (h : Nat.Coprime m n) (hxy : x * y ≠ y * x) :
    ¬ Group.IsNilpotent G := by
  intro hG
  exact hxy (Group.IsNilpotent.commute_of_orderOf_coprime (by rw [hx, hy]; exact h)).eq

/-! ## One pair of primes -/

abbrev S3C5 := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)

/-- `grp.nilpotent.false-commuting-for-one-pair-of-primes.witness`. -/
theorem onePair_witness :
    Nat.card S3C5 = 30 ∧
    (∀ x : S3C5, orderOf x = 5 ↔ x.1 = 1 ∧ x.2 ≠ 1) ∧
    (∀ x : S3C5, orderOf x = 5 → x ∈ center S3C5) ∧
    (∀ p : ℕ, p = 2 ∨ p = 3 → ∀ x y : S3C5, orderOf x = p → orderOf y = 5 → Commute x y) ∧
    (orderOf ((Equiv.swap 0 1, 1) : S3C5) = 2 ∧
      orderOf ((finRotate 3, 1) : S3C5) = 3 ∧
      ¬ Commute ((Equiv.swap 0 1, 1) : S3C5) (finRotate 3, 1)) ∧
    ¬ Group.IsNilpotent S3C5 ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        p ∣ Nat.card G ∧ q ∣ Nat.card G ∧
        ∀ x y : G, orderOf x = p → orderOf y = q → Commute x y) → Group.IsNilpotent G) := by
  have hcard : Nat.card S3C5 = 30 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h5 : ∀ x : S3C5, orderOf x = 5 ↔ x.1 = 1 ∧ x.2 ≠ 1 := by
    intro x
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [orderOf_eq_prime_iff]
    revert x
    decide
  have hc : ∀ x : S3C5, orderOf x = 5 → x ∈ center S3C5 := by
    intro x hx
    rw [mem_center_iff]
    have h1 := ((h5 x).1 hx).1
    intro g
    refine Prod.ext ?_ (mul_comm _ _)
    simp [h1]
  have hcomm : ∀ p : ℕ, p = 2 ∨ p = 3 → ∀ x y : S3C5, orderOf x = p → orderOf y = 5 →
      Commute x y := fun _ _ x y _ hy => mem_center_iff.1 (hc y hy) x
  have ho2 : orderOf ((Equiv.swap 0 1, 1) : S3C5) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have ho3 : orderOf ((finRotate 3, 1) : S3C5) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hnc : ¬ Commute ((Equiv.swap 0 1, 1) : S3C5) (finRotate 3, 1) := by
    unfold Commute SemiconjBy; decide
  have hnn : ¬ Group.IsNilpotent S3C5 := not_nil_of _ _ ho2 ho3 (by norm_num) hnc
  refine ⟨hcard, h5, hc, hcomm, ⟨ho2, ho3, hnc⟩, hnn, fun h => hnn (h S3C5 ?_)⟩
  refine ⟨2, 5, by norm_num, by norm_num, by norm_num, by rw [hcard]; norm_num,
    by rw [hcard]; norm_num, hcomm 2 (.inl rfl)⟩

/-! ## Converse of Lagrange -/

abbrev P3 := Equiv.Perm (Fin 3)
abbrev P4 := Equiv.Perm (Fin 4)

lemma sub_of (G : Type) [Group G] [DecidableEq G] (s : Finset G) (n : ℕ) (h1 : (1 : G) ∈ s)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (hi : ∀ a ∈ s, a⁻¹ ∈ s) (hn : s.card = n) :
    ∃ H : Subgroup G, Nat.card H = n :=
  ⟨ofF s h1 hm hi, by rw [card_ofF, hn]⟩

lemma s3_orders : ∀ d, d ∣ Nat.card P3 → ∃ H : Subgroup P3, Nat.card H = d := by
  intro d hd
  have hc : Nat.card P3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hc] at hd
  have : d ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d
  · norm_num at hd
  · exact ⟨⊥, Subgroup.card_bot⟩
  · exact sub_of P3 {1, Equiv.swap 0 1} 2 (by decide) (by decide) (by decide) (by decide)
  · exact sub_of P3 {1, finRotate 3, finRotate 3 * finRotate 3} 3 (by decide) (by decide)
      (by decide) (by decide)
  · norm_num at hd
  · norm_num at hd
  · exact ⟨⊤, by rw [Subgroup.card_top, hc]⟩

set_option maxRecDepth 20000 in
lemma s4_orders : ∀ d, d ∣ Nat.card P4 → ∃ H : Subgroup P4, Nat.card H = d := by
  intro d hd
  have hc : Nat.card P4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hc] at hd
  have hm : d ∈ Nat.divisors 24 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
  rw [this] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⊥, Subgroup.card_bot⟩
  · exact sub_of P4 {1, Equiv.swap 0 1} 2 (by decide) (by decide) (by decide) (by decide)
  · exact sub_of P4 {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} 3
      (by decide) (by decide) (by decide) (by decide)
  · exact sub_of P4 {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2} 4 (by decide) (by decide) (by decide) (by decide)
  · exact sub_of P4 (Finset.univ.filter fun σ : P4 => σ 3 = 3) 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sub_of P4 (Finset.univ.filter fun σ : P4 =>
        ∀ i : Fin 4, (σ i).val % 2 = (σ 0).val % 2 ↔ i.val % 2 = 0) 8
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sub_of P4 (Finset.univ.filter fun σ : P4 => Equiv.Perm.sign σ = 1) 12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact ⟨⊤, by rw [Subgroup.card_top, hc]⟩

/-- `grp.nilpotent.false-converse-of-lagrange-implies-nilpotent.witness`. -/
theorem converseLagrange_witness :
    (∀ d, d ∣ Nat.card P3 → ∃ H : Subgroup P3, Nat.card H = d) ∧
    (∀ d, d ∣ Nat.card P4 → ∃ H : Subgroup P4, Nat.card H = d) ∧
    ¬ Group.IsNilpotent P3 ∧ ¬ Group.IsNilpotent P4 ∧
    (∀ H : Subgroup P3, Nat.card H = 2 → (∃ P : Sylow 2 P3, (P : Subgroup P3) = H) ∧ ¬ H.Normal) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d) → Group.IsNilpotent G) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hn3 : ¬ Group.IsNilpotent P3 :=
    not_nil_of (Equiv.swap 0 1) (finRotate 3) (m := 2) (n := 3)
      (orderOf_eq_prime (by decide) (by decide)) (orderOf_eq_prime (by decide) (by decide))
      (by norm_num) (by decide)
  have hn4 : ¬ Group.IsNilpotent P4 :=
    not_nil_of (Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 1 2) (m := 2) (n := 3)
      (orderOf_eq_prime (by decide) (by decide)) (orderOf_eq_prime (by decide) (by decide))
      (by norm_num) (by decide)
  refine ⟨s3_orders, s4_orders, hn3, hn4, ?_, fun h => hn3 (h P3 s3_orders)⟩
  intro H hH
  have hc : Nat.card P3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hf : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  refine ⟨⟨Sylow.ofCard H (by rw [hH, hc, hf, pow_one]), rfl⟩, fun hN => ?_⟩
  obtain ⟨⟨t, ht⟩, ht1⟩ : ∃ t : H, t ≠ 1 := by
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    exact exists_ne 1
  have ht1' : t ≠ 1 := fun h => ht1 (Subtype.ext h)
  have ht2 : t ^ 2 = 1 := by
    have := pow_card_eq_one' (G := H) (x := ⟨t, ht⟩)
    rw [hH] at this
    exact congrArg Subtype.val this
  have key : ∀ t : P3, t ^ 2 = 1 → t ≠ 1 → ∃ g : P3, g * t * g⁻¹ ≠ t ∧ g * t * g⁻¹ ≠ 1 := by
    decide
  obtain ⟨g, hg, hg1⟩ := key t ht2 ht1'
  have hu : g * t * g⁻¹ ∈ H := hN.conj_mem t ht g
  obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 hH
  have m : ∀ z : H, z = a ∨ z = b := fun z => by
    have : z ∈ ({a, b} : Set H) := huniv ▸ Set.mem_univ z
    simpa using this
  have d1 : (⟨t, ht⟩ : H) ≠ 1 := ht1
  have d2 : (⟨_, hu⟩ : H) ≠ 1 := fun h => hg1 (congrArg Subtype.val h)
  have d3 : (⟨_, hu⟩ : H) ≠ ⟨t, ht⟩ := fun h => hg (congrArg Subtype.val h)
  rcases m 1 with h1 | h1 <;> rcases m ⟨t, ht⟩ with h2 | h2 <;> rcases m ⟨_, hu⟩ with h3 | h3 <;>
    first
      | exact d1 (h2.trans h1.symm)
      | exact d2 (h3.trans h1.symm)
      | exact d3 (h3.trans h2.symm)

/-! ## Dihedral lower central series -/

open DihedralGroup

lemma dcomm_r_sr {m : ℕ} (a b : ZMod m) : ⁅(r a : DihedralGroup m), sr b⁆ = r (2 * a) := by
  rw [commutatorElement_def]
  simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
  congr 1; ring

lemma dcomm_sr_r {m : ℕ} (a b : ZMod m) : ⁅(sr b : DihedralGroup m), r a⁆ = r (-(2 * a)) := by
  rw [← commutatorElement_inv, dcomm_r_sr, inv_r]

lemma mem_zp {m : ℕ} (a : ZMod m) (k : ℤ) : (r (a * k) : DihedralGroup m) ∈ zpowers (r a) :=
  ⟨k, r_zpow a k⟩

lemma dlcs (m n : ℕ) : (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (n + 1)
    = zpowers (r (2 ^ (n + 1) : ZMod m)) := by
  induction n with
  | zero =>
    rw [show (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (0 + 1)
      = ⁅(⊤ : Subgroup (DihedralGroup m)), ⊤⁆ from rfl, zero_add, pow_one]
    apply le_antisymm
    · rw [commutator_le]
      rintro (a | a) - (b | b) -
      · have : ⁅(r a : DihedralGroup m), r b⁆ = 1 :=
          commutatorElement_eq_one_iff_mul_comm.2 (by rw [r_mul_r, r_mul_r, add_comm])
        rw [this]; exact one_mem _
      · rw [dcomm_r_sr]
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective a
        rw [← hk]; exact mem_zp _ k
      · rw [dcomm_sr_r]
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-b)
        have : -(2 * b) = 2 * (k : ZMod m) := by rw [hk]; ring
        rw [this]; exact mem_zp _ k
      · have : ⁅(sr a : DihedralGroup m), sr b⁆ = r (2 * (b - a)) := by
          rw [commutatorElement_def]
          simp only [inv_sr, r_mul_sr, sr_mul_sr]
          congr 1; ring
        rw [this]
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (b - a)
        rw [← hk]; exact mem_zp _ k
    · rw [zpowers_le]
      have h := dcomm_r_sr (m := m) 1 0
      rw [mul_one] at h
      rw [← h]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  | succ n ih =>
    rw [show (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (n + 1 + 1)
      = ⁅(⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (n + 1), ⊤⁆ from rfl, ih]
    apply le_antisymm
    · rw [commutator_le]
      rintro g ⟨k, rfl⟩ (b | b) -
      · have : ⁅(r (2 ^ (n + 1)) : DihedralGroup m) ^ k, r b⁆ = 1 :=
          commutatorElement_eq_one_iff_mul_comm.2 (by rw [r_zpow, r_mul_r, r_mul_r, add_comm])
        dsimp only; rw [this]; exact one_mem _
      · dsimp only; rw [r_zpow, dcomm_r_sr]
        have : (2 : ZMod m) * (2 ^ (n + 1) * k) = 2 ^ (n + 1 + 1) * k := by ring
        rw [this]; exact mem_zp _ k
    · rw [zpowers_le]
      have h := dcomm_r_sr (m := m) (2 ^ (n + 1)) 0
      rw [← pow_succ'] at h
      rw [← h]
      exact commutator_mem_commutator (mem_zpowers _) (mem_top _)

/-! ## The infinite dihedral group -/

/-- `grp.nilpotent.false-coprime-commuting-in-infinite-groups.witness`. -/
theorem infiniteDihedral_witness :
    orderOf (r 1 : DihedralGroup 0) = 0 ∧
    (sr 0 * r 1 * (sr 0)⁻¹ : DihedralGroup 0) = (r 1)⁻¹ ∧
    (∀ x : DihedralGroup 0, ∃ k : ℤ, x = (r 1) ^ k ∨ x = (r 1) ^ k * sr 0) ∧
    (∀ k : ℤ, k ≠ 0 → orderOf ((r 1 : DihedralGroup 0) ^ k) = 0) ∧
    (∀ k : ℤ, orderOf ((r 1 : DihedralGroup 0) ^ k * sr 0) = 2) ∧
    (∀ x : DihedralGroup 0, IsOfFinOrder x → orderOf x = 1 ∨ orderOf x = 2) ∧
    (∀ x y : DihedralGroup 0, IsOfFinOrder x → IsOfFinOrder y →
      (orderOf x).Coprime (orderOf y) → Commute x y) ∧
    (∀ a : ℤ, ((r 1 : DihedralGroup 0) ^ a)⁻¹ * (sr 0)⁻¹ * (r 1) ^ a * sr 0
      = (r 1) ^ (-2 * a)) ∧
    (∀ n : ℕ, (r 1 : DihedralGroup 0) ^ ((-2 : ℤ) ^ n)
      ∈ (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n) ∧
    (∀ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n ≠ ⊥) ∧
    ¬ Group.IsNilpotent (DihedralGroup 0) ∧
    (orderOf (sr 0 : DihedralGroup 0) = 2 ∧ orderOf (r 1 * sr 0 : DihedralGroup 0) = 2 ∧
      sr 0 * (r 1 * sr 0) = (r 1 : DihedralGroup 0)⁻¹ ∧
      orderOf (sr 0 * (r 1 * sr 0) : DihedralGroup 0) = 0) ∧
    (¬ ∃ S : Subgroup (DihedralGroup 0), ∀ x, x ∈ S ↔ IsOfFinOrder x) ∧
    ¬ (∀ (G : Type) [Group G], (∀ x y : G, IsOfFinOrder x → IsOfFinOrder y →
      (orderOf x).Coprime (orderOf y) → Commute x y) → Group.IsNilpotent G) := by
  have hz : ∀ k : ℤ, (r 1 : DihedralGroup 0) ^ k = r (Int.cast k : ZMod 0) := fun k => by
    rw [r_zpow, one_mul]
  have hinf : ∀ k : ℤ, k ≠ 0 → orderOf (r k : DihedralGroup 0) = 0 := by
    intro k hk
    rw [orderOf_eq_zero_iff']
    intro n hn h
    rw [show (r k : DihedralGroup 0) ^ n = r (@HMul.hMul (ZMod 0) (ZMod 0) (ZMod 0) _ k (n : ZMod 0)) from r_pow _ _,
      one_def] at h
    have h'' : k * (n : ℤ) = 0 := r.inj h
    rcases mul_eq_zero.1 h'' with h | h
    · exact hk h
    · omega
  have hr1 : orderOf (r 1 : DihedralGroup 0) = 0 := hinf 1 (by decide)
  have hpow : ∀ k : ℤ, k ≠ 0 → orderOf ((r 1 : DihedralGroup 0) ^ k) = 0 := by
    intro k hk
    rw [hz]; exact hinf _ (by exact_mod_cast hk)
  have hfin : ∀ x : DihedralGroup 0, IsOfFinOrder x → x = 1 ∨ ∃ i, x = sr i := by
    rintro (a | a) ha
    · by_cases h : a = 0
      · subst h; exact .inl rfl
      · exact absurd (hinf a h) (orderOf_pos_iff.2 ha).ne'
    · exact .inr ⟨a, rfl⟩
  have hfin2 : ∀ x : DihedralGroup 0, IsOfFinOrder x → orderOf x = 1 ∨ orderOf x = 2 := by
    intro x hx
    rcases hfin x hx with rfl | ⟨i, rfl⟩
    · exact .inl orderOf_one
    · exact .inr (orderOf_sr i)
  have hcop : ∀ x y : DihedralGroup 0, IsOfFinOrder x → IsOfFinOrder y →
      (orderOf x).Coprime (orderOf y) → Commute x y := by
    intro x y hx hy h
    rcases hfin x hx with rfl | ⟨i, rfl⟩
    · exact Commute.one_left _
    rcases hfin y hy with rfl | ⟨j, rfl⟩
    · exact Commute.one_right _
    rw [orderOf_sr, orderOf_sr] at h
    exact absurd h (by decide)
  have hmem : ∀ n : ℕ, (r 1 : DihedralGroup 0) ^ ((-2 : ℤ) ^ n)
      ∈ (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n := by
    intro n
    cases n with
    | zero => exact mem_top _
    | succ n =>
      rw [dlcs, hz]
      have : (((-2 : ℤ) ^ (n + 1) : ℤ) : ZMod 0)
          = 2 ^ (n + 1) * (((-1) ^ (n + 1) : ℤ) : ZMod 0) := by
        rw [neg_pow]; push_cast; ring
      rw [this]; exact mem_zp _ _
  have hne : ∀ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n ≠ ⊥ := by
    intro n h
    have h1 := hmem n
    rw [h, mem_bot] at h1
    have h2 := hpow ((-2 : ℤ) ^ n) (pow_ne_zero _ (by norm_num))
    rw [h1, orderOf_one] at h2
    exact one_ne_zero h2
  have hnn : ¬ Group.IsNilpotent (DihedralGroup 0) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    rintro ⟨n, hn⟩
    exact hne n hn
  have hs1 : orderOf (r 1 * sr 0 : DihedralGroup 0) = 2 := by rw [r_mul_sr]; exact orderOf_sr _
  have hprod : sr 0 * (r 1 * sr 0) = (r 1 : DihedralGroup 0)⁻¹ := by
    rw [r_mul_sr, sr_mul_sr, inv_r]; congr 1
  have hprod0 : orderOf (sr 0 * (r 1 * sr 0) : DihedralGroup 0) = 0 := by
    rw [hprod, orderOf_inv, hr1]
  refine ⟨hr1, ?_, ?_, hpow, ?_, hfin2, hcop, ?_, hmem, hne, hnn,
    ⟨orderOf_sr _, hs1, hprod, hprod0⟩, ?_, fun h => hnn (h _ hcop)⟩
  · rw [inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1
  · rintro (a | a)
    · obtain ⟨k, hk⟩ := ZMod.intCast_surjective a
      exact ⟨k, .inl (by rw [hz, hk])⟩
    · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-a)
      refine ⟨k, .inr ?_⟩
      rw [hz, r_mul_sr, hk, zero_sub, neg_neg]
  · intro k
    rw [hz, r_mul_sr]; exact orderOf_sr _
  · intro a
    rw [hz, hz, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
    congr 1; push_cast; ring
  · rintro ⟨S, hS⟩
    have o2 : ∀ x : DihedralGroup 0, orderOf x = 2 → x ∈ S := fun x hx =>
      (hS x).2 (orderOf_pos_iff.1 (by omega))
    have := (hS _).1 (S.mul_mem (o2 _ (orderOf_sr 0)) (o2 _ hs1))
    exact (orderOf_pos_iff.2 this).ne' hprod0

/-! ## Class and derived length of the dihedral 2-groups -/

lemma two_pow_zero_iff (c n : ℕ) : (2 ^ n : ZMod (2 ^ c)) = 0 ↔ c ≤ n := by
  have : ((2 ^ n : ℕ) : ZMod (2 ^ c)) = 0 ↔ 2 ^ c ∣ 2 ^ n := ZMod.natCast_eq_zero_iff _ _
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  rw [this]
  exact Nat.pow_dvd_pow_iff_le_right (by norm_num)

lemma dih_class (c : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (⊤ : Subgroup (DihedralGroup (2 ^ c))).lowerCentralSeries n = ⊥ ↔ c ≤ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [dlcs, zpowers_eq_bot, one_def]
  constructor
  · intro h; exact (two_pow_zero_iff _ _).1 (r.inj h)
  · intro h; rw [(two_pow_zero_iff _ _).2 h]

lemma dih_derived (c : ℕ) (hc : 2 ≤ c) :
    Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 = zpowers (r 2) ∧
    Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 ≠ ⊥ ∧
    Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 2 = ⊥ := by
  have h1 : Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 = zpowers (r 2) := by
    have := dlcs (2 ^ c) 0
    rw [zero_add, pow_one] at this
    rw [← this]; rfl
  have hne : Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 ≠ ⊥ := by
    rw [h1, Ne, zpowers_eq_bot, one_def]
    intro h
    have : (2 ^ 1 : ZMod (2 ^ c)) = 0 := by rw [pow_one]; exact r.inj h
    have := (two_pow_zero_iff _ _).1 this
    omega
  refine ⟨h1, hne, ?_⟩
  rw [show Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 2
    = ⁅Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1,
        Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1⁆ from rfl, h1, eq_bot_iff, commutator_le]
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact ((Commute.refl (r 2 : DihedralGroup (2 ^ c))).zpow_zpow i j).eq

/-- `grp.nilpotent.false-derived-length-equals-log-class.witness`. -/
theorem derivedLength_witness :
    Nat.card (DihedralGroup 16) = 32 ∧
    Nat.card ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1) = 8 ∧
    Nat.card ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 2) = 4 ∧
    Nat.card ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3) = 2 ∧
    (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3 ≠ ⊥ ∧
    (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 4 = ⊥ ∧
    Nat.log 2 4 + 1 = 3 ∧
    Subgroup.derivedSeries (DihedralGroup 16) 1 = zpowers (r 2) ∧
    IsMulCommutative (Subgroup.derivedSeries (DihedralGroup 16) 1) ∧
    Subgroup.derivedSeries (DihedralGroup 16) 1 ≠ ⊥ ∧
    Subgroup.derivedSeries (DihedralGroup 16) 2 = ⊥ ∧
    (∀ c : ℕ, 2 ≤ c →
      (⊤ : Subgroup (DihedralGroup (2 ^ c))).lowerCentralSeries c = ⊥ ∧
      (⊤ : Subgroup (DihedralGroup (2 ^ c))).lowerCentralSeries (c - 1) ≠ ⊥ ∧
      Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 ≠ ⊥ ∧
      Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 2 = ⊥) ∧
    ¬ (∀ (G : Type) [Group G] (c : ℕ), (⊤ : Subgroup G).lowerCentralSeries c = ⊥ →
      (∀ k < c, (⊤ : Subgroup G).lowerCentralSeries k ≠ ⊥) →
      Subgroup.derivedSeries G (Nat.log 2 c + 1) = ⊥ ∧
      Subgroup.derivedSeries G (Nat.log 2 c) ≠ ⊥) := by
  have gen : ∀ c : ℕ, 2 ≤ c →
      (⊤ : Subgroup (DihedralGroup (2 ^ c))).lowerCentralSeries c = ⊥ ∧
      (⊤ : Subgroup (DihedralGroup (2 ^ c))).lowerCentralSeries (c - 1) ≠ ⊥ ∧
      Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 ≠ ⊥ ∧
      Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 2 = ⊥ := by
    intro c hc
    refine ⟨(dih_class c c (by omega)).2 le_rfl, ?_, (dih_derived c hc).2⟩
    rw [Ne, dih_class c (c - 1) (by omega)]; omega
  have card : ∀ k : ℕ, ∀ d : ℕ, orderOf (r (2 ^ (k + 1)) : DihedralGroup 16) = d →
      Nat.card ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries (k + 1)) = d := by
    intro k d h
    rw [dlcs, Nat.card_zpowers, h]
  have hlog : Nat.log 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
  have g4 := gen 4 (by norm_num)
  have d4 := dih_derived 4 (by norm_num)
  refine ⟨?_, card 0 8 ?_, card 1 4 ?_, card 2 2 ?_, g4.2.1, g4.1, by rw [hlog], d4.1, ?_, d4.2.1,
    d4.2.2, gen, fun h => ?_⟩
  · rw [DihedralGroup.nat_card]
  · rw [DihedralGroup.orderOf_r]; decide
  · rw [DihedralGroup.orderOf_r]; decide
  · rw [DihedralGroup.orderOf_r]; decide
  · have e : Subgroup.derivedSeries (DihedralGroup 16) 1 = zpowers (r 2) := d4.1
    rw [e]; infer_instance
  · have := (h (DihedralGroup (2 ^ 4)) 4 g4.1 (fun k hk h0 => by
      have h3 : (⊤ : Subgroup (DihedralGroup (2 ^ 4))).lowerCentralSeries 3 = ⊥ := by
        have mono := (⊤ : Subgroup (DihedralGroup (2 ^ 4))).lowerCentralSeries_antitone
          (show k ≤ 3 by omega)
        rw [h0] at mono
        exact le_bot_iff.1 mono
      exact g4.2.1 h3)).2
    rw [hlog] at this
    exact this g4.2.2.2

/-! ## Sylow subgroups cyclic or abelian -/

abbrev A4 := alternatingGroup (Fin 4)

/-- `grp.nilpotent.false-cyclic-sylows-nilpotent.witness`. -/
theorem cyclicSylows_witness :
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p P3), IsCyclic P) ∧
    (∀ P : Sylow 2 P3, Nat.card P = 2) ∧ (∀ P : Sylow 3 P3, Nat.card P = 3) ∧
    ¬ Group.IsNilpotent P3 ∧
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p A4), IsMulCommutative P) ∧
    (∀ P : Sylow 2 A4, Nat.card P = 4 ∧ (∀ x : P, x ^ 2 = 1) ∧ ¬ IsCyclic P) ∧
    (∀ P : Sylow 3 A4, Nat.card P = 3 ∧ IsCyclic P) ∧
    ¬ Group.IsNilpotent A4 ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) → Group.IsNilpotent G) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsMulCommutative P) → Group.IsNilpotent G) := by
  have f2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h6 : Nat.card P3 = 2 * 3 := by rw [Nat.card_eq_fintype_card]; decide
  have h12 : Nat.card A4 = 2 ^ 2 * 3 := by rw [Nat.card_eq_fintype_card]; decide
  have c32 : (2 * 3 : ℕ).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  have c33 : (2 * 3 : ℕ).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add]
  have a2 : (2 ^ 2 * 3 : ℕ).factorization 2 = 2 := by
    rw [Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), Finsupp.single_eq_same]
  have a3 : (2 ^ 2 * 3 : ℕ).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 2), zero_add]
  have s32 : ∀ P : Sylow 2 P3, Nat.card P = 2 := fun P => by
    rw [P.card_eq_multiplicity, h6, c32, pow_one]
  have s33 : ∀ P : Sylow 3 P3, Nat.card P = 3 := fun P => by
    rw [P.card_eq_multiplicity, h6, c33, pow_one]
  have sa2 : ∀ P : Sylow 2 A4, Nat.card P = 4 := fun P => by
    rw [P.card_eq_multiplicity, h12, a2]; norm_num
  have sa3 : ∀ P : Sylow 3 A4, Nat.card P = 3 := fun P => by
    rw [P.card_eq_multiplicity, h12, a3, pow_one]
  have other : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      ¬ p ∣ Nat.card G → IsCyclic P := by
    intro G _ _ p _ P hp
    have : Nat.card P = 1 := by
      rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hp, pow_zero]
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.1 this).1
    infer_instance
  have only : ∀ (p : ℕ), p.Prime → p ∣ 2 ^ 2 * 3 → p = 2 ∨ p = 3 := by
    intro p hp h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
  have cyc3 : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p P3), IsCyclic P := by
    intro p hp P
    by_cases h : p ∣ Nat.card P3
    · have h' : p ∣ 2 ^ 2 * 3 := by
        rw [h6] at h; exact h.trans (by norm_num)
      rcases only p hp.out h' with rfl | rfl
      · exact isCyclic_of_prime_card (s32 P)
      · exact isCyclic_of_prime_card (s33 P)
    · exact other P3 p P h
  have v4 : ∀ P : Sylow 2 A4, ∀ x : P, x ^ 2 = 1 := by
    intro P x
    have key : ∀ y : A4, y ^ 4 = 1 → y ^ 2 = 1 := by decide
    have h4 := pow_card_eq_one' (G := P) (x := x)
    rw [sa2] at h4
    exact Subtype.ext (key x.1 (congrArg Subtype.val h4))
  have nc : ∀ P : Sylow 2 A4, ¬ IsCyclic P := by
    intro P hP
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
    have := orderOf_dvd_of_pow_eq_one (v4 P g)
    rw [hg, sa2] at this
    exact absurd this (by norm_num)
  have ab : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p A4), IsMulCommutative P := by
    intro p hp P
    by_cases h : p ∣ Nat.card A4
    · rw [h12] at h
      rcases only p hp.out h with rfl | rfl
      · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [sa2]; norm_num)
      · have := isCyclic_of_prime_card (sa3 P)
        infer_instance
    · have := other A4 p P h
      infer_instance
  have hn3 : ¬ Group.IsNilpotent P3 :=
    not_nil_of (Equiv.swap 0 1) (finRotate 3) (m := 2) (n := 3)
      (orderOf_eq_prime (by decide) (by decide)) (orderOf_eq_prime (by decide) (by decide))
      (by norm_num) (by decide)
  have hn4 : ¬ Group.IsNilpotent A4 := by
    have key : ∃ x y : A4, x ^ 2 = 1 ∧ x ≠ 1 ∧ y ^ 3 = 1 ∧ y ≠ 1 ∧ x * y ≠ y * x := by decide
    obtain ⟨x, y, hx2, hx1, hy3, hy1, hxy⟩ := key
    exact not_nil_of x y (m := 2) (n := 3) (orderOf_eq_prime hx2 hx1) (orderOf_eq_prime hy3 hy1)
      (by norm_num) hxy
  exact ⟨cyc3, s32, s33, hn3, ab, fun P => ⟨sa2 P, v4 P, nc P⟩,
    fun P => ⟨sa3 P, isCyclic_of_prime_card (sa3 P)⟩, hn4,
    fun h => hn3 (h P3 cyc3), fun h => hn4 (h A4 ab)⟩

/-! ## Groups of order 8 -/

lemma class_le_two_of_comm_le {G : Type*} [Group G] (h : _root_.commutator G ≤ center G) :
    (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
  rw [show (⊤ : Subgroup G).lowerCentralSeries 2
    = ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆ from rfl, eq_bot_iff, commutator_le]
  intro x hx y _
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.1 (h hx) y).symm

lemma comm_le_of_class {G : Type*} [Group G] (h : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) :
    _root_.commutator G ≤ center G := by
  intro x hx
  rw [mem_center_iff]
  intro y
  have : ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
    commutator_mem_commutator (H₁ := (⊤ : Subgroup G).lowerCentralSeries 1) hx (mem_top y)
  rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  exact this.symm

lemma order_eight_comm {G : Type*} [Group G] (h : Nat.card G = 8) :
    _root_.commutator G ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [h]; norm_num)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have hz : Nontrivial (center G) := hp.center_nontrivial
  have h2 : 2 ∣ Nat.card (center G) := by
    have hz1 : 1 < Nat.card (center G) := Finite.one_lt_card
    have hd : Nat.card (center G) ∣ 2 ^ 3 := by
      have := card_subgroup_dvd_card (center G)
      rw [h] at this; simpa using this
    obtain ⟨k, _, hk2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    rw [hk2] at hz1 ⊢
    cases k with
    | zero => simp at hz1
    | succ k => exact dvd_pow_self 2 (by omega)
  have hq : Nat.card (G ⧸ center G) ∣ 4 := by
    have := card_eq_card_quotient_mul_card_subgroup (center G)
    rw [h] at this
    obtain ⟨m, hm⟩ := h2
    rw [hm] at this
    have e : 4 = Nat.card (G ⧸ center G) * m := by nlinarith
    exact ⟨m, e⟩
  have hcomm : ∀ a b : G ⧸ center G, a * b = b * a := by
    have hle : Nat.card (G ⧸ center G) ≤ 4 := Nat.le_of_dvd (by norm_num) hq
    have hpos : 0 < Nat.card (G ⧸ center G) := Nat.card_pos
    have : Nat.card (G ⧸ center G) = 1 ∨ Nat.card (G ⧸ center G) = 2 ∨
        Nat.card (G ⧸ center G) = 2 ^ 2 := by
      interval_cases hn : Nat.card (G ⧸ center G) <;> omega
    rcases this with h1 | h1 | h1
    · have : Subsingleton (G ⧸ center G) := (Nat.card_eq_one_iff_unique.1 h1).1
      intro a b; exact Subsingleton.elim _ _
    · have := isCyclic_of_prime_card h1
      let := IsCyclic.commGroup (α := G ⧸ center G)
      intro a b; exact mul_comm a b
    · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h1
      intro a b; exact this.is_comm.comm a b
  rw [_root_.commutator_def, commutator_le]
  intro a _ b _
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' (center G) ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact hcomm _ _

lemma order_eight_tower {G : Type*} [Group G] (h : Nat.card G = 8) (H : Subgroup G) :
    normalizer (normalizer (H : Set G) : Set G) = ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [h]; norm_num)
  have : Group.IsNilpotent G := hp.isNilpotent
  by_cases hH : H = ⊤
  · subst hH
    have e : normalizer ((⊤ : Subgroup G) : Set G) = ⊤ := normalizer_eq_top_iff.2 inferInstance
    rw [e, e]
  have hlt : H < normalizer (H : Set G) :=
    Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.2 hH)
  have hd : ∀ K : Subgroup G, ∃ k ≤ 3, Nat.card K = 2 ^ k := fun K => by
    have := card_subgroup_dvd_card K
    rw [h] at this
    exact (Nat.dvd_prime_pow Nat.prime_two).1 (by simpa using this)
  set N := normalizer (H : Set G) with hN
  have hNn : N.Normal := by
    by_cases hHb : H = ⊥
    · have : N = ⊤ := by
        rw [hN, hHb]; exact normalizer_eq_top_iff.2 inferInstance
      rw [this]; infer_instance
    obtain ⟨a, ha, ea⟩ := hd H
    obtain ⟨b, hb, eb⟩ := hd N
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at ea
      exact hHb (card_eq_one.1 ea)
    have hab : a < b := by
      have : Nat.card H < Nat.card N := by
        refine lt_of_le_of_ne (card_le_of_le hlt.le) (fun e => ?_)
        exact hlt.ne (eq_of_le_of_card_ge hlt.le e.ge)
      rw [ea, eb] at this
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    have hi := card_mul_index N
    rw [h, eb] at hi
    have : b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl
    · exact normal_of_index_eq_two (by omega)
    · have : N = ⊤ := eq_top_of_card_eq N (by rw [eb, h]; norm_num)
      rw [this]; infer_instance
  exact normalizer_eq_top_iff.2 hNn

/-! ## Defect in the dihedral group of order 16 -/

abbrev D := DihedralGroup 8

def sH : Finset D := {r 0, sr 0}
def sB : Finset D := {r 0, r 4, sr 0, sr 4}
def sA : Finset D := {r 0, r 2, r 4, r 6, sr 0, sr 2, sr 4, sr 6}

def Hs : Subgroup D := ofF sH (by decide) (by decide) (by decide)
def Bs : Subgroup D := ofF sB (by decide) (by decide) (by decide)
def As : Subgroup D := ofF sA (by decide) (by decide) (by decide)

lemma mH (g : D) : g ∈ Hs ↔ g ∈ sH := Iff.rfl
lemma mB (g : D) : g ∈ Bs ↔ g ∈ sB := Iff.rfl
lemma mA (g : D) : g ∈ As ↔ g ∈ sA := Iff.rfl

/-- The normal closure of `H` in `K`. -/
def ncl (H K : Subgroup D) : Subgroup D :=
  closure {x | ∃ k ∈ K, ∃ h ∈ H, x = k * h * k⁻¹}

lemma ncl_eq (K N : Subgroup D) (h1 : ∀ k ∈ K, ∀ h ∈ Hs, k * h * k⁻¹ ∈ N)
    (h2 : ∀ x ∈ N, ∃ k1 ∈ K, ∃ a ∈ Hs, ∃ k2 ∈ K, ∃ b ∈ Hs,
      x = (k1 * a * k1⁻¹) * (k2 * b * k2⁻¹)) : ncl Hs K = N := by
  apply le_antisymm
  · rw [ncl, closure_le]
    rintro x ⟨k, hk, h, hh, rfl⟩
    exact h1 k hk h hh
  · intro x hx
    obtain ⟨k1, hk1, a, ha, k2, hk2, b, hb, rfl⟩ := h2 x hx
    exact mul_mem (subset_closure ⟨k1, hk1, a, ha, rfl⟩) (subset_closure ⟨k2, hk2, b, hb, rfl⟩)

lemma nH : normalizer (Hs : Set D) = Bs := by
  ext g
  rw [mem_normalizer_iff]
  simp only [mH, mB]
  revert g
  decide

lemma nB : normalizer (Bs : Set D) = As := by
  ext g
  rw [mem_normalizer_iff]
  simp only [mA, mB]
  revert g
  decide

lemma HeqZ : zpowers (sr 0 : D) = Hs := by
  apply le_antisymm
  · rw [zpowers_le, mH]; decide
  · intro x hx
    have : x = 1 ∨ x = sr 0 := by
      rw [mH] at hx; revert x; decide
    rcases this with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _

lemma BeqC : closure ({sr 0, r 4} : Set D) = Bs := by
  apply le_antisymm
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact (mB _).2 (by decide)
    · exact (mB _).2 (by decide)
  · intro x hx
    have : x = 1 ∨ x = sr 0 ∨ x = r 4 ∨ x = sr 0 * r 4 := by
      rw [mB] at hx; revert x; decide
    have a : (sr 0 : D) ∈ closure ({sr 0, r 4} : Set D) := subset_closure (by simp)
    have b : (r 4 : D) ∈ closure ({sr 0, r 4} : Set D) := subset_closure (by simp)
    rcases this with rfl | rfl | rfl | rfl
    exacts [one_mem _, a, b, mul_mem a b]

lemma AeqC : closure ({sr 0, r 2} : Set D) = As := by
  apply le_antisymm
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact (mA _).2 (by decide)
    · exact (mA _).2 (by decide)
  · intro x hx
    have : ∃ i : Fin 4, x = r 2 ^ (i : ℕ) ∨ x = sr 0 * r 2 ^ (i : ℕ) := by
      rw [mA] at hx; revert x; decide
    have a : (sr 0 : D) ∈ closure ({sr 0, r 2} : Set D) := subset_closure (by simp)
    have b : (r 2 : D) ∈ closure ({sr 0, r 2} : Set D) := subset_closure (by simp)
    obtain ⟨i, rfl | rfl⟩ := this
    exacts [pow_mem b _, mul_mem a (pow_mem b _)]

/-- `grp.nilpotent.false-defect-at-most-two.witness`. -/
theorem defect_witness :
    let H : Subgroup D := zpowers (sr 0);
    let B : Subgroup D := closure {sr 0, r 4};
    let A : Subgroup D := closure {sr 0, r 2};
    Nat.card D = 16 ∧ Group.IsNilpotent D ∧
    normalizer (H : Set D) = B ∧
    normalizer (normalizer (H : Set D) : Set D) = A ∧ A ≠ ⊤ ∧
    (closure {x | ∃ k ∈ (⊤ : Subgroup D), ∃ h ∈ H, x = k * h * k⁻¹} = A ∧
      closure {x | ∃ k ∈ A, ∃ h ∈ H, x = k * h * k⁻¹} = B ∧
      closure {x | ∃ k ∈ B, ∃ h ∈ H, x = k * h * k⁻¹} = H ∧
      A < ⊤ ∧ B < A ∧ H < B) ∧
    (H ≤ B ∧ (H.subgroupOf B).Normal ∧ B ≤ A ∧ (B.subgroupOf A).Normal ∧ A.Normal) ∧
    (¬ ∃ K : Subgroup D, H ≤ K ∧ (H.subgroupOf K).Normal ∧ K.Normal) ∧
    (∀ (G : Type) [Group G], Nat.card G = 8 →
      (∀ K : Subgroup G, normalizer (normalizer (K : Set G) : Set G) = ⊤) ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) ∧
    (⊤ : Subgroup D).lowerCentralSeries 3 = ⊥ ∧ (⊤ : Subgroup D).lowerCentralSeries 2 ≠ ⊥ ∧
    ¬ (∀ (G : Type) [Group G] [Group.IsNilpotent G] (K : Subgroup G),
      normalizer (normalizer (K : Set G) : Set G) = ⊤) := by
  intro H B A
  have eH : H = Hs := HeqZ
  have eB : B = Bs := BeqC
  have eA : A = As := AeqC
  clear_value H B A
  subst eH eB eA
  have cl3 : (⊤ : Subgroup D).lowerCentralSeries 3 = ⊥ := (dih_class 3 3 (by norm_num)).2 le_rfl
  have cl2 : (⊤ : Subgroup D).lowerCentralSeries 2 ≠ ⊥ := by
    have := (dih_class 3 2 (by norm_num)).not.2 (by norm_num : ¬ 3 ≤ 2)
    exact this
  have hnil : Group.IsNilpotent D := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]; exact ⟨3, cl3⟩
  have AneT : As ≠ ⊤ := fun h => by
    have : (r 1 : D) ∈ As := h ▸ mem_top _
    rw [mA] at this
    exact absurd this (by decide)
  have n1 : ncl Hs ⊤ = As := by
    refine ncl_eq _ _ (fun k _ h hh => ?_) (fun x hx => ?_)
    · have key : ∀ k : D, ∀ h ∈ sH, k * h * k⁻¹ ∈ sA := by decide
      exact (mA _).2 (key k h ((mH _).1 hh))
    · simp only [mem_top, true_and, mH]
      rw [mA] at hx; revert x; decide +kernel
  have n2 : ncl Hs As = Bs := by
    refine ncl_eq _ _ (fun k hk h hh => ?_) (fun x hx => ?_)
    · rw [mB]; rw [mH] at hh; rw [mA] at hk; revert hh h hk k; decide
    · simp only [mH, mA]
      rw [mB] at hx; revert x; decide +kernel
  have n3 : ncl Hs Bs = Hs := by
    refine ncl_eq _ _ (fun k hk h hh => ?_) (fun x hx => ?_)
    · rw [mH] at hh ⊢; rw [mB] at hk; revert hh h hk k; decide
    · simp only [mH, mB]
      rw [mH] at hx; revert x; decide +kernel
  have HB : Hs ≤ Bs := by
    intro x hx; rw [mB]; rw [mH] at hx; revert hx x; decide
  have BA : Bs ≤ As := by
    intro x hx; rw [mA]; rw [mB] at hx; revert hx x; decide
  have nHB : (Hs.subgroupOf Bs).Normal :=
    (normal_subgroupOf_iff_le_normalizer HB).2 (by rw [nH])
  have nBA : (Bs.subgroupOf As).Normal :=
    (normal_subgroupOf_iff_le_normalizer BA).2 (by rw [nB])
  have nA : As.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [mA] at hx ⊢
    revert hx g x; decide +kernel
  have ne1 : Bs < As := lt_of_le_of_ne BA (fun h => by
    have : (r 2 : D) ∈ Bs := h ▸ (mA _).2 (by decide)
    rw [mB] at this
    exact absurd this (by decide))
  have ne2 : Hs < Bs := lt_of_le_of_ne HB (fun h => by
    have : (r 4 : D) ∈ Hs := h ▸ (mB _).2 (by decide)
    rw [mH] at this
    exact absurd this (by decide))
  refine ⟨DihedralGroup.nat_card, hnil, nH, by rw [nH, nB], AneT,
    ⟨n1, n2, n3, lt_top_iff_ne_top.2 AneT, ne1, ne2⟩, ⟨HB, nHB, BA, nBA, nA⟩, ?_, ?_, cl3, cl2,
    fun h => AneT ?_⟩
  · rintro ⟨K, hHK, hHn, hKn⟩
    have hAK : ncl Hs ⊤ ≤ K := by
      rw [ncl, closure_le]
      rintro x ⟨k, _, h, hh, rfl⟩
      exact hKn.conj_mem h (hHK hh) k
    rw [n1] at hAK
    have := hAK.trans ((normal_subgroupOf_iff_le_normalizer hHK).1 hHn)
    rw [nH] at this
    exact absurd (le_antisymm this BA) ne1.ne'
  · intro G _ hG
    exact ⟨order_eight_tower hG, class_le_two_of_comm_le (order_eight_comm hG)⟩
  · have := h D Hs
    rwa [nH, nB] at this

/-! ## `G' < Z(G)` in class two -/

abbrev E := Multiplicative (ZMod 2) × DihedralGroup 4

lemma small_class_two {G : Type*} [Group G] [Finite G] (hlt : Nat.card G < 16)
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥)
    (h1 : (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥) : _root_.commutator G = center G := by
  have hle := comm_le_of_class h2
  have hnil : Group.IsNilpotent G := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]; exact ⟨2, h2⟩
  have hnab : ¬ ∀ a b : G, a * b = b * a := by
    intro hab
    apply h1
    rw [show (⊤ : Subgroup G).lowerCentralSeries 1 = ⁅(⊤ : Subgroup G), ⊤⁆ from rfl, eq_bot_iff,
      commutator_le]
    intro a _ b _
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hab a b
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 5 |>.1 hnil
  have : ∃ (p : (Nat.card G).primeFactors) (P : Sylow p G),
      ¬ ∀ a b : (P : Subgroup G), a * b = b * a := by
    by_contra hc
    push Not at hc
    apply hnab
    intro a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul]
    congr 1
    funext p P
    exact hc p P (x p P) (y p P)
  obtain ⟨⟨p, hp⟩, P, hP⟩ := this
  have hpp : p.Prime := (Nat.mem_primeFactors.1 hp).1
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup
  have hk3 : 3 ≤ k := by
    by_contra hk3
    apply hP
    interval_cases k
    · rw [pow_zero] at hk
      have : Subsingleton (P : Subgroup G) := (Nat.card_eq_one_iff_unique.1 hk).1
      intro a b; exact Subsingleton.elim _ _
    · rw [pow_one] at hk
      have := isCyclic_of_prime_card hk
      let := IsCyclic.commGroup (α := (P : Subgroup G))
      intro a b; exact mul_comm a b
    · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hk
      intro a b; exact this.is_comm.comm a b
  have hdvd : p ^ k ∣ Nat.card G := hk ▸ card_subgroup_dvd_card _
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hpk : p ^ k < 16 := lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hlt
  have h3 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hpp.pos hk3
  have hp2 : p = 2 := by
    by_contra h
    have : 3 ≤ p := by have := hpp.two_le; omega
    have : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left this 3
    omega
  subst hp2
  have h8 : Nat.card G = 8 := by
    have hk' : k = 3 := by
      by_contra h
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hk'
    have h8d : 8 ∣ Nat.card G := by simpa using hdvd
    obtain ⟨m, hm⟩ := h8d
    have hm1 : m = 1 := by
      have : m < 2 := by omega
      have : m ≠ 0 := by rintro rfl; omega
      omega
    omega
  have hzd : Nat.card (center G) ∣ 8 := h8 ▸ card_subgroup_dvd_card _
  have hz2 : Nat.card (center G) ≤ 2 := by
    by_contra hz
    have hq := card_eq_card_quotient_mul_card_subgroup (center G)
    rw [h8] at hq
    have hq2 : Nat.card (G ⧸ center G) ≤ 2 := by
      have hz4 : 4 ≤ Nat.card (center G) := by
        have hle8 : Nat.card (center G) ≤ 8 := Nat.le_of_dvd (by norm_num) hzd
        interval_cases hn : Nat.card (center G) <;> omega
      nlinarith
    have hq0 : 0 < Nat.card (G ⧸ center G) := Nat.card_pos
    have : IsCyclic (G ⧸ center G) := by
      rcases Nat.lt_or_ge (Nat.card (G ⧸ center G)) 2 with h | h
      · have : Subsingleton (G ⧸ center G) := (Nat.card_eq_one_iff_unique.1 (by omega)).1
        infer_instance
      · exact isCyclic_of_prime_card (p := 2) (by omega)
    have := (QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rw [QuotientGroup.ker_mk'])
    exact hnab (fun a b => this.is_comm.comm a b)
  have hc1 : _root_.commutator G ≠ ⊥ := h1
  have : Nontrivial (_root_.commutator G) := (nontrivial_iff_ne_bot _).2 hc1
  have : 1 < Nat.card (_root_.commutator G) := Finite.one_lt_card
  exact eq_of_le_of_card_ge hle (by omega)

/-- `grp.nilpotent.false-derived-equals-centre-in-class-two.witness`. -/
theorem derivedCentre_witness :
    Nat.card E = 16 ∧
    (∀ x : E, x ∈ center E ↔ x.2 = 1 ∨ x.2 = r 2) ∧
    Nat.card (center E) = 4 ∧
    _root_.commutator E = zpowers (1, r 2) ∧
    Nat.card (_root_.commutator E) = 2 ∧
    _root_.commutator E < center E ∧
    (⊤ : Subgroup E).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup E).lowerCentralSeries 1 ≠ ⊥ ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 16 →
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ → (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ →
      _root_.commutator G = center G) ∧
    ¬ (∀ (G : Type) [Group G], (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ →
      (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ → _root_.commutator G = center G) := by
  have hcard : Nat.card E = 16 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hz : ∀ x : E, x ∈ center E ↔ x.2 = 1 ∨ x.2 = r 2 := by
    intro x
    rw [mem_center_iff]
    revert x; decide
  have hzc : Nat.card (center E) = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hz), Nat.card_eq_fintype_card]; decide
  have o2 : orderOf ((1, r 2) : E) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hcomm : _root_.commutator E = zpowers (1, r 2) := by
    apply le_antisymm
    · rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      have : ∀ a b : E, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = (1, r 2) := by
        unfold Bracket.bracket commutatorElement; decide
      rcases this a b with h | h
      · rw [h]; exact one_mem _
      · rw [h]; exact mem_zpowers _
    · rw [zpowers_le]
      have : ((1, r 2) : E) = ⁅((1, r 1) : E), (1, sr 0)⁆ := by
        rw [commutatorElement_def]; decide
      rw [this, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hcc : Nat.card (_root_.commutator E) = 2 := by rw [hcomm, Nat.card_zpowers, o2]
  have hlt : _root_.commutator E < center E := by
    refine lt_of_le_of_ne ?_ (fun h => by rw [h, hzc] at hcc; omega)
    rw [hcomm, zpowers_le, hz]; exact .inr rfl
  have c2 := class_le_two_of_comm_le hlt.le
  have c1 : (⊤ : Subgroup E).lowerCentralSeries 1 ≠ ⊥ := by
    change _root_.commutator E ≠ ⊥
    intro h
    rw [h, Subgroup.card_bot] at hcc
    omega
  exact ⟨hcard, hz, hzc, hcomm, hcc, hlt, c2, c1, fun G _ _ h h2 h1 => small_class_two h h2 h1,
    fun h => hlt.ne (h E c2 c1)⟩

/-! ## A product of two commutators that is not a commutator -/

/-- The group `A × W` with `A = R^4`, `W = R^6`. -/
@[ext]
structure Heis (R : Type*) where
  a : Fin 4 → R
  w : Fin 6 → R

section
variable {R : Type*} [CommRing R]

def beta (a a' : Fin 4 → R) : Fin 6 → R :=
  ![a 0 * a' 1, a 0 * a' 2, a 0 * a' 3, a 1 * a' 2, a 1 * a' 3, a 2 * a' 3]

instance : Mul (Heis R) := ⟨fun x y => ⟨x.a + y.a, x.w + y.w + beta x.a y.a⟩⟩
instance : One (Heis R) := ⟨⟨0, 0⟩⟩
instance : Inv (Heis R) := ⟨fun x => ⟨-x.a, -x.w + beta x.a x.a⟩⟩

@[simp] lemma mul_a (x y : Heis R) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_w (x y : Heis R) : (x * y).w = x.w + y.w + beta x.a y.a := rfl
@[simp] lemma one_a : (1 : Heis R).a = 0 := rfl
@[simp] lemma one_w : (1 : Heis R).w = 0 := rfl
@[simp] lemma inv_a (x : Heis R) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_w (x : Heis R) : x⁻¹.w = -x.w + beta x.a x.a := rfl

instance : Group (Heis R) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext i
      · simp [add_assoc]
      · fin_cases i <;> simp [beta] <;> ring)
    (fun x => by
      ext i
      · simp
      · fin_cases i <;> simp [beta])
    (fun x => by
      ext i
      · simp
      · fin_cases i <;> simp [beta])

def omega (a a' : Fin 4 → R) : Fin 6 → R := beta a a' - beta a' a

lemma comm_formula (x y : Heis R) : x⁻¹ * y⁻¹ * x * y = ⟨0, omega x.a y.a⟩ := by
  ext i
  · simp
  · fin_cases i <;> simp [beta, omega] <;> ring

lemma comm_formula' (x y : Heis R) : ⁅x, y⁆ = ⟨0, omega x.a y.a⟩ := by
  rw [commutatorElement_def]
  ext i
  · simp
  · fin_cases i <;> simp [beta, omega] <;> ring

def Pf (w : Fin 6 → R) : R := w 0 * w 5 - w 1 * w 4 + w 2 * w 3

lemma Pf_omega (a a' : Fin 4 → R) : Pf (omega a a') = 0 := by
  simp [Pf, omega, beta]; ring

def e (i : Fin 4) : Heis R := ⟨Pi.single i 1, 0⟩

lemma central (x : Heis R) (hx : x.a = 0) : x ∈ center (Heis R) := by
  rw [mem_center_iff]
  intro g
  ext i
  · simp [add_comm]
  · rw [mul_w, mul_w, hx]; fin_cases i <;> simp [beta, add_comm]

lemma derived_eq (g : Heis R) : g ∈ _root_.commutator (Heis R) ↔ g.a = 0 := by
  constructor
  · intro h
    have : _root_.commutator (Heis R) ≤
        { carrier := {g : Heis R | g.a = 0}
          one_mem' := rfl
          mul_mem' := fun {a b} (ha : a.a = 0) (hb : b.a = 0) => by
            change (a * b).a = 0
            simp [ha, hb]
          inv_mem' := fun {a} (ha : a.a = 0) => by
            change a⁻¹.a = 0
            simp [ha] } := by
      rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      change (⁅x, y⁆).a = 0
      rw [comm_formula']
    exact this h
  · intro h
    have gen : ∀ (i j : Fin 4) (c : R),
        ⁅(⟨Pi.single i c, 0⟩ : Heis R), e j⁆ ∈ _root_.commutator (Heis R) := by
      intro i j c
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    have : g = ⁅(⟨Pi.single 0 (g.w 0), 0⟩ : Heis R), e 1⁆ *
        ⁅(⟨Pi.single 0 (g.w 1), 0⟩ : Heis R), e 2⁆ *
        ⁅(⟨Pi.single 0 (g.w 2), 0⟩ : Heis R), e 3⁆ *
        ⁅(⟨Pi.single 1 (g.w 3), 0⟩ : Heis R), e 2⁆ *
        ⁅(⟨Pi.single 1 (g.w 4), 0⟩ : Heis R), e 3⁆ *
        ⁅(⟨Pi.single 2 (g.w 5), 0⟩ : Heis R), e 3⁆ := by
      simp only [comm_formula']
      ext i
      · simp [h, beta]
      · fin_cases i <;> simp [beta, omega, e]
    rw [this]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (gen _ _ _) (gen _ _ _)) (gen _ _ _))
      (gen _ _ _)) (gen _ _ _)) (gen _ _ _)

lemma noncomm (i j : Fin 4) (hij : i ≠ j) (x : Heis R) (hx : x.a i ≠ 0) :
    x * e j ≠ e j * x := by
  intro h
  have h' := congrArg Heis.w h
  rw [mul_w, mul_w] at h'
  have key : omega x.a (Pi.single j 1) = 0 := by
    unfold omega
    have : (e j : Heis R).a = Pi.single j 1 := rfl
    have w0 : (e j : Heis R).w = 0 := rfl
    rw [this, w0, add_zero, zero_add] at h'
    rw [sub_eq_zero]
    exact add_left_cancel h'
  have k0 := congrFun key 0
  have k1 := congrFun key 1
  have k2 := congrFun key 2
  have k3 := congrFun key 3
  have k4 := congrFun key 4
  have k5 := congrFun key 5
  fin_cases i <;> fin_cases j <;>
    simp [omega, beta] at hij k0 k1 k2 k3 k4 k5 hx <;>
    exact hx (by assumption)

end

/-- `grp.nilpotent.false-derived-elements-are-commutators-in-class-two.witness`. -/
theorem derivedElements_witness :
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (⊤ : Subgroup (Heis R)).lowerCentralSeries 2 = ⊥ ∧
      (⊤ : Subgroup (Heis R)).lowerCentralSeries 1 ≠ ⊥ ∧
      (∀ x y : Heis R, x⁻¹ * y⁻¹ * x * y = ⟨0, beta x.a y.a - beta y.a x.a⟩) ∧
      (∀ g : Heis R, g ∈ _root_.commutator (Heis R) ↔ g.a = 0) ∧
      (∀ x y : Heis R, Pf (x⁻¹ * y⁻¹ * x * y).w = 0) ∧
      (let g : Heis R := ⟨0, ![1, 0, 0, 0, 0, 1]⟩;
        g = ((e 0)⁻¹ * (e 1)⁻¹ * e 0 * e 1) * ((e 2)⁻¹ * (e 3)⁻¹ * e 2 * e 3) ∧
        g ∈ _root_.commutator (Heis R) ∧ Pf g.w = 1 ∧ ∀ x y : Heis R, g ≠ x⁻¹ * y⁻¹ * x * y) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ x : Heis R, x.a i ≠ 0 → x * e j ≠ e j * x) ∧
      (∀ x : Heis R, x ∈ center (Heis R) ↔ x.a = 0)) ∧
    Nat.card (Heis (ZMod 2)) = 2 ^ 10 ∧
    Nonempty (Heis (ZMod 2) ⧸ center (Heis (ZMod 2)) ≃* Multiplicative (Fin 4 → ZMod 2)) ∧
    ¬ (∀ (G : Type) [Group G], (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ →
      (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ →
      ∀ g ∈ _root_.commutator G, ∃ x y : G, g = x⁻¹ * y⁻¹ * x * y) := by
  have main : ∀ (R : Type) [CommRing R] [Nontrivial R],
      (⊤ : Subgroup (Heis R)).lowerCentralSeries 2 = ⊥ ∧
      (⊤ : Subgroup (Heis R)).lowerCentralSeries 1 ≠ ⊥ ∧
      (∀ x y : Heis R, x⁻¹ * y⁻¹ * x * y = ⟨0, beta x.a y.a - beta y.a x.a⟩) ∧
      (∀ g : Heis R, g ∈ _root_.commutator (Heis R) ↔ g.a = 0) ∧
      (∀ x y : Heis R, Pf (x⁻¹ * y⁻¹ * x * y).w = 0) ∧
      (let g : Heis R := ⟨0, ![1, 0, 0, 0, 0, 1]⟩;
        g = ((e 0)⁻¹ * (e 1)⁻¹ * e 0 * e 1) * ((e 2)⁻¹ * (e 3)⁻¹ * e 2 * e 3) ∧
        g ∈ _root_.commutator (Heis R) ∧ Pf g.w = 1 ∧ ∀ x y : Heis R, g ≠ x⁻¹ * y⁻¹ * x * y) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ x : Heis R, x.a i ≠ 0 → x * e j ≠ e j * x) ∧
      (∀ x : Heis R, x ∈ center (Heis R) ↔ x.a = 0) := by
    intro R _ _
    have c2 : (⊤ : Subgroup (Heis R)).lowerCentralSeries 2 = ⊥ :=
      class_le_two_of_comm_le (fun x hx => central x ((derived_eq x).1 hx))
    have pf : Pf (![1, 0, 0, 0, 0, 1] : Fin 6 → R) = 1 := by simp [Pf]
    have mem : (⟨0, ![1, 0, 0, 0, 0, 1]⟩ : Heis R) ∈ _root_.commutator (Heis R) :=
      (derived_eq _).2 rfl
    have nc : ∀ x y : Heis R, (⟨0, ![1, 0, 0, 0, 0, 1]⟩ : Heis R) ≠ x⁻¹ * y⁻¹ * x * y := by
      intro x y h
      rw [comm_formula] at h
      have h' := congrArg (fun z : Heis R => Pf z.w) h
      simp only [pf, Pf_omega] at h'
      exact one_ne_zero h'
    have c1 : (⊤ : Subgroup (Heis R)).lowerCentralSeries 1 ≠ ⊥ := by
      change _root_.commutator (Heis R) ≠ ⊥
      intro h
      rw [h, mem_bot] at mem
      have h' := congrArg (fun z : Heis R => z.w 0) mem
      simp at h'
    refine ⟨c2, c1, fun x y => comm_formula x y, derived_eq,
      fun x y => by rw [comm_formula]; exact Pf_omega _ _, ⟨?_, mem, pf, nc⟩,
      fun i j h x hx => noncomm i j h x hx, fun x => ⟨fun hx => ?_, central x⟩⟩
    · rw [comm_formula, comm_formula]
      ext i
      · simp
      · fin_cases i <;> simp [beta, omega, e]
    · funext i
      by_contra hi
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
      exact noncomm i j hj x hi (mem_center_iff.1 hx (e j)).symm
  have hcard : Nat.card (Heis (ZMod 2)) = 2 ^ 10 := by
    have q : Heis (ZMod 2) ≃ (Fin 4 → ZMod 2) × (Fin 6 → ZMod 2) :=
      ⟨fun x => (x.a, x.w), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr q, Nat.card_prod, Nat.card_fun, Nat.card_fun]
    simp
  have hq : Nonempty (Heis (ZMod 2) ⧸ center (Heis (ZMod 2)) ≃*
      Multiplicative (Fin 4 → ZMod 2)) := by
    let φ : Heis (ZMod 2) →* Multiplicative (Fin 4 → ZMod 2) :=
      { toFun := fun x => Multiplicative.ofAdd x.a
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hk : φ.ker = center (Heis (ZMod 2)) := by
      ext x
      rw [(main (ZMod 2)).2.2.2.2.2.2.2 x, MonoidHom.mem_ker]
      exact Iff.rfl
    have hs : Function.Surjective φ := fun a => ⟨⟨a.toAdd, 0⟩, rfl⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hs)⟩
  refine ⟨main, hcard, hq, fun h => ?_⟩
  have m := main ℤ
  obtain ⟨_, mem, _, nc⟩ := m.2.2.2.2.2.1
  obtain ⟨x, y, hxy⟩ := h (Heis ℤ) m.1 m.2.1 _ mem
  exact nc x y hxy

end Arche.Lessons.Sol.L6.B09
