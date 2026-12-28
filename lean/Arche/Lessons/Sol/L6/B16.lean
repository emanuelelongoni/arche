import Mathlib
import Arche.Lessons.Nilpotent.DihedralLowerSeries

/-!
# Worked solutions of the exercises on central series (exercises 6 to 13)

`Z_i` is `upperCentralSeries G i`; `γ_{i+1}` is `(⊤ : Subgroup G).lowerCentralSeries i`.
The commutator `[x, g]` of the library is `x⁻¹ * g⁻¹ * x * g`, written `rc x g` here.
-/

namespace Arche.Lessons.Sol.L6.B16

universe u

open Subgroup DihedralGroup
open Arche.Lessons.Nilpotent.DihedralLowerSeries
open Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms
open scoped commutatorElement IsMulCommutative

/-! ## Exercise 6 -/

/-- `x.grp.nilpotent.central-series.06.solution`. -/
theorem order_lines :
    (∀ (G : Type*) [Group G] (n : ℕ) (S : ℕ → Subgroup G), S 0 = ⊥ → S n = ⊤ →
      (∀ i < n, S i ≤ S (i + 1)) → (∀ i < n, ⁅S (i + 1), (⊤ : Subgroup G)⁆ ≤ S i) →
      -- E, A, B
      (S 0 = upperCentralSeries G 0) ∧
      (∀ i < n, S i ≤ upperCentralSeries G i → ∀ x ∈ S (i + 1), ∀ g : G,
        ⁅x, g⁆ ∈ S i ∧ ⁅x, g⁆ ∈ upperCentralSeries G i ∧ x ∈ upperCentralSeries G (i + 1)) ∧
      -- C, D
      ((⊤ : Subgroup G).lowerCentralSeries 0 = S n) ∧
      (∀ i < n, (⊤ : Subgroup G).lowerCentralSeries i ≤ S (n - i) →
        (⊤ : Subgroup G).lowerCentralSeries (i + 1) = ⁅(⊤ : Subgroup G).lowerCentralSeries i, ⊤⁆ ∧
        ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G)⁆ ≤ ⁅S (n - i), ⊤⁆ ∧
        ⁅S (n - i), (⊤ : Subgroup G)⁆ ≤ S (n - i - 1)) ∧
      -- the conclusion
      (∀ i ≤ n, S i ≤ upperCentralSeries G i ∧ (⊤ : Subgroup G).lowerCentralSeries i ≤ S (n - i))) ∧
    -- F is false reasoning: in `1 < A₃ < S₃` the factors are abelian and `A₃` is not central
    ((∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a) ∧
      (∀ a b : Equiv.Perm (Fin 3), ⁅a, b⁆ ∈ alternatingGroup (Fin 3)) ∧
      alternatingGroup (Fin 3) ≠ ⊥ ∧ alternatingGroup (Fin 3) ≠ ⊤ ∧
      ¬ alternatingGroup (Fin 3) ≤ center (Equiv.Perm (Fin 3))) := by
  refine ⟨fun G _ n S h0 hn _ hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have B : ∀ i < n, S i ≤ upperCentralSeries G i → ∀ x ∈ S (i + 1), ∀ g : G,
        ⁅x, g⁆ ∈ S i ∧ ⁅x, g⁆ ∈ upperCentralSeries G i ∧ x ∈ upperCentralSeries G (i + 1) := by
      intro i hi ih x hx g
      have h (y : G) : ⁅x, y⁆ ∈ S i := hc i hi (commutator_mem_commutator hx (mem_top y))
      exact ⟨h g, ih (h g), mem_upperCentralSeries_succ_iff.mpr fun y => ih (h y)⟩
    have D : ∀ i < n, (⊤ : Subgroup G).lowerCentralSeries i ≤ S (n - i) →
        (⊤ : Subgroup G).lowerCentralSeries (i + 1) = ⁅(⊤ : Subgroup G).lowerCentralSeries i, ⊤⁆ ∧
        ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G)⁆ ≤ ⁅S (n - i), ⊤⁆ ∧
        ⁅S (n - i), (⊤ : Subgroup G)⁆ ≤ S (n - i - 1) := by
      intro i hi ih
      refine ⟨rfl, commutator_mono ih le_rfl, ?_⟩
      have := hc (n - i - 1) (by omega)
      rwa [show n - i - 1 + 1 = n - i by omega] at this
    have C : (⊤ : Subgroup G).lowerCentralSeries 0 = S n := by rw [hn]; rfl
    refine ⟨by rw [h0, upperCentralSeries_zero], B, C, D, fun i hi => ?_⟩
    induction i with
    | zero => exact ⟨by rw [h0]; exact bot_le, by rw [Nat.sub_zero, ← C]⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨fun x hx => (B i (by omega) h1 x hx 1).2.2, ?_⟩
      obtain ⟨e, a, b⟩ := D i (by omega) h2
      rw [e, show n - (i + 1) = n - i - 1 by omega]
      exact a.trans b
  · have : ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 →
        a * b = b * a := by decide
    exact fun a ha b hb => this a b (Equiv.Perm.mem_alternatingGroup.mp ha)
      (Equiv.Perm.mem_alternatingGroup.mp hb)
  · intro a b
    rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, mul_comm]
  · intro h
    have : (finRotate 3) ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    rw [h, mem_bot] at this
    exact absurd this (by decide)
  · intro h
    have : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := h ▸ mem_top _
    rw [Equiv.Perm.mem_alternatingGroup] at this
    exact absurd this (by decide)
  · intro h
    have : (finRotate 3) ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have := mem_center_iff.mp (h this) (Equiv.swap 0 1)
    exact absurd this (by decide)

/-! ## The upper central series of a dihedral group -/

lemma dihedral_upper (n i : ℕ) :
    (∀ k : ZMod n, r k ∈ upperCentralSeries (DihedralGroup n) i ↔ (2 : ZMod n) ^ i * k = 0) ∧
    (∀ j : ZMod n, sr j ∈ upperCentralSeries (DihedralGroup n) i ↔
      1 ≤ i ∧ (2 : ZMod n) ^ i = 0) := by
  induction i with
  | zero =>
    simp only [upperCentralSeries_zero, mem_bot, pow_zero, one_mul]
    refine ⟨fun k => ?_, fun j => ?_⟩
    · rw [one_def]; exact ⟨fun h => r.inj h, fun h => by rw [h]⟩
    · rw [one_def]; exact ⟨fun h => (by cases h), fun h => (by omega)⟩
  | succ i ih =>
    obtain ⟨hr, hs⟩ := ih
    have c1 (k l : ZMod n) : ⁅(r k : DihedralGroup n), r l⁆ = 1 := by
      rw [commutatorElement_eq_one_iff_mul_comm, r_mul_r, r_mul_r, add_comm]
    have c2 (k j : ZMod n) : ⁅(r k : DihedralGroup n), sr j⁆ = r (2 * k) := by
      rw [commutatorElement_def, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]; congr 1; ring
    have c3 (j k : ZMod n) : ⁅(sr j : DihedralGroup n), r k⁆ = r (2 * -k) := by
      rw [← commutatorElement_inv, c2, inv_r, mul_neg]
    have c4 (j k : ZMod n) : ⁅(sr j : DihedralGroup n), sr k⁆ = r (2 * (k - j)) := by
      rw [commutatorElement_def, inv_sr, inv_sr, sr_mul_sr, r_mul_sr, sr_mul_sr]; congr 1; ring
    have e (k : ZMod n) : (2 : ZMod n) ^ i * (2 * k) = 2 ^ (i + 1) * k := by ring
    refine ⟨fun k => ?_, fun j => ?_⟩
    · rw [mem_upperCentralSeries_succ_iff]
      constructor
      · intro h
        have := h (sr 0)
        rwa [c2, hr, e] at this
      · intro h g
        cases g with
        | r l => rw [c1]; exact one_mem _
        | sr l => rw [c2, hr, e]; exact h
    · rw [mem_upperCentralSeries_succ_iff]
      constructor
      · intro h
        have := h (r (-1))
        rw [c3, hr, e, neg_neg, mul_one] at this
        exact ⟨by omega, this⟩
      · rintro ⟨-, h⟩ g
        cases g with
        | r l => rw [c3, hr, e, h, zero_mul]
        | sr l => rw [c4, hr, e, h, zero_mul]

lemma two_pow_eq_zero (n i : ℕ) : (2 : ZMod n) ^ i = 0 ↔ n ∣ 2 ^ i := by
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; rfl

lemma upper_eq_top_iff (n i : ℕ) :
    upperCentralSeries (DihedralGroup n) i = ⊤ ↔ 1 ≤ i ∧ n ∣ 2 ^ i := by
  rw [← two_pow_eq_zero]
  constructor
  · intro h
    exact ((dihedral_upper n i).2 0).mp (h ▸ mem_top _)
  · rintro ⟨h1, h2⟩
    refine (eq_top_iff' _).mpr fun g => ?_
    cases g with
    | r k => exact ((dihedral_upper n i).1 k).mpr (by rw [h2, zero_mul])
    | sr j => exact ((dihedral_upper n i).2 j).mpr ⟨h1, h2⟩

lemma upper_eq_zpowers (n i d : ℕ) [NeZero n] (hd : n = 2 ^ i * d)
    (hs : ¬ (1 ≤ i ∧ n ∣ 2 ^ i)) :
    upperCentralSeries (DihedralGroup n) i = zpowers (r 1 ^ d) := by
  have hn : ((2 : ZMod n) ^ i) * (d : ZMod n) = 0 := by
    have : ((2 ^ i * d : ℕ) : ZMod n) = 0 := by rw [← hd]; exact ZMod.natCast_self n
    exact_mod_cast this
  have hz (t : ℤ) : (r 1 ^ d : DihedralGroup n) ^ t = r ((d : ZMod n) * (t : ZMod n)) := by
    rw [r_one_pow, r_zpow]
  ext g
  cases g with
  | r k =>
    rw [(dihedral_upper n i).1 k, mem_zpowers_iff]
    constructor
    · intro h
      have h1 : n ∣ 2 ^ i * k.val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rwa [ZMod.natCast_zmod_val]
      have h2 : d ∣ k.val := by
        have h3 : 2 ^ i * d ∣ 2 ^ i * k.val := hd ▸ h1
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h3
      obtain ⟨t, ht⟩ := h2
      refine ⟨t, ?_⟩
      rw [hz]; congr 1
      have := congrArg (Nat.cast : ℕ → ZMod n) ht
      rw [ZMod.natCast_zmod_val] at this
      rw [this]; push_cast; rfl
    · rintro ⟨t, ht⟩
      rw [hz] at ht
      rw [← r.inj ht, ← mul_assoc, hn, zero_mul]
  | sr j =>
    rw [(dihedral_upper n i).2 j, two_pow_eq_zero, mem_zpowers_iff]
    refine iff_of_false hs ?_
    rintro ⟨t, ht⟩
    rw [hz] at ht
    cases ht

lemma card_zpowers_r_pow (n d e : ℕ) [NeZero n] (h : n = e * d) :
    Nat.card (zpowers (r 1 ^ d : DihedralGroup n)) = e := by
  have hd : d ≠ 0 := by rintro rfl; exact NeZero.ne n (by simpa using h)
  rw [Nat.card_zpowers, orderOf_pow, orderOf_r_one, Nat.gcd_eq_right ⟨e, by rw [h, mul_comm]⟩, h,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)]

/-! ## Exercise 12 -/

/-- `x.grp.nilpotent.central-series.12.solution`. -/
theorem dihedral_series (n a m : ℕ) (hn : 1 ≤ n) (hm : Odd m) (h : n = 2 ^ a * m) :
    -- the lower series
    ((⊤ : Subgroup (DihedralGroup n)).lowerCentralSeries 0 = ⊤ ∧
      (∀ i, 1 ≤ i → (⊤ : Subgroup (DihedralGroup n)).lowerCentralSeries i = zpowers (r 1 ^ 2 ^ i) ∧
        Nat.card ((⊤ : Subgroup (DihedralGroup n)).lowerCentralSeries i) = n / n.gcd (2 ^ i)) ∧
      (∀ i, 1 ≤ i → a ≤ i →
        (⊤ : Subgroup (DihedralGroup n)).lowerCentralSeries i = zpowers (r 1 ^ 2 ^ a) ∧
        Nat.card (zpowers (r 1 ^ 2 ^ a : DihedralGroup n)) = m)) ∧
    -- the upper series
    (upperCentralSeries (DihedralGroup n) 0 = ⊥ ∧
      (n ≤ 2 → upperCentralSeries (DihedralGroup n) 1 = ⊤) ∧
      (3 ≤ n → 3 ≤ m →
        (∀ i ≤ a, upperCentralSeries (DihedralGroup n) i = zpowers (r 1 ^ (n / 2 ^ i)) ∧
          Nat.card (upperCentralSeries (DihedralGroup n) i) = 2 ^ i) ∧
        (∀ i, a ≤ i → upperCentralSeries (DihedralGroup n) i =
          upperCentralSeries (DihedralGroup n) a)) ∧
      (3 ≤ n → m = 1 →
        2 ≤ a ∧
        (∀ i ≤ a - 1, upperCentralSeries (DihedralGroup n) i = zpowers (r 1 ^ 2 ^ (a - i)) ∧
          Nat.card (upperCentralSeries (DihedralGroup n) i) = 2 ^ i) ∧
        upperCentralSeries (DihedralGroup n) a = ⊤)) ∧
    -- when and at which step the upper series reaches the group
    (((∃ i, upperCentralSeries (DihedralGroup n) i = ⊤) ↔ ∃ b, n = 2 ^ b) ∧
      (∀ b, 1 ≤ b → n = 2 ^ b → upperCentralSeries (DihedralGroup n) b = ⊤ ∧
        ∀ i < b, upperCentralSeries (DihedralGroup n) i ≠ ⊤) ∧
      (n = 1 → upperCentralSeries (DihedralGroup n) 1 = ⊤ ∧
        upperCentralSeries (DihedralGroup n) 0 ≠ ⊤)) := by
  have : NeZero n := ⟨by omega⟩
  have hm0 : 0 < m := hm.pos
  have low (i : ℕ) (hi : 1 ≤ i) :
      (⊤ : Subgroup (DihedralGroup n)).lowerCentralSeries i = zpowers (r 1 ^ 2 ^ i) := by
    have := gamma_dihedral n (i := i + 1) (by omega)
    simpa [gamma] using this
  have lcard (i : ℕ) : Nat.card (zpowers (r 1 ^ 2 ^ i : DihedralGroup n)) = n / n.gcd (2 ^ i) := by
    rw [Nat.card_zpowers, orderOf_pow, orderOf_r_one]
  have gcda (i : ℕ) (hi : a ≤ i) : n.gcd (2 ^ i) = 2 ^ a := by
    have e : (2 : ℕ) ^ i = 2 ^ a * 2 ^ (i - a) := by rw [← pow_add]; congr 1; omega
    rw [h, e, Nat.gcd_mul_left]
    have : Nat.Coprime m (2 ^ (i - a)) := (Nat.coprime_two_right.mpr hm).pow_right _
    rw [this.gcd_eq_one, mul_one]
  have nm : n / 2 ^ a = m := by rw [h, Nat.mul_div_cancel_left _ (by positivity)]
  have stable (i : ℕ) (hi : a ≤ i) :
      zpowers (r 1 ^ 2 ^ i : DihedralGroup n) = zpowers (r 1 ^ 2 ^ a) := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr ?_) (by rw [lcard, lcard, gcda i hi, gcda a le_rfl])
    have e : (2 : ℕ) ^ i = 2 ^ a * 2 ^ (i - a) := by rw [← pow_add]; congr 1; omega
    rw [e, pow_mul]
    exact pow_mem (mem_zpowers _) _
  have ndvd (i : ℕ) (hi : n ∣ 2 ^ i) : m = 1 ∧ a ≤ i := by
    have h1 : m ∣ 2 ^ i := dvd_trans (h ▸ dvd_mul_left m (2 ^ a)) hi
    have h2 : m = 1 :=
      Nat.Coprime.eq_one_of_dvd ((Nat.coprime_two_right.mpr hm).pow_right _) h1
    refine ⟨h2, ?_⟩
    rw [h, h2, mul_one] at hi
    exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp hi
  have up (i : ℕ) (hi : i ≤ a) (hs : ¬ (1 ≤ i ∧ n ∣ 2 ^ i)) :
      upperCentralSeries (DihedralGroup n) i = zpowers (r 1 ^ (n / 2 ^ i)) ∧
        Nat.card (upperCentralSeries (DihedralGroup n) i) = 2 ^ i := by
    have hdiv : 2 ^ i ∣ n := h ▸ (pow_dvd_pow 2 hi).mul_right m
    have e : n = 2 ^ i * (n / 2 ^ i) := (Nat.mul_div_cancel' hdiv).symm
    have := upper_eq_zpowers n i (n / 2 ^ i) e hs
    exact ⟨this, this ▸ card_zpowers_r_pow n _ _ e⟩
  refine ⟨⟨rfl, fun i hi => ⟨low i hi, by rw [low i hi, lcard]⟩, fun i hi ha => ?_⟩,
    ⟨rfl, fun h2 => ?_, fun _ h3 => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h3 h1 => ?_⟩,
    ?_, fun b hb e => ?_, fun e => ?_⟩
  · exact ⟨by rw [low i hi, stable i ha], by rw [lcard, gcda a le_rfl, nm]⟩
  · refine (upper_eq_top_iff n 1).mpr ⟨le_rfl, ?_⟩
    interval_cases n <;> norm_num
  · exact up i hi fun hc => by have := (ndvd i hc.2).1; omega
  · rcases hi.eq_or_lt with rfl | hlt
    · rfl
    have key (k : ZMod n) : (2 : ZMod n) ^ i * k = 0 ↔ (2 : ZMod n) ^ a * k = 0 := by
      have q (j : ℕ) : (2 : ZMod n) ^ j * k = 0 ↔ n ∣ 2 ^ j * k.val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]
      have q2 (j : ℕ) (hj : a ≤ j) (v : ℕ) : n ∣ 2 ^ j * v ↔ m ∣ v := by
        have e : (2 : ℕ) ^ j = 2 ^ a * 2 ^ (j - a) := by rw [← pow_add]; congr 1; omega
        rw [h, e, mul_assoc, Nat.mul_dvd_mul_iff_left (by positivity)]
        exact Nat.Coprime.dvd_mul_left ((Nat.coprime_two_right.mpr hm).pow_right _)
      rw [q, q, q2 i hi k.val, q2 a le_rfl k.val]
    ext g
    cases g with
    | r k => rw [(dihedral_upper n i).1, (dihedral_upper n a).1, key]
    | sr j =>
      rw [(dihedral_upper n i).2, (dihedral_upper n a).2, two_pow_eq_zero, two_pow_eq_zero]
      exact iff_of_false (fun hc => by have := (ndvd i hc.2).1; omega)
        (fun hc => by have := (ndvd a hc.2).1; omega)
  · have hna : n = 2 ^ a := by rw [h, h1, mul_one]
    have ha : 2 ≤ a := by
      by_contra hc
      have : (2 : ℕ) ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    refine ⟨ha, fun i hi => ?_, (upper_eq_top_iff n a).mpr ⟨by omega, hna ▸ dvd_rfl⟩⟩
    have := up i (by omega) fun hc => by have := (ndvd i hc.2).2; omega
    have e : n / 2 ^ i = 2 ^ (a - i) := by
      rw [hna, Nat.pow_div (by omega) two_pos]
    rwa [e] at this
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((upper_eq_top_iff n i).mp hi).2
      exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩
      exact ⟨b + 1, (upper_eq_top_iff n _).mpr ⟨by omega, hb ▸ pow_dvd_pow 2 (by omega)⟩⟩
  · refine ⟨(upper_eq_top_iff n b).mpr ⟨hb, e ▸ dvd_rfl⟩, fun i hi hc => ?_⟩
    have h2 := ((upper_eq_top_iff n i).mp hc).2
    rw [e] at h2
    have := (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp h2
    omega
  · refine ⟨(upper_eq_top_iff n 1).mpr ⟨le_rfl, by rw [e]; exact one_dvd _⟩, fun hc => ?_⟩
    have := ((upper_eq_top_iff n 0).mp hc).1
    omega

/-! ## Exercise 8 -/

/-- `x.grp.nilpotent.central-series.08.solution`. -/
theorem series_of_subgroups :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      -- (a)
      (∀ i, ((⊤ : Subgroup H).lowerCentralSeries i).map H.subtype ≤
        (⊤ : Subgroup G).lowerCentralSeries i) ∧
      -- (b)
      (∀ i, (upperCentralSeries G i).subgroupOf H ≤ upperCentralSeries H i) ∧
      -- (d)
      (∀ c, upperCentralSeries G c = ⊤ → upperCentralSeries H c = ⊤)) ∧
    -- (c)
    ((center (DihedralGroup 4)).subgroupOf (zpowers (r 1)) ≠
        center (zpowers (r 1 : DihedralGroup 4)) ∧
      center (DihedralGroup 4) ⊓ zpowers (r 1) = zpowers (r 1 ^ 2) ∧
      center (zpowers (r 1 : DihedralGroup 4)) = ⊤) := by
  constructor
  · intro G _ H
    have b : ∀ i, (upperCentralSeries G i).subgroupOf H ≤ upperCentralSeries H i := by
      intro i
      induction i with
      | zero =>
        intro x hx
        rw [upperCentralSeries_zero, mem_bot]
        rw [mem_subgroupOf, upperCentralSeries_zero, mem_bot] at hx
        exact Subtype.ext hx
      | succ i ih =>
        intro x hx
        rw [mem_upperCentralSeries_succ_iff]
        intro h
        apply ih
        exact mem_upperCentralSeries_succ_iff.mp (mem_subgroupOf.mp hx) (h : G)
    refine ⟨fun i => ?_, b, fun c hc => ?_⟩
    · induction i with
      | zero => exact le_top
      | succ i ih =>
        change map H.subtype ⁅(⊤ : Subgroup H).lowerCentralSeries i, ⊤⁆ ≤
          ⁅(⊤ : Subgroup G).lowerCentralSeries i, ⊤⁆
        rw [map_commutator]
        exact commutator_mono ih le_top
    · refine (eq_top_iff' _).mpr fun x => b c ?_
      rw [mem_subgroupOf, hc]; exact mem_top _
  · have hcomm : center (zpowers (r 1 : DihedralGroup 4)) = ⊤ := by
      refine (eq_top_iff' _).mpr fun x => mem_center_iff.mpr fun y => ?_
      exact (IsMulCommutative.is_comm.comm y x)
    have hz : center (DihedralGroup 4) = zpowers (r 1 ^ 2) := by
      rw [← upperCentralSeries_one]
      exact upper_eq_zpowers 4 1 2 (by norm_num) (by decide)
    refine ⟨?_, ?_, hcomm⟩
    · intro h
      have : (⟨r 1, mem_zpowers _⟩ : zpowers (r 1 : DihedralGroup 4)) ∈
          (center (DihedralGroup 4)).subgroupOf (zpowers (r 1)) := by
        rw [h, hcomm]; exact mem_top _
      have := mem_center_iff.mp (mem_subgroupOf.mp this) (sr 0)
      exact absurd this (by decide)
    · rw [hz, inf_eq_left, zpowers_le]
      exact pow_mem (mem_zpowers _) _

/-! ## Exercise 9 -/

/-- The restricted product of a family of groups. -/
def restricted {J : Type*} (G : J → Type*) [∀ j, Group (G j)] : Subgroup (∀ j, G j) where
  carrier := {f | {j | f j ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {a b} ha hb := (ha.union hb).subset fun j hj => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hj (by simp [h.1, h.2])
  inv_mem' {a} ha := ha.subset fun j hj => by simpa using hj

open Classical in
/-- `x.grp.nilpotent.central-series.09.solution`. -/
theorem products :
    -- (a), (b): every factor reaches, neither product does
    ((∀ k : ℕ, upperCentralSeries (DihedralGroup (2 ^ (k + 1))) (k + 1) = ⊤) ∧
      (∀ c, upperCentralSeries (∀ k : ℕ, DihedralGroup (2 ^ (k + 1))) c ≠ ⊤ ∧
        (⊤ : Subgroup (∀ k : ℕ, DihedralGroup (2 ^ (k + 1)))).lowerCentralSeries c ≠ ⊥) ∧
      (∀ c, upperCentralSeries (restricted fun k : ℕ => DihedralGroup (2 ^ (k + 1))) c ≠ ⊤ ∧
        (⊤ : Subgroup (restricted fun k : ℕ => DihedralGroup (2 ^ (k + 1)))).lowerCentralSeries c
          ≠ ⊥)) ∧
    -- (c)
    (∀ (J : Type*) (G : J → Type*) [∀ j, Group (G j)] (c : ℕ),
      (∀ j, upperCentralSeries (G j) c = ⊤) → upperCentralSeries (∀ j, G j) c = ⊤) := by
  have nt (c : ℕ) : upperCentralSeries (DihedralGroup (2 ^ (c + 1))) c ≠ ⊤ := by
    intro h
    have := (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp ((upper_eq_top_iff _ _).mp h).2
    omega
  have key (P : Type) [Group P] (c : ℕ) (f : P →* DihedralGroup (2 ^ (c + 1)))
      (hf : Function.Surjective f) :
      upperCentralSeries P c ≠ ⊤ ∧ (⊤ : Subgroup P).lowerCentralSeries c ≠ ⊥ := by
    have h1 : upperCentralSeries P c ≠ ⊤ := by
      intro h
      apply nt c
      refine top_le_iff.mp ?_
      have := upperCentralSeries.map hf c
      rwa [h, map_top_of_surjective f hf] at this
    exact ⟨h1, fun h => h1 (lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp h)⟩
  refine ⟨⟨fun k => (upper_eq_top_iff _ _).mpr ⟨by omega, dvd_rfl⟩, fun c => ?_, fun c => ?_⟩,
    fun J G _ c h => ?_⟩
  · exact key _ c (Pi.evalMonoidHom (fun k : ℕ => DihedralGroup (2 ^ (k + 1))) c)
      (Function.surjective_eval c)
  · refine key _ c ((Pi.evalMonoidHom (fun k : ℕ => DihedralGroup (2 ^ (k + 1))) c).comp
      (restricted _).subtype) fun y => ?_
    have one (j : ℕ) (hj : j ≠ c) :
        Pi.mulSingle (M := fun k : ℕ => DihedralGroup (2 ^ (k + 1))) c y j = 1 :=
      Function.update_of_ne hj _ _
    refine ⟨⟨Pi.mulSingle (M := fun k : ℕ => DihedralGroup (2 ^ (k + 1))) c y,
      (Set.finite_singleton c).subset fun j hj => ?_⟩, ?_⟩
    · by_contra hc
      exact hj (one j hc)
    · exact Pi.mulSingle_eq_same (M := fun k : ℕ => DihedralGroup (2 ^ (k + 1))) c y
  · have (i : ℕ) : ∀ f : ∀ j, G j, (∀ j, f j ∈ upperCentralSeries (G j) i) →
        f ∈ upperCentralSeries (∀ j, G j) i := by
      induction i with
      | zero =>
        intro f hf
        rw [upperCentralSeries_zero, mem_bot]
        funext j
        simpa [upperCentralSeries_zero] using hf j
      | succ i ih =>
        intro f hf
        rw [mem_upperCentralSeries_succ_iff]
        exact fun g => ih _ fun j => mem_upperCentralSeries_succ_iff.mp (hf j) (g j)
    exact (eq_top_iff' _).mpr fun f => this c f fun j => by rw [h j]; exact mem_top _

/-! ## Exercise 10 -/

lemma top_factor_not_cyclic (G : Type*) [Group G] (d : ℕ)
    (_ : upperCentralSeries G (d + 2) = ⊤) (h1 : upperCentralSeries G (d + 1) ≠ ⊤) :
    ¬ IsCyclic (G ⧸ upperCentralSeries G (d + 1)) := by
  intro hc
  apply h1
  obtain ⟨x0, hx0⟩ := hc.exists_generator
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x0
  refine (eq_top_iff' _).mpr fun g => mem_upperCentralSeries_succ_iff.mpr fun h => ?_
  let q := QuotientGroup.mk' (upperCentralSeries G d)
  have cz (z : G) (hz : z ∈ upperCentralSeries G (d + 1)) (w : G) : Commute (q z) (q w) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (mem_upperCentralSeries_succ_iff.mp hz w)
  have form (w : G) : ∃ t : ℤ, ∃ z ∈ upperCentralSeries G (d + 1), w = x ^ t * z := by
    obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (hx0 w)
    refine ⟨t, (x ^ t)⁻¹ * w, ?_, by group⟩
    exact QuotientGroup.eq.mp (by rw [QuotientGroup.mk_zpow]; exact ht)
  obtain ⟨s, z, hz, rfl⟩ := form g
  obtain ⟨t, z', hz', rfl⟩ := form h
  rw [← QuotientGroup.eq_one_iff]
  change q _ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, map_mul, map_mul, map_zpow,
    map_zpow]
  have a : Commute (q x ^ s) (q x ^ t) := (Commute.refl (q x)).zpow_zpow s t
  have b : Commute (q x ^ s) (q z') := by
    have := (cz z' hz' x).symm
    exact this.zpow_left s
  have c : Commute (q z) (q x ^ t) := (cz z hz x).zpow_right t
  exact (a.mul_right b).mul_left (c.mul_right (cz z hz z'))

/-- `x.grp.nilpotent.central-series.10.solution`. -/
theorem cyclic_factors :
    -- (a)
    (upperCentralSeries (DihedralGroup 8) 1 = zpowers (r 1 ^ 4) ∧
      upperCentralSeries (DihedralGroup 8) 2 = zpowers (r 1 ^ 2) ∧
      IsCyclic (upperCentralSeries (DihedralGroup 8) 2 ⧸
        (upperCentralSeries (DihedralGroup 8) 1).subgroupOf (upperCentralSeries (DihedralGroup 8) 2)) ∧
      Nat.card (upperCentralSeries (DihedralGroup 8) 2 ⧸
        (upperCentralSeries (DihedralGroup 8) 1).subgroupOf
          (upperCentralSeries (DihedralGroup 8) 2)) = 2) ∧
    -- (b) and (c)
    (∀ (G : Type*) [Group G] (c : ℕ), 2 ≤ c → upperCentralSeries G c = ⊤ →
      upperCentralSeries G (c - 1) ≠ ⊤ → ¬ IsCyclic (G ⧸ upperCentralSeries G (c - 1))) ∧
    -- class 1: the top factor can be cyclic
    (upperCentralSeries (Multiplicative (ZMod 2)) 1 = ⊤ ∧
      upperCentralSeries (Multiplicative (ZMod 2)) 0 ≠ ⊤ ∧
      IsCyclic (Multiplicative (ZMod 2) ⧸ upperCentralSeries (Multiplicative (ZMod 2)) 0)) := by
  have e1 : upperCentralSeries (DihedralGroup 8) 1 = zpowers (r 1 ^ 4) :=
    upper_eq_zpowers 8 1 4 (by norm_num) (by decide)
  have e2 : upperCentralSeries (DihedralGroup 8) 2 = zpowers (r 1 ^ 2) :=
    upper_eq_zpowers 8 2 2 (by norm_num) (by decide)
  have k1 : Nat.card (upperCentralSeries (DihedralGroup 8) 1) = 2 := by
    rw [e1]; exact card_zpowers_r_pow 8 4 2 (by norm_num)
  have k2 : Nat.card (upperCentralSeries (DihedralGroup 8) 2) = 4 := by
    rw [e2]; exact card_zpowers_r_pow 8 2 4 (by norm_num)
  have k : Nat.card (upperCentralSeries (DihedralGroup 8) 2 ⧸
        (upperCentralSeries (DihedralGroup 8) 1).subgroupOf
          (upperCentralSeries (DihedralGroup 8) 2)) = 2 := by
    have h := card_eq_card_quotient_mul_card_subgroup
      ((upperCentralSeries (DihedralGroup 8) 1).subgroupOf (upperCentralSeries (DihedralGroup 8) 2))
    rw [k2, Nat.card_congr (subgroupOfEquivOfLe
      (upperCentralSeries_mono (DihedralGroup 8) one_le_two)).toEquiv, k1] at h
    omega
  refine ⟨⟨e1, e2, ?_, k⟩, fun G _ c hc h2 h1 => ?_, ?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card k
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
    exact top_factor_not_cyclic G d h2 h1
  · rw [upperCentralSeries_one]
    exact CommGroup.center_eq_top
  · intro h
    have : Multiplicative.ofAdd (1 : ZMod 2) ∈
        upperCentralSeries (Multiplicative (ZMod 2)) 0 := h ▸ mem_top _
    rw [upperCentralSeries_zero, mem_bot] at this
    exact absurd this (by decide)
  · exact isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-! ## Exercise 11 -/

/-- `x.grp.nilpotent.central-series.11.solution`. -/
theorem pgroup_upper (p n : ℕ) [hp : Fact p.Prime] (G : Type*) [Group G]
    (hG : Nat.card G = p ^ n) :
    (∀ i, p ^ min i n ≤ Nat.card (upperCentralSeries G i)) ∧ upperCentralSeries G n = ⊤ := by
  have pp : 1 < p := hp.out.one_lt
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ (by omega))
  have pw (H : Subgroup G) : ∃ k, Nat.card H = p ^ k := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (hG ▸ H.card_subgroup_dvd_card)
    exact ⟨k, hk⟩
  have main : ∀ i, p ^ min i n ≤ Nat.card (upperCentralSeries G i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      by_cases htop : upperCentralSeries G i = ⊤
      · have : upperCentralSeries G (i + 1) = ⊤ :=
          top_le_iff.mp (htop ▸ upperCentralSeries_mono G i.le_succ)
        rw [this, card_top, hG]
        exact Nat.pow_le_pow_right (by omega) (min_le_right _ _)
      have hQ : IsPGroup p (G ⧸ upperCentralSeries G i) :=
        (IsPGroup.of_card hG).to_quotient _
      have : Nontrivial (G ⧸ upperCentralSeries G i) := by
        obtain ⟨g, hg⟩ : ∃ g, g ∉ upperCentralSeries G i := by
          by_contra h
          push Not at h
          exact htop ((eq_top_iff' _).mpr h)
        exact ⟨⟨QuotientGroup.mk g, 1, fun h => hg ((QuotientGroup.eq_one_iff _).mp h)⟩⟩
      have := hQ.center_nontrivial
      obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : center (G ⧸ upperCentralSeries G i))
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      have hx : x ∈ upperCentralSeries G (i + 1) := by
        rw [mem_upperCentralSeries_succ_iff]
        intro y
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' (upperCentralSeries G i) ⁅x, y⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact (mem_center_iff.mp hz (QuotientGroup.mk' _ y)).symm
      have hxn : x ∉ upperCentralSeries G i := by
        intro h
        exact hz1 (Subtype.ext ((QuotientGroup.eq_one_iff _).mpr h))
      have lt : Nat.card (upperCentralSeries G i) < Nat.card (upperCentralSeries G (i + 1)) := by
        refine lt_of_not_ge fun hle => hxn ?_
        rw [eq_of_le_of_card_ge (upperCentralSeries_mono G i.le_succ) hle]
        exact hx
      obtain ⟨a, ha⟩ := pw (upperCentralSeries G i)
      obtain ⟨b, hb⟩ := pw (upperCentralSeries G (i + 1))
      rw [ha, hb] at lt
      rw [ha] at ih
      rw [hb]
      have h1 := (Nat.pow_lt_pow_iff_right pp).mp lt
      have h2 := (Nat.pow_le_pow_iff_right pp).mp ih
      exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨main, eq_top_of_le_card _ ?_⟩
  have := main n
  rwa [min_self, ← hG] at this

/-! ## Exercise 13 -/

/-- The commutator `[x, g] = x⁻¹ g⁻¹ x g`. -/
def rc {G : Type*} [Group G] (x g : G) : G := x⁻¹ * g⁻¹ * x * g

lemma rc_mul {G : Type*} [Group G] (x g h : G) : rc x (g * h) = rc x h * (h⁻¹ * rc x g * h) := by
  simp only [rc]; group

lemma rc_eq_one {G : Type*} [Group G] (x g : G) : rc x g = 1 ↔ g * x = x * g := by
  have e : rc x g = (g * x)⁻¹ * (x * g) := by simp only [rc]; group
  rw [e, inv_mul_eq_one]

lemma mem_two_iff {G : Type*} [Group G] (x : G) :
    x ∈ upperCentralSeries G 2 ↔ ∀ g, rc x g ∈ center G := by
  have e (g : G) : rc x g = ⁅x⁻¹, g⁻¹⁆ := by rw [rc, commutatorElement_def, inv_inv, inv_inv]
  rw [← inv_mem_iff, mem_upperCentralSeries_succ_iff, upperCentralSeries_one]
  constructor
  · exact fun h g => e g ▸ h g⁻¹
  · intro h g
    have := h g⁻¹
    rwa [e, inv_inv] at this

lemma part_a {G : Type*} [Group G] (x : G) :
    x ∈ upperCentralSeries G 2 ↔ ∀ g h, rc x (g * h) = rc x g * rc x h := by
  rw [mem_two_iff]
  constructor
  · intro hx g h
    have h1 : h⁻¹ * rc x g * h = rc x g := by
      rw [mul_assoc, ← mem_center_iff.mp (hx g) h, inv_mul_cancel_left]
    rw [rc_mul, h1]
    exact (mem_center_iff.mp (hx g) (rc x h))
  · intro hom g
    refine mem_center_iff.mpr fun y => ?_
    -- `[x, g]` commutes with `h [h, x] = x⁻¹ h x` for every `h`
    have comm (h : G) : Commute (h * (rc x h)⁻¹) (rc x g) := by
      have h1 := (hom g h).symm.trans (rc_mul x g h)
      -- `h⁻¹ u h = v⁻¹ u v`
      have h2 : h⁻¹ * rc x g * h = (rc x h)⁻¹ * rc x g * rc x h := by
        rw [mul_assoc (rc x h)⁻¹, h1, inv_mul_cancel_left]
      have := congrArg (fun t => h * t * (rc x h)⁻¹) h2
      have e1 : h * (h⁻¹ * rc x g * h) * (rc x h)⁻¹ = rc x g * (h * (rc x h)⁻¹) := by group
      have e2 : h * ((rc x h)⁻¹ * rc x g * rc x h) * (rc x h)⁻¹ =
          h * (rc x h)⁻¹ * rc x g := by group
      simp only [e1, e2] at this
      exact this.symm
    have e : x * y * x⁻¹ * (rc x (x * y * x⁻¹))⁻¹ = y := by simp only [rc]; group
    exact e ▸ comm (x * y * x⁻¹)

lemma parts_bcd (G : Type u) [Group G] :
      (∀ x ∈ upperCentralSeries G 2, ∀ φ : G →* G, (∀ g, φ g = rc x g) →
        φ.range ≤ center G ∧ _root_.commutator G ≤ φ.ker) ∧
      (∃ f : (upperCentralSeries G 2 ⧸
          (upperCentralSeries G 1).subgroupOf (upperCentralSeries G 2)) →*
          (Group.Abelianization G →* center G), Function.Injective f ∧
        ∀ (x : upperCentralSeries G 2) (g : G),
          (f (QuotientGroup.mk x) (Group.Abelianization.of g) : G) = rc (x : G) g) ∧
      (_root_.commutator G = ⊤ → upperCentralSeries G 2 = upperCentralSeries G 1) ∧
      (Finite (Group.Abelianization G) → Finite (center G) →
        Nat.Coprime (Nat.card (Group.Abelianization G)) (Nat.card (center G)) →
        upperCentralSeries G 2 = upperCentralSeries G 1) := by
  let φ (x : upperCentralSeries G 2) : G →* center G :=
    MonoidHom.mk' (fun g => ⟨rc (x : G) g, (mem_two_iff _).mp x.2 g⟩)
      (fun g h => Subtype.ext ((part_a _).mp x.2 g h))
  let F : upperCentralSeries G 2 →* (Group.Abelianization G →* center G) :=
    MonoidHom.mk' (fun x => Group.Abelianization.lift (φ x)) (fun x y => by
      refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g => Subtype.ext ?_)
      change rc ((x : G) * y) g = rc (x : G) g * rc (y : G) g
      have e : rc ((x : G) * y) g = (y : G)⁻¹ * rc (x : G) g * y * rc (y : G) g := by
        simp only [rc]; group
      have h1 : (y : G)⁻¹ * rc (x : G) g * y = rc (x : G) g := by
        rw [mul_assoc, ← mem_center_iff.mp ((mem_two_iff _).mp x.2 g) y, inv_mul_cancel_left]
      rw [e, h1])
  have ker : F.ker = (upperCentralSeries G 1).subgroupOf (upperCentralSeries G 2) := by
    ext x
    rw [MonoidHom.mem_ker, mem_subgroupOf, upperCentralSeries_one, mem_center_iff]
    constructor
    · intro h g
      have := congrArg (fun ψ : Group.Abelianization G →* center G => (ψ (Group.Abelianization.of g) : G)) h
      exact (rc_eq_one _ _).mp this
    · intro h
      refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g => Subtype.ext ?_)
      exact (rc_eq_one _ _).mpr (h g)
  let f := (QuotientGroup.kerLift F).comp (QuotientGroup.quotientMulEquivOfEq ker.symm).toMonoidHom
  have finj : Function.Injective f :=
    (QuotientGroup.kerLift_injective F).comp (QuotientGroup.quotientMulEquivOfEq ker.symm).injective
  have eq_of (h : F = 1) : upperCentralSeries G 2 = upperCentralSeries G 1 := by
    refine le_antisymm (fun x hx => ?_) (upperCentralSeries_mono G one_le_two)
    have : (⟨x, hx⟩ : upperCentralSeries G 2) ∈ F.ker := by
      rw [MonoidHom.mem_ker, h, MonoidHom.one_apply]
    rw [ker] at this
    exact this
  refine ⟨fun x hx ψ hψ => ⟨?_, fun g hg => ?_⟩, ⟨f, finj, fun x g => rfl⟩, fun h => ?_,
    fun _ _ hcop => ?_⟩
  · rintro _ ⟨g, rfl⟩
    rw [hψ]; exact (mem_two_iff _).mp hx g
  · have : (center G).subtype.comp (φ ⟨x, hx⟩) = ψ := MonoidHom.ext fun g => (hψ g).symm
    have h1 := Group.Abelianization.commutator_le_ker (φ ⟨x, hx⟩) hg
    rw [MonoidHom.mem_ker] at h1 ⊢
    rw [← this, MonoidHom.comp_apply, h1, map_one]
  · apply eq_of
    refine MonoidHom.ext fun x => MonoidHom.ext fun a => ?_
    have : Subsingleton (Group.Abelianization G) := by
      change Subsingleton (G ⧸ _root_.commutator G)
      rw [h]; exact QuotientGroup.subsingleton_quotient_top
    rw [Subsingleton.elim a 1]; simp
  · apply eq_of
    refine MonoidHom.ext fun x => MonoidHom.ext fun a => ?_
    change F x a = 1
    rw [← orderOf_eq_one_iff]
    refine Nat.eq_one_of_dvd_coprimes hcop ?_ (orderOf_dvd_natCard _)
    exact (orderOf_map_dvd (F x) a).trans (orderOf_dvd_natCard a)

/-- `x.grp.nilpotent.central-series.13.solution`. -/
theorem commutator_maps :
    (∀ (G : Type u) [Group G],
      -- (a)
      (∀ x : G, x ∈ upperCentralSeries G 2 ↔ ∀ g h, rc x (g * h) = rc x g * rc x h) ∧
      -- (b)
      (∀ x ∈ upperCentralSeries G 2, ∀ φ : G →* G, (∀ g, φ g = rc x g) →
        φ.range ≤ center G ∧ _root_.commutator G ≤ φ.ker) ∧
      -- (c)
      (∃ f : (upperCentralSeries G 2 ⧸
          (upperCentralSeries G 1).subgroupOf (upperCentralSeries G 2)) →*
          (Group.Abelianization G →* center G), Function.Injective f ∧
        ∀ (x : upperCentralSeries G 2) (g : G),
          (f (QuotientGroup.mk x) (Group.Abelianization.of g) : G) = rc (x : G) g) ∧
      -- (d)
      (_root_.commutator G = ⊤ → upperCentralSeries G 2 = upperCentralSeries G 1) ∧
      (Finite (Group.Abelianization G) → Finite (center G) →
        Nat.Coprime (Nat.card (Group.Abelianization G)) (Nat.card (center G)) →
        upperCentralSeries G 2 = upperCentralSeries G 1)) ∧
    -- the example
    (Nat.card (Group.Abelianization (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = 3 ∧
      Nat.card (center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = 2 ∧
      ∀ i, 1 ≤ i → upperCentralSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) i =
        center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) := by
  refine ⟨fun G _ => ⟨part_a, parts_bcd G⟩, ?_⟩
  let S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
  have hS : Nat.card S = 24 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hz : Nat.card (center S) = 2 := by
    have : ∀ x : S, (∀ y : S, y * x = x * y) ↔ x = 1 ∨ x = -1 := by decide +kernel
    have e : (center S : Set S) = {1, -1} := by
      ext x; rw [SetLike.mem_coe, mem_center_iff, this]; rfl
    rw [← SetLike.coe_sort_coe, e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  let Q : Subgroup S :=
    { carrier := {x | x ^ 4 = 1}
      one_mem' := one_pow _
      mul_mem' := fun {a b} ha hb => by
        have : ∀ a b : S, a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel
        exact this a b ha hb
      inv_mem' := fun {a} (ha : a ^ 4 = 1) => by
        change a⁻¹ ^ 4 = 1
        rw [inv_pow, ha, inv_one] }
  have hQn : Q.Normal := ⟨fun x (hx : x ^ 4 = 1) g => by
    change (g * x * g⁻¹) ^ 4 = 1
    rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩
  have hQ : Nat.card Q = 8 := by
    change Nat.card {x : S // x ^ 4 = 1} = 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hQq : Nat.card (S ⧸ Q) = 3 := by
    have := card_eq_card_quotient_mul_card_subgroup Q
    rw [hS, hQ] at this; omega
  have hcomm : _root_.commutator S = Q := by
    apply le_antisymm
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := isCyclic_of_prime_card hQq
      rw [_root_.commutator_def]
      refine commutator_le.mpr fun a _ b _ => ?_
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' Q ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      let := IsCyclic.commGroup (α := S ⧸ Q)
      exact mul_comm _ _
    · intro x (hx : x ^ 4 = 1)
      have : ∀ x : S, x ^ 4 = 1 → ∃ a b : S, a * b * a⁻¹ * b⁻¹ = x := by decide +kernel
      obtain ⟨a, b, rfl⟩ := this x hx
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top a) (mem_top b)
  have hab : Nat.card (Group.Abelianization S) = 3 := by
    change Nat.card (S ⧸ _root_.commutator S) = 3
    rw [← index_eq_card, hcomm, index_eq_card, hQq]
  refine ⟨hab, hz, fun i hi => ?_⟩
  have two : upperCentralSeries S 2 = upperCentralSeries S 1 :=
    (parts_bcd S).2.2.2 inferInstance inferInstance (by rw [hab, hz]; decide)
  induction i, hi using Nat.le_induction with
  | base => exact upperCentralSeries_one S
  | succ i hi ih =>
    rw [← upperCentralSeries_one] at ih ⊢
    rw [← two]
    ext x
    rw [mem_upperCentralSeries_succ_iff, mem_upperCentralSeries_succ_iff, ih]

/-! ## Exercise 7 -/

/-- `x.grp.nilpotent.central-series.07.solution`. -/
theorem second_centre :
    -- steps (1) to (4) and (6)
    (∀ (G : Type*) [Group G],
      (∀ a ∈ upperCentralSeries G 1, ∀ b ∈ upperCentralSeries G 1, a * b = b * a) ∧
      (∀ x ∈ upperCentralSeries G 2, ∀ y ∈ upperCentralSeries G 2,
        rc x y ∈ upperCentralSeries G 1) ∧
      (∀ x ∈ upperCentralSeries G 2, ∀ y ∈ upperCentralSeries G 2, ∀ y' ∈ upperCentralSeries G 2,
        rc x (y * y') = rc x y * rc x y') ∧
      (∀ x ∈ upperCentralSeries G 2, ∀ z ∈ upperCentralSeries G 1, rc x z = 1) ∧
      (∀ x ∈ upperCentralSeries G 2, ∃ ψ : (upperCentralSeries G 2 ⧸
          (upperCentralSeries G 1).subgroupOf (upperCentralSeries G 2)) →* center G,
        ∀ y : upperCentralSeries G 2, (ψ (QuotientGroup.mk y) : G) = rc x y) ∧
      -- step (5) is right for a generator
      (∀ x0 : upperCentralSeries G 2,
        zpowers (QuotientGroup.mk x0 : upperCentralSeries G 2 ⧸
          (upperCentralSeries G 1).subgroupOf (upperCentralSeries G 2)) = ⊤ →
        (∀ y ∈ upperCentralSeries G 2, (x0 : G) * y = y * x0) ∧
        (∀ a ∈ upperCentralSeries G 2, ∀ b ∈ upperCentralSeries G 2, a * b = b * a))) ∧
    -- the witnesses
    (upperCentralSeries (DihedralGroup 4) 2 = ⊤ ∧
      (¬ ∀ a ∈ upperCentralSeries (DihedralGroup 4) 2,
          ∀ b ∈ upperCentralSeries (DihedralGroup 4) 2, a * b = b * a) ∧
      Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 4 ∧
      (∀ q : DihedralGroup 4 ⧸ center (DihedralGroup 4), q ^ 2 = 1) ∧
      ¬ IsCyclic (DihedralGroup 4 ⧸ center (DihedralGroup 4)) ∧
      center (DihedralGroup 4) = zpowers (r 1 ^ 2)) ∧
    (upperCentralSeries (QuaternionGroup 2) 2 = ⊤ ∧
      (¬ ∀ a ∈ upperCentralSeries (QuaternionGroup 2) 2,
          ∀ b ∈ upperCentralSeries (QuaternionGroup 2) 2, a * b = b * a) ∧
      Nat.card (QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) = 4 ∧
      (∀ q : QuaternionGroup 2 ⧸ center (QuaternionGroup 2), q ^ 2 = 1) ∧
      ¬ IsCyclic (QuaternionGroup 2 ⧸ center (QuaternionGroup 2))) ∧
    -- groups of order at most 7
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 7 →
      (∀ a ∈ upperCentralSeries G 2, ∀ b ∈ upperCentralSeries G 2, a * b = b * a) ∧
      ((¬ ∀ a b : G, a * b = b * a) → upperCentralSeries G 2 = ⊥)) ∧
    -- in `D₈` the quotient is cyclic and `x = r ^ 4` does not generate it
    (IsCyclic (upperCentralSeries (DihedralGroup 8) 2 ⧸
        (upperCentralSeries (DihedralGroup 8) 1).subgroupOf (upperCentralSeries (DihedralGroup 8) 2)) ∧
      ∃ x : upperCentralSeries (DihedralGroup 8) 2, (x : DihedralGroup 8) = r 1 ^ 4 ∧
        zpowers (QuotientGroup.mk x : upperCentralSeries (DihedralGroup 8) 2 ⧸
          (upperCentralSeries (DihedralGroup 8) 1).subgroupOf
            (upperCentralSeries (DihedralGroup 8) 2)) ≠ ⊤) := by
  have noncyc (G : Type) [Group G] [Finite G] (h4 : Nat.card (G ⧸ center G) = 4)
      (h2 : ∀ q : G ⧸ center G, q ^ 2 = 1) : ¬ IsCyclic (G ⧸ center G) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have o : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, h4]
    have := orderOf_dvd_of_pow_eq_one (h2 g)
    rw [o] at this
    omega
  have sq (G : Type) [Group G] (h : ∀ g : G, ∀ y, y * g ^ 2 = g ^ 2 * y) :
      ∀ q : G ⧸ center G, q ^ 2 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_center_iff]
    exact h g
  refine ⟨fun G _ => ?_, ?_, ?_, ?_, ?_⟩
  · have s2 : ∀ x ∈ upperCentralSeries G 2, ∀ y : G, rc x y ∈ upperCentralSeries G 1 := by
      intro x hx y
      rw [upperCentralSeries_one]
      exact (mem_two_iff x).mp hx y
    have s4 : ∀ x ∈ upperCentralSeries G 2, ∀ z ∈ upperCentralSeries G 1, rc x z = 1 := by
      intro x _ z hz
      rw [upperCentralSeries_one] at hz
      exact (rc_eq_one _ _).mpr (mem_center_iff.mp hz x).symm
    have s3 (x) (hx : x ∈ upperCentralSeries G 2) (y y' : G) :
        rc x (y * y') = rc x y * rc x y' := (part_a x).mp hx y y'
    refine ⟨fun a ha b _ => ?_, fun x hx y _ => s2 x hx y, fun x hx y _ y' _ => s3 x hx y y', s4,
      fun x hx => ?_, fun x0 hgen => ?_⟩
    · rw [upperCentralSeries_one] at ha
      exact (mem_center_iff.mp ha b).symm
    · let φ : upperCentralSeries G 2 →* center G :=
        MonoidHom.mk' (fun y => ⟨rc x y, (mem_two_iff _).mp hx y⟩)
          (fun y y' => Subtype.ext (s3 x hx y y'))
      refine ⟨QuotientGroup.lift _ φ fun z hz => Subtype.ext ?_, fun y => rfl⟩
      exact s4 x hx z (mem_subgroupOf.mp hz)
    · have form (y : G) (hy : y ∈ upperCentralSeries G 2) :
          ∃ t : ℤ, ∃ z ∈ center G, y = (x0 : G) ^ t * z := by
        have : (QuotientGroup.mk ⟨y, hy⟩ : upperCentralSeries G 2 ⧸
            (upperCentralSeries G 1).subgroupOf (upperCentralSeries G 2)) ∈
            zpowers (QuotientGroup.mk x0) := hgen ▸ mem_top _
        obtain ⟨t, ht⟩ := mem_zpowers_iff.mp this
        rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, mem_subgroupOf,
          upperCentralSeries_one] at ht
        exact ⟨t, _, ht, by push_cast; group⟩
      refine ⟨fun y hy => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨t, z, hz, rfl⟩ := form y hy
        exact (Commute.mul_right ((Commute.refl (x0 : G)).zpow_right t)
          (mem_center_iff.mp hz x0)).eq
      · obtain ⟨s, z, hz, rfl⟩ := form a ha
        obtain ⟨t, w, hw, rfl⟩ := form b hb
        have hz' (g : G) : Commute g z := mem_center_iff.mp hz g
        have hw' (g : G) : Commute g w := mem_center_iff.mp hw g
        exact (Commute.mul_left
          (Commute.mul_right ((Commute.refl (x0 : G)).zpow_zpow s t) (hw' _))
          (Commute.mul_right (hz' _).symm (hw' z))).eq
  · have top : upperCentralSeries (DihedralGroup 4) 2 = ⊤ :=
      (upper_eq_top_iff 4 2).mpr ⟨by norm_num, by norm_num⟩
    have zc : center (DihedralGroup 4) = zpowers (r 1 ^ 2) := by
      rw [← upperCentralSeries_one]
      exact upper_eq_zpowers 4 1 2 (by norm_num) (by decide)
    have c4 : Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 4 := by
      have h := card_eq_card_quotient_mul_card_subgroup (center (DihedralGroup 4))
      have k : Nat.card (center (DihedralGroup 4)) = 2 := by
        rw [zc]; exact card_zpowers_r_pow 4 2 2 (by norm_num)
      rw [k, nat_card] at h; omega
    have s2 : ∀ q : DihedralGroup 4 ⧸ center (DihedralGroup 4), q ^ 2 = 1 := sq _ (by decide)
    refine ⟨top, fun h => ?_, c4, s2, noncyc _ c4 s2, zc⟩
    have := h (r 1) (top ▸ mem_top _) (sr 0) (top ▸ mem_top _)
    exact absurd this (by decide)
  · have top : upperCentralSeries (QuaternionGroup 2) 2 = ⊤ := by
      refine (eq_top_iff' _).mpr fun x => ?_
      rw [mem_two_iff]
      intro g
      rw [mem_center_iff]
      revert x g
      unfold rc
      decide
    have c4 : Nat.card (QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) = 4 := by
      have h := card_eq_card_quotient_mul_card_subgroup (center (QuaternionGroup 2))
      have k : Nat.card (center (QuaternionGroup 2)) = 2 := by
        have : ∀ x : QuaternionGroup 2, (∀ y, y * x = x * y) ↔ x = 1 ∨ x = .a 2 := by decide
        have e : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, .a 2} := by
          ext x; rw [SetLike.mem_coe, mem_center_iff, this]; rfl
        rw [← SetLike.coe_sort_coe, e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
      have o : Nat.card (QuaternionGroup 2) = 8 := by
        rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
      rw [k, o] at h; omega
    have s2 : ∀ q : QuaternionGroup 2 ⧸ center (QuaternionGroup 2), q ^ 2 = 1 := sq _ (by decide)
    refine ⟨top, fun h => ?_, c4, s2, noncyc _ c4 s2⟩
    have := h (.a 1) (top ▸ mem_top _) (.xa 0) (top ▸ mem_top _)
    exact absurd this (by decide)
  · intro G _ _ h7
    have main : (∀ a b : G, a * b = b * a) ∨ center G = ⊥ := by
      by_cases hc : IsCyclic (G ⧸ center G)
      · have := (QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
          (by rw [QuotientGroup.ker_mk'])
        exact .inl fun a b => this.is_comm.comm a b
      · right
        have h := card_eq_card_quotient_mul_card_subgroup (center G)
        have q4 : 4 ≤ Nat.card (G ⧸ center G) := by
          by_contra hq
          have pos : 0 < Nat.card (G ⧸ center G) := Nat.card_pos
          have : Nat.card (G ⧸ center G) = 1 ∨ Nat.card (G ⧸ center G) = 2 ∨
              Nat.card (G ⧸ center G) = 3 := by omega
          rcases this with e | e | e
          · have := (Nat.card_eq_one_iff_unique.mp e).1
            exact hc inferInstance
          · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            exact hc (isCyclic_of_prime_card e)
          · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
            exact hc (isCyclic_of_prime_card e)
        refine card_eq_one.mp ?_
        have pos : 0 < Nat.card (center G) := Nat.card_pos
        by_contra hne
        have : 4 * 2 ≤ Nat.card (G ⧸ center G) * Nat.card (center G) :=
          Nat.mul_le_mul q4 (by omega)
        omega
    have bot (hz : center G = ⊥) : upperCentralSeries G 2 = ⊥ := by
      refine (eq_bot_iff_forall _).mpr fun x hx => ?_
      have : x ∈ center G := mem_center_iff.mpr fun g => by
        have h := (mem_two_iff x).mp hx g
        rw [hz, mem_bot, rc_eq_one] at h
        exact h
      rwa [hz, mem_bot] at this
    refine ⟨fun a ha b _ => ?_, fun hn => bot (main.resolve_left hn)⟩
    rcases main with h | h
    · exact h a b
    · rw [bot h, mem_bot] at ha
      rw [ha, one_mul, mul_one]
  · have e1 := (cyclic_factors.{0}).1
    refine ⟨e1.2.2.1, ⟨⟨r 1 ^ 4, ?_⟩, rfl, ?_⟩⟩
    · rw [e1.2.1]
      exact mem_zpowers_iff.mpr ⟨2, by decide⟩
    · intro h
      have hx : (QuotientGroup.mk ⟨r 1 ^ 4, by
          rw [e1.2.1]; exact mem_zpowers_iff.mpr ⟨2, by decide⟩⟩ :
          upperCentralSeries (DihedralGroup 8) 2 ⧸
          (upperCentralSeries (DihedralGroup 8) 1).subgroupOf
            (upperCentralSeries (DihedralGroup 8) 2)) = 1 := by
        rw [QuotientGroup.eq_one_iff, mem_subgroupOf]
        exact (SetLike.ext_iff.mp e1.1 _).mpr (mem_zpowers _)
      rw [hx, zpowers_one_eq_bot] at h
      have k := e1.2.2.2
      have h2 := congrArg (fun H : Subgroup (upperCentralSeries (DihedralGroup 8) 2 ⧸
          (upperCentralSeries (DihedralGroup 8) 1).subgroupOf
            (upperCentralSeries (DihedralGroup 8) 2)) => Nat.card H) h
      simp only [card_bot, card_top] at h2
      omega

end Arche.Lessons.Sol.L6.B16
