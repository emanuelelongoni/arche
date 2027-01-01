import Mathlib

/-! Certificate of `x.grp.homs.aut-of-cyclic.12.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.MinusOneSquare

/-- In a finite cyclic group there is at most one element of order `2`. -/
private lemma eq_of_orderOf_eq_two {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) : a = b := by
  have hcarda : Nat.card (Subgroup.zpowers a) = 2 := by
    rw [Nat.card_zpowers, ha]
  have hcardb : Nat.card (Subgroup.zpowers b) = 2 := by
    rw [Nat.card_zpowers, hb]
  have hEq : Subgroup.zpowers a = Subgroup.zpowers b :=
    (IsCyclic.subgroup_eq_iff_card_eq (G := G) (H := Subgroup.zpowers a)
      (K := Subgroup.zpowers b)).mpr (hcarda.trans hcardb.symm)
  have ha_mem : a ∈ Subgroup.zpowers b := hEq ▸ Subgroup.mem_zpowers a
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha_mem
  have hmod := zpow_mod_orderOf b k
  rw [hb] at hmod
  have hcases : k % ((2 : ℕ) : ℤ) = 0 ∨ k % ((2 : ℕ) : ℤ) = 1 := by
    simpa using Int.emod_two_eq_zero_or_one k
  rcases hcases with h0 | h1
  · rw [h0] at hmod
    have hk1 : b ^ k = 1 := by
      simpa using hmod.symm
    have ha1 : a = 1 := hk.symm.trans hk1
    rw [ha1] at ha
    simp at ha
  · rw [h1] at hmod
    have hk1 : b ^ k = b := by
      simpa using hmod.symm
    exact hk.symm.trans hk1

/-- In a finite cyclic group, an element `m` of order `2` is a square iff
`4` divides the order of the group. -/
private lemma cyclic_exists_sq_eq_order_two_iff
    {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {m : G} (hm : orderOf m = 2) :
    (∃ u : G, u ^ 2 = m) ↔ 4 ∣ Nat.card G := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu2ne : u ^ 2 ≠ 1 := by
      intro h
      rw [h] at hm
      simp at hm
    have hu4 : u ^ 4 = 1 := by
      have h := pow_orderOf_eq_one (u ^ 2)
      rw [hm] at h
      calc u ^ 4 = u ^ (2 * 2) := by norm_num
        _ = (u ^ 2) ^ 2 := by rw [pow_mul]
        _ = 1 := h
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hdvd2 : orderOf u ∣ 2 ^ 2 := by simpa using hdvd
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    interval_cases k
    · have huord : orderOf u = 1 := by simpa using hk
      have hu1 : u = 1 := orderOf_eq_one_iff.mp huord
      exact False.elim (hu2ne (by simp [hu1]))
    · have huord : orderOf u = 2 := by simpa using hk
      have hu2 : u ^ 2 = 1 := by
        rw [← huord]
        exact pow_orderOf_eq_one u
      exact False.elim (hu2ne hu2)
    · have huord : orderOf u = 4 := by simpa using hk
      rw [← huord]
      exact orderOf_dvd_natCard u
  · intro h4
    obtain ⟨c, hc⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
      (inferInstance : IsCyclic G)
    have hordiv : 4 ∣ orderOf c := by rwa [hc]
    let u := c ^ (orderOf c / 4)
    have hord_u : orderOf u = 4 :=
      orderOf_pow_orderOf_div (orderOf_pos c).ne' hordiv
    have hord_u2 : orderOf (u ^ 2) = 2 := by
      rw [orderOf_pow (n := 2), hord_u]
      norm_num
    exact ⟨u, eq_of_orderOf_eq_two hord_u2 hm⟩

/-- `-1` is a square modulo `n` iff it is the square of a unit in `ZMod n`. -/
private lemma exists_int_sq_modEq_neg_one_iff (n : ℕ) :
    (∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD n]) ↔ ∃ u : (ZMod n)ˣ, u ^ 2 = -1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (x : ZMod n) ^ 2 = (-1 : ZMod n) := by
      have h := (ZMod.intCast_eq_intCast_iff (x ^ 2) (-1) n).mpr hx
      simpa using h
    let u : (ZMod n)ˣ :=
      ⟨(x : ZMod n), -(x : ZMod n),
        by rw [mul_neg, ← pow_two, hx']; simp,
        by rw [neg_mul, ← pow_two, hx']; simp⟩
    refine ⟨u, ?_⟩
    ext
    simp [u, hx']
  · rintro ⟨u, hu⟩
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (u : ZMod n)
    refine ⟨x, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff (x ^ 2) (-1) n]
    have hxu : (x : ZMod n) = (u : ZMod n) := hx
    have hsq : (x : ZMod n) ^ 2 = (-1 : ZMod n) := by
      rw [hxu]
      simpa using congrArg (fun v : (ZMod n)ˣ => (v : ZMod n)) hu
    simpa using hsq

/-- Odd squares are `1` modulo `4`. -/
private lemma odd_sq_modEq_one (x : ℤ) (hx : Odd x) : x ^ 2 ≡ 1 [ZMOD 4] := by
  obtain ⟨k, rfl⟩ := hx
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * (k + 1)), ?_⟩
  ring

/-- `-1` is not a square modulo `4`. -/
private lemma not_sq_modEq_neg_one_four : ¬ ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD 4] := by
  rintro ⟨x, hx⟩
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' x
  · rw [hk] at hx
    have h0 : (2 * k) ^ 2 ≡ 0 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(k ^ 2), ?_⟩
      ring
    have hcontra : (0 : ℤ) ≡ -1 [ZMOD 4] := h0.symm.trans hx
    rw [Int.ModEq] at hcontra
    norm_num at hcontra
  · rw [hk] at hx
    have h1 : (2 * k + 1) ^ 2 ≡ 1 [ZMOD 4] :=
      odd_sq_modEq_one (2 * k + 1) ⟨k, rfl⟩
    have hcontra : (1 : ℤ) ≡ -1 [ZMOD 4] := h1.symm.trans hx
    rw [Int.ModEq] at hcontra
    norm_num at hcontra

/-- Exercise 38: for an odd prime `p` and `e ≥ 1`, `-1` is a square modulo
`p ^ e` iff `p ≡ 1 (mod 4)`; for `p = 2`, `-1` is a square mod `2` but not
mod `4`, since odd squares are `1` mod `4`. -/
theorem main :
    (∀ (p e : ℕ), p.Prime → p ≠ 2 → 1 ≤ e →
      ((∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD (p ^ e : ℕ)]) ↔ p ≡ 1 [MOD 4])) ∧
    (∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD 2]) ∧
    (¬ ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD 4]) ∧
    (∀ x : ℤ, Odd x → x ^ 2 ≡ 1 [ZMOD 4]) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p e hp hp2 he
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp_le : p ≤ p ^ e := by
      simpa using Nat.pow_le_pow_right hp.pos he
    have hge3 : 1 < p ^ e := lt_of_lt_of_le (by decide : 1 < 3) (le_trans hp3 hp_le)
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    haveI : Fact (1 < p ^ e) := ⟨hge3⟩
    letI : IsCyclic (ZMod (p ^ e))ˣ :=
      ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    have hcard : Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      have htot := Nat.totient_prime_pow_succ hp (e - 1)
      rwa [Nat.sub_add_cancel he] at htot
    have hchar : ringChar (ZMod (p ^ e)) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    have hm : orderOf (-1 : (ZMod (p ^ e))ˣ) = 2 := by
      rw [Units.orderOf_neg_one]
      simp [hchar]
    rw [exists_int_sq_modEq_neg_one_iff,
      cyclic_exists_sq_eq_order_two_iff (m := (-1 : (ZMod (p ^ e))ˣ)) hm, hcard]
    constructor
    · intro h4
      have hpodd : Odd p := hp.odd_iff.mpr hp3
      have hcop2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hpodd
      have hcop4p : Nat.Coprime 4 p := by
        have h := hcop2.pow_left 2
        simpa using h
      have hcop : Nat.Coprime 4 (p ^ (e - 1)) := hcop4p.pow_right (e - 1)
      have hdvd : 4 ∣ p - 1 := hcop.dvd_mul_left.mp h4
      exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hdvd).symm
    · intro hpmod
      have hdvd : 4 ∣ p - 1 :=
        (Nat.modEq_iff_dvd' hp.one_lt.le).mp hpmod.symm
      exact dvd_mul_of_dvd_right hdvd (p ^ (e - 1))
  · refine ⟨1, ?_⟩
    norm_num
  · exact not_sq_modEq_neg_one_four
  · intro x hx
    exact odd_sq_modEq_one x hx

end Arche.Lessons.EasyPieces.MinusOneSquare
