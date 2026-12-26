import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Arche.Lessons.First.W8Division.Congruences

/-! Which classes modulo a prime are `n`-th powers (`nt.remainders.power-classes`), and the equation
`y⁵ = x² + 4`, which the moduli `1, …, 10` do not exclude and the modulus `11` does
(`nt.remainders.eg-eleven`). -/

namespace Arche.Lessons.Next.N5Remainders.PowerClasses
open Finset
open Arche.Lessons.First.W8Division.Congruences (linear_congruence)

/-! ### Every nonzero class is a power of one class -/

/-- A primitive root: its powers are the nonzero classes, and two powers agree exactly if the
exponents are congruent modulo `p - 1`. -/
lemma primitive_root (p : ℕ) [Fact p.Prime] : ∃ g : (ZMod p)ˣ,
    (∀ c : ZMod p, c ≠ 0 → ∃ t : ℤ, c = ((g ^ t : (ZMod p)ˣ) : ZMod p)) ∧
    ∀ i j : ℤ, ((g ^ i : (ZMod p)ˣ) : ZMod p) = ((g ^ j : (ZMod p)ˣ) : ZMod p) ↔
      i ≡ j [ZMOD (p - 1 : ℕ)] := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have o : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨g, fun c hc => ?_, fun i j => ?_⟩
  · obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 c hc))
    exact ⟨t, by rw [ht]; rfl⟩
  · rw [Units.val_inj, zpow_eq_zpow_iff_modEq, o]

section steps
variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
  (all : ∀ c : ZMod p, c ≠ 0 → ∃ t : ℤ, c = ((g ^ t : (ZMod p)ˣ) : ZMod p))
  (same : ∀ i j : ℤ, ((g ^ i : (ZMod p)ˣ) : ZMod p) = ((g ^ j : (ZMod p)ˣ) : ZMod p) ↔
      i ≡ j [ZMOD (p - 1 : ℕ)])
include same

/-- Step 1. `g^s` is an `n`-th root of `g^t` exactly if `n s ≡ t` modulo `p - 1`. -/
lemma step1 (n : ℕ) (s t : ℤ) :
    ((g ^ s : (ZMod p)ˣ) : ZMod p) ^ n = ((g ^ t : (ZMod p)ˣ) : ZMod p) ↔
      (n : ℤ) * s ≡ t [ZMOD (p - 1 : ℕ)] := by
  rw [← same, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm s]

include all

/-- Step 2, solvability. -/
lemma step2_solvable {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (∃ x : ZMod p, x ^ n = ((g ^ t : (ZMod p)ˣ) : ZMod p)) ↔ ((n.gcd (p - 1) : ℕ) : ℤ) ∣ t := by
  have hm : (1 : ℤ) ≤ (p - 1 : ℕ) := by
    have := (Fact.out : p.Prime).two_le
    omega
  have h := (linear_congruence hm t (n : ℤ)).1
  rw [Int.gcd_natCast_natCast] at h
  rw [← h]
  constructor
  · rintro ⟨x, hx⟩
    have x0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hx
      exact (g ^ t).ne_zero hx.symm
    obtain ⟨s, rfl⟩ := all x x0
    exact ⟨s, (step1 same n s t).mp hx⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, (step1 same n s t).mpr hs⟩

/-- Step 2, the number of solutions. -/
lemma step2_count {n : ℕ} (hn : 1 ≤ n) (t : ℤ) (ht : ((n.gcd (p - 1) : ℕ) : ℤ) ∣ t) :
    (univ.filter fun x : ZMod p => x ^ n = ((g ^ t : (ZMod p)ˣ) : ZMod p)).card
      = n.gcd (p - 1) := by
  have hm : (1 : ℤ) ≤ (p - 1 : ℕ) := by
    have := (Fact.out : p.Prime).two_le
    omega
  have h := linear_congruence hm t (n : ℤ)
  rw [Int.gcd_natCast_natCast] at h
  obtain ⟨s₀, h₀⟩ := h.1.mpr ht
  rw [← (h.2.1 s₀ h₀).2]
  symm
  refine card_bij (fun s _ => ((g ^ s : (ZMod p)ˣ) : ZMod p)) ?_ ?_ ?_
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (step1 same n s t).mpr (mem_filter.mp hs).2⟩
  · intro s hs s' hs' e
    have hs := mem_Ico.mp (mem_filter.mp hs).1
    have hs' := mem_Ico.mp (mem_filter.mp hs').1
    have e := (same s s').mp e
    rwa [Int.ModEq, Int.emod_eq_of_lt hs.1 hs.2, Int.emod_eq_of_lt hs'.1 hs'.2] at e
  · intro x hx
    have hx := (mem_filter.mp hx).2
    have x0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hx
      exact (g ^ t).ne_zero hx.symm
    obtain ⟨s, rfl⟩ := all x x0
    refine ⟨s % (p - 1 : ℕ), mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩,
      (same _ _).mpr (Int.mod_modEq _ _)⟩
    exact ((Int.mod_modEq s _).mul_left _).trans ((step1 same n s t).mp hx)

omit all in
/-- Step 3. `d ∣ t` exactly if the power of `g^t` with the exponent `(p-1)/d` is `1`. -/
lemma step3 (n : ℕ) (t : ℤ) : ((n.gcd (p - 1) : ℕ) : ℤ) ∣ t ↔
    ((g ^ t : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right n (p - 1)
  have hd : 0 < n.gcd (p - 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  have q : (p - 1) / n.gcd (p - 1) = k := by
    conv_lhs => arg 1; rw [hk]
    exact Nat.mul_div_cancel_left k hd
  have k0 : (k : ℤ) ≠ 0 := by
    rintro h
    have : k = 0 := by exact_mod_cast h
    rw [this] at hk
    omega
  have e : (1 : ZMod p) = ((g ^ (0 : ℤ) : (ZMod p)ˣ) : ZMod p) := by simp
  rw [q, e, step1 same k t 0, Int.modEq_zero_iff_dvd]
  conv_rhs => rw [hk]
  rw [Nat.cast_mul, mul_comm (k : ℤ) t]
  exact (mul_dvd_mul_iff_right k0).symm

/-- Step 4. The nonzero `n`-th powers are the `g^t` with `0 ≤ t ≤ p - 2` and `d ∣ t`. -/
lemma step4 {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun c : ZMod p => c ≠ 0 ∧ ∃ x : ZMod p, x ^ n = c).card
      = (p - 1) / n.gcd (p - 1) := by
  have hp := (Fact.out : p.Prime).two_le
  have hd : 0 < n.gcd (p - 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  have hk : n.gcd (p - 1) * ((p - 1) / n.gcd (p - 1)) = p - 1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right n (p - 1))
  -- the exponents `t` in question, counted
  have count : ((range (p - 1)).filter fun t => n.gcd (p - 1) ∣ t).card
      = (p - 1) / n.gcd (p - 1) := by
    rw [← card_range ((p - 1) / n.gcd (p - 1))]
    symm
    refine card_bij (fun j _ => n.gcd (p - 1) * j) ?_ ?_ ?_
    · intro j hj
      refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
      calc _ < n.gcd (p - 1) * ((p - 1) / n.gcd (p - 1)) :=
            Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd
        _ = _ := hk
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hd e
    · intro t ht
      obtain ⟨h1, j, rfl⟩ := mem_filter.mp ht
      refine ⟨j, mem_range.mpr ?_, rfl⟩
      have h1 := mem_range.mp h1
      exact Nat.lt_of_mul_lt_mul_left (h1.trans_eq hk.symm)
  rw [← count]
  symm
  refine card_bij (fun t _ => ((g ^ (t : ℤ) : (ZMod p)ˣ) : ZMod p)) ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, Units.ne_zero _,
      (step2_solvable all same hn t).mpr (by exact_mod_cast (mem_filter.mp ht).2)⟩
  · intro s hs t ht e
    have hs := mem_range.mp (mem_filter.mp hs).1
    have ht := mem_range.mp (mem_filter.mp ht).1
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.mp ((same _ _).mp e)) hs ht
  · intro c hc
    obtain ⟨-, c0, hx⟩ := mem_filter.mp hc
    obtain ⟨t, rfl⟩ := all c c0
    have ht := (step2_solvable all same hn t).mp hx
    have n0 : 0 ≤ t % (p - 1 : ℕ) := Int.emod_nonneg _ (by omega)
    have lt : t % (p - 1 : ℕ) < (p - 1 : ℕ) := Int.emod_lt_of_pos _ (by omega)
    have cast : ((t % (p - 1 : ℕ)).toNat : ℤ) = t % (p - 1 : ℕ) := Int.toNat_of_nonneg n0
    refine ⟨(t % (p - 1 : ℕ)).toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · have : ((n.gcd (p - 1) : ℕ) : ℤ) ∣ t % (p - 1 : ℕ) :=
        (Int.dvd_iff_dvd_of_dvd_sub (((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right n (p - 1)))).trans
          (Int.dvd_self_sub_emod (x := t)))).mp ht
      rw [← cast] at this
      exact_mod_cast this
    · rw [cast]
      exact (same _ _).mpr (Int.mod_modEq _ _)

end steps

/-- `nt.remainders.power-classes.proof`: the parts (a), (b), (c), and the remark on a number `n` that
is coprime to `p - 1`. -/
theorem power_classes (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    (∀ c : ZMod p, c ≠ 0 →
      ((∃ x : ZMod p, x ^ n = c) ↔ c ^ ((p - 1) / n.gcd (p - 1)) = 1)) ∧
    (univ.filter fun c : ZMod p => c ≠ 0 ∧ ∃ x : ZMod p, x ^ n = c).card
      = (p - 1) / n.gcd (p - 1) ∧
    (∀ c : ZMod p, c ≠ 0 → (∃ x : ZMod p, x ^ n = c) →
      (univ.filter fun x : ZMod p => x ^ n = c).card = n.gcd (p - 1)) ∧
    (n.Coprime (p - 1) → ∀ c : ZMod p, ∃ x : ZMod p, x ^ n = c) := by
  obtain ⟨g, all, same⟩ := primitive_root p
  refine ⟨fun c hc => ?_, step4 all same hn, fun c hc hx => ?_, fun co c => ?_⟩
  · obtain ⟨t, rfl⟩ := all c hc
    exact (step2_solvable all same hn t).trans (step3 same n t)
  · obtain ⟨t, rfl⟩ := all c hc
    exact step2_count all same hn t ((step2_solvable all same hn t).mp hx)
  · by_cases hc : c = 0
    · exact ⟨0, by rw [hc, zero_pow (by omega)]⟩
    · obtain ⟨t, rfl⟩ := all c hc
      refine (step2_solvable all same hn t).mpr ?_
      rw [Nat.Coprime] at co
      simp [co]

/-! ### The equation `y⁵ = x² + 4` -/

/-- If `5` is coprime to `φ(m)`, every unit modulo `m` is a fifth power: `c = (c^u)⁵`, where
`5 u ≡ 1` modulo `φ(m)`. -/
lemma unit_fifth {m : ℕ} (h : Nat.Coprime 5 m.totient) (c : (ZMod m)ˣ) :
    ∃ u : ℕ, 1 ≤ u ∧ 5 * u ≡ 1 [MOD m.totient] ∧ c = (c ^ u) ^ 5 := by
  have key : ∀ u : ℕ, 5 * u ≡ 1 [MOD m.totient] → c = (c ^ u) ^ 5 := fun u hu => by
    have o : orderOf c ∣ m.totient := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient c)
    rw [← pow_mul, mul_comm u 5]
    conv_lhs => rw [← pow_one c]
    exact pow_eq_pow_iff_modEq.mpr (hu.of_dvd o).symm
  obtain ⟨u, h1, hu⟩ : ∃ u : ℕ, 1 ≤ u ∧ 5 * u ≡ 1 [MOD m.totient] := by
    rcases lt_trichotomy m.totient 1 with h0 | h1 | h1
    · rw [Nat.lt_one_iff.mp h0] at h
      exact absurd h (by decide)
    · exact ⟨1, le_rfl, by rw [h1]; exact Nat.modEq_one⟩
    · obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime h h1
      refine ⟨u, Nat.pos_of_ne_zero ?_, by rw [Nat.ModEq, hu.2, Nat.mod_eq_of_lt h1]⟩
      rintro rfl
      simp at hu
  exact ⟨u, h1, hu, key u hu⟩

/-- Modulo `11` the fifth powers are `0`, `1` and `-1`, from `power_classes`. -/
lemma fifth_eleven (c : ZMod 11) : (∃ y, y ^ 5 = c) ↔ c = 0 ∨ c = 1 ∨ c = -1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  by_cases hc : c = 0
  · subst hc
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by simp⟩⟩
  · have h := (power_classes 11 5 (by norm_num)).1 c hc
    have e : (11 - 1) / Nat.gcd 5 (11 - 1) = 2 := by decide
    rw [e, ← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg] at h
    simpa [hc] using h

/-- The squares modulo `11`. -/
lemma squares_eleven : (univ.image fun x : ZMod 11 => x ^ 2) = {0, 1, 3, 4, 5, 9} := by decide

/-- Modulo `11` there is no solution. -/
lemma none_eleven (x y : ZMod 11) : y ^ 5 ≠ x ^ 2 + 4 := by
  intro h
  have hx : x ^ 2 ∈ ({0, 1, 3, 4, 5, 9} : Finset (ZMod 11)) := by
    rw [← squares_eleven]
    exact mem_image_of_mem _ (mem_univ x)
  have e : x ^ 2 = y ^ 5 - 4 := by rw [h]; ring
  have hy : y ^ 5 - 4 = 7 ∨ y ^ 5 - 4 = 8 ∨ y ^ 5 - 4 = 6 := by
    rcases (fifth_eleven (y ^ 5)).mp ⟨y, rfl⟩ with h | h | h <;> rw [h] <;> decide
  rw [e] at hx
  rcases hy with h | h | h <;> rw [h] at hx <;> revert hx <;> decide

/-- `nt.remainders.eg-eleven`. -/
theorem eleven :
    -- the table, with rows `(m, x, x² + 4, y)`; in it `x² + 4` is always a unit
    (∀ r ∈ ([(1, 0, 0, 0), (2, 1, 1, 1), (3, 0, 1, 1), (4, 1, 1, 1), (5, 0, 4, 4), (6, 1, 5, 5),
        (7, 0, 4, 2), (8, 1, 5, 5), (9, 0, 4, 7), (10, 3, 3, 3)] : List (ℕ × ℕ × ℕ × ℕ)),
      (r.2.1 ^ 2 + 4) % r.1 = r.2.2.1 ∧ r.2.2.2 ^ 5 % r.1 = r.2.2.1 ∧ r.2.2.1.Coprime r.1) ∧
    -- so there is a solution modulo `1, …, 10`
    (∀ m : ℕ, 1 ≤ m → m ≤ 10 → ∃ x y : ℤ, y ^ 5 ≡ x ^ 2 + 4 [ZMOD m]) ∧
    -- the reason
    (∀ m : ℕ, 1 ≤ m → m ≤ 10 → Nat.Coprime 5 m.totient) ∧
    (∀ m : ℕ, Nat.Coprime 5 m.totient → ∀ c : (ZMod m)ˣ,
      ∃ u : ℕ, 1 ≤ u ∧ 5 * u ≡ 1 [MOD m.totient] ∧ c = (c ^ u) ^ 5) ∧
    -- the modulus eleven
    IsLeast {p : ℕ | p.Prime ∧ 5 ∣ p - 1} 11 ∧
    (∀ c : ZMod 11, (∃ y, y ^ 5 = c) ↔ c = 0 ∨ c = 1 ∨ c = -1) ∧
    (univ.image fun x : ZMod 11 => x ^ 2) = {0, 1, 3, 4, 5, 9} ∧
    (¬ ∃ x y : ℤ, y ^ 5 ≡ x ^ 2 + 4 [ZMOD 11]) ∧
    ¬ ∃ x y : ℤ, y ^ 5 = x ^ 2 + 4 := by
  have no : ¬ ∃ x y : ℤ, y ^ 5 ≡ x ^ 2 + 4 [ZMOD 11] := by
    rintro ⟨x, y, h⟩
    have h := (ZMod.intCast_eq_intCast_iff _ _ 11).mpr h
    push_cast at h
    exact none_eleven _ _ h
  refine ⟨by decide, fun m h1 h2 => ?_, fun m h1 h2 => ?_, fun m h c => unit_fifth h c,
    ⟨⟨by norm_num, by norm_num⟩, ?_⟩, fifth_eleven, squares_eleven, no, ?_⟩
  · interval_cases m
    · exact ⟨0, 0, by decide⟩
    · exact ⟨1, 1, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact ⟨1, 1, by decide⟩
    · exact ⟨0, 4, by decide⟩
    · exact ⟨1, 5, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨1, 5, by decide⟩
    · exact ⟨0, 7, by decide⟩
    · exact ⟨3, 3, by decide⟩
  · interval_cases m <;> decide
  · rintro p ⟨hp, hd⟩
    by_contra hlt
    have := hp.two_le
    have : p = 6 := by omega
    subst this
    revert hp
    norm_num
  · rintro ⟨x, y, h⟩
    exact no ⟨x, y, by rw [h]⟩

end Arche.Lessons.Next.N5Remainders.PowerClasses
